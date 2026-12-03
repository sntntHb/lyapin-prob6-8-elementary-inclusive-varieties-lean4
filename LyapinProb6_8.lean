/-
  Complete Formalization of the Resolution of Problem 6.8 (G. Mashevitzky)
  from The Lyapin's Notebook (arXiv:2604.04763, lines 774-776).

  Problem statement:
    "Does there exist a variety of semigroups such that the class of its finite
     (or finitely generated) semigroups forms an elementary inclusive variety?"

  Complete Resolution:
    1. For the trivial variety V_triv (defined by x_0 = x_1), every semigroup in
       V_triv has cardinality 1, hence is both finite and finitely generated.
       Thus Fin(V_triv) = FG(V_triv) = V_triv, which is defined by the single
       finite identical inclusion x_0 \hat{\in} {x_1} (the first-order sentence
       \forall x_0 x_1, x_0 = x_1), and therefore forms an elementary inclusive variety.
    2. For EVERY nontrivial variety V of semigroups (containing at least one
       semigroup with two distinct elements), NEITHER the class Fin(V) of its
       finite semigroups NOR the class FG(V) of its finitely generated semigroups
       is definable by any set of first-order sentences in the language of
       semigroups (in particular, neither forms an elementary inclusive variety).

  Standalone pure Lean 4 (v4.36.0) with zero external imports and zero custom axioms.
-/

universe u

namespace LyapinProb6_8

-- ============================================================================
-- Section 1: Semigroups, Homomorphisms, Products, Finiteness, Finite Generation
-- ============================================================================

structure Semigroup : Type (u + 1) where
  Carrier : Type u
  nonempty : Nonempty Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ x y z : Carrier, mul (mul x y) z = mul x (mul y z)

structure Hom (S T : Semigroup.{u}) : Type u where
  toFun : S.Carrier → T.Carrier
  map_mul : ∀ x y : S.Carrier, toFun (S.mul x y) = T.mul (toFun x) (toFun y)

def Hom.Surjective {S T : Semigroup.{u}} (f : Hom S T) : Prop :=
  ∀ y : T.Carrier, ∃ x : S.Carrier, f.toFun x = y

def Hom.Injective {S T : Semigroup.{u}} (f : Hom S T) : Prop :=
  ∀ x y : S.Carrier, f.toFun x = f.toFun y → x = y

def powSemigroup (S : Semigroup.{u}) (n : Nat) : Semigroup.{u} where
  Carrier := Fin (n + 1) → S.Carrier
  nonempty := ⟨fun _ => Classical.choice S.nonempty⟩
  mul f g := fun i => S.mul (f i) (g i)
  mul_assoc f g h := funext fun i => S.mul_assoc (f i) (g i) (h i)

def IsFinite (S : Semigroup.{u}) : Prop :=
  ∃ L : List S.Carrier, ∀ x : S.Carrier, x ∈ L

inductive InSubsemigroup (S : Semigroup.{u}) (G : List S.Carrier) : S.Carrier → Prop
  | mem : ∀ x : S.Carrier, x ∈ G → InSubsemigroup S G x
  | mul : ∀ x y : S.Carrier, InSubsemigroup S G x → InSubsemigroup S G y →
      InSubsemigroup S G (S.mul x y)

def IsFinGen (S : Semigroup.{u}) : Prop :=
  ∃ G : List S.Carrier, ∀ x : S.Carrier, InSubsemigroup S G x

theorem isFinite_implies_isFinGen (S : Semigroup.{u}) (h : IsFinite S) : IsFinGen S := by
  rcases h with ⟨L, hL⟩
  exact ⟨L, fun x => InSubsemigroup.mem x (hL x)⟩

def IsNontrivial (S : Semigroup.{u}) : Prop :=
  ∃ a b : S.Carrier, a ≠ b

-- ============================================================================
-- Section 2: Semigroup Terms, Identities, First-Order Logic, Inclusive Varieties
-- ============================================================================

inductive Term : Type
  | var : Nat → Term
  | mul : Term → Term → Term

def evalTerm (S : Semigroup.{u}) (ρ : Nat → S.Carrier) : Term → S.Carrier
  | Term.var n => ρ n
  | Term.mul t₁ t₂ => S.mul (evalTerm S ρ t₁) (evalTerm S ρ t₂)

def SatisfiesId (S : Semigroup.{u}) (e : Term × Term) : Prop :=
  ∀ ρ : Nat → S.Carrier, evalTerm S ρ e.1 = evalTerm S ρ e.2

inductive Formula : Type
  | eq : Term → Term → Formula
  | neg : Formula → Formula
  | imp : Formula → Formula → Formula
  | forall_ : Nat → Formula → Formula

def update {α : Type u} (ρ : Nat → α) (x : Nat) (a : α) : Nat → α :=
  fun y => if y = x then a else ρ y

def evalFormula (S : Semigroup.{u}) (ρ : Nat → S.Carrier) : Formula → Prop
  | Formula.eq t₁ t₂ => evalTerm S ρ t₁ = evalTerm S ρ t₂
  | Formula.neg φ => ¬ evalFormula S ρ φ
  | Formula.imp φ ψ => evalFormula S ρ φ → evalFormula S ρ ψ
  | Formula.forall_ x φ => ∀ a : S.Carrier, evalFormula S (update ρ x a) φ

def Models (S : Semigroup.{u}) (Th : Formula → Prop) : Prop :=
  ∀ φ : Formula, Th φ → ∀ ρ : Nat → S.Carrier, evalFormula S ρ φ

def IsElementary (K : Semigroup.{u} → Prop) : Prop :=
  ∃ Th : Formula → Prop, ∀ S : Semigroup.{u}, K S ↔ Models S Th

-- Identical inclusions u \hat{\in} V (where V is any subset of Term)
def SatisfiesInc (S : Semigroup.{u}) (u : Term) (V : Term → Prop) : Prop :=
  ∀ ρ : Nat → S.Carrier, ∃ v : Term, V v ∧ evalTerm S ρ u = evalTerm S ρ v

-- Finite identical inclusion as a first-order formula
def disjEq (u : Term) : List Term → Formula
  | [] => Formula.neg (Formula.imp (Formula.eq (Term.var 0) (Term.var 0))
                                   (Formula.eq (Term.var 0) (Term.var 0)))
  | v :: vs => Formula.imp (Formula.neg (Formula.eq u v)) (disjEq u vs)

theorem evalFormula_disjEq (S : Semigroup.{u}) (ρ : Nat → S.Carrier) (u : Term) (V : List Term) :
    evalFormula S ρ (disjEq u V) ↔ ∃ v : Term, v ∈ V ∧ evalTerm S ρ u = evalTerm S ρ v := by
  induction V with
  | nil =>
    simp only [disjEq, evalFormula, List.not_mem_nil, false_and, exists_false, iff_false]
    intro h
    exact h (fun heq => heq)
  | cons v vs ih =>
    simp only [disjEq, evalFormula, List.mem_cons, ih]
    constructor
    · intro h
      by_cases huv : evalTerm S ρ u = evalTerm S ρ v
      · exact ⟨v, Or.inl rfl, huv⟩
      · obtain ⟨w, hw_mem, hw_eq⟩ := h huv
        exact ⟨w, Or.inr hw_mem, hw_eq⟩
    · rintro ⟨w, (rfl | hw_mem), hw_eq⟩ huv
      · exact absurd hw_eq huv
      · exact ⟨w, hw_mem, hw_eq⟩

def IsInclusiveVariety (K : Semigroup.{u} → Prop) : Prop :=
  ∃ Incs : (Term × (Term → Prop)) → Prop,
    ∀ S : Semigroup.{u}, K S ↔ ∀ inc, Incs inc → SatisfiesInc S inc.1 inc.2

def IsElementaryInclusiveVariety (K : Semigroup.{u} → Prop) : Prop :=
  IsInclusiveVariety K ∧ IsElementary K

-- A variety of semigroups (closed under S, H, finite P)
structure Variety : Type (u + 1) where
  mem : Semigroup.{u} → Prop
  closed_sub : ∀ {S T : Semigroup.{u}}, mem S → (∃ f : Hom T S, Hom.Injective f) → mem T
  closed_hom : ∀ {S T : Semigroup.{u}}, mem S → (∃ f : Hom S T, Hom.Surjective f) → mem T
  closed_pow : ∀ {S : Semigroup.{u}} (n : Nat), mem S → mem (powSemigroup S n)

theorem evalTerm_hom {S T : Semigroup.{u}} (f : Hom S T) (ρ : Nat → S.Carrier) (t : Term) :
    f.toFun (evalTerm S ρ t) = evalTerm T (fun x => f.toFun (ρ x)) t := by
  induction t with
  | var n => rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evalTerm, f.map_mul, ih₁, ih₂]

def equationalVariety (E : (Term × Term) → Prop) : Variety.{u} where
  mem S := ∀ e, E e → SatisfiesId S e
  closed_sub := by
    intro S T hS ⟨f, hf⟩ e he ρ
    apply hf
    rw [evalTerm_hom f ρ e.1, evalTerm_hom f ρ e.2]
    exact hS e he (fun x => f.toFun (ρ x))
  closed_hom := by
    intro S T hS ⟨f, hf⟩ e he ρ
    let g : T.Carrier → S.Carrier := fun y => Classical.choose (hf y)
    have hg : ∀ y, f.toFun (g y) = y := fun y => Classical.choose_spec (hf y)
    have h1 := hS e he (fun x => g (ρ x))
    have hmap := congrArg f.toFun h1
    rw [evalTerm_hom f, evalTerm_hom f] at hmap
    have hcomp : (fun x => f.toFun (g (ρ x))) = ρ := funext fun x => hg (ρ x)
    rwa [hcomp] at hmap
  closed_pow := by
    intro S n hS e he ρ
    funext i
    have hi : ∀ t : Term, evalTerm (powSemigroup S n) ρ t i = evalTerm S (fun x => ρ x i) t := by
      intro t
      induction t with
      | var x => rfl
      | mul t₁ t₂ ih₁ ih₂ =>
        change S.mul (evalTerm (powSemigroup S n) ρ t₁ i) (evalTerm (powSemigroup S n) ρ t₂ i) =
          S.mul (evalTerm S (fun x => ρ x i) t₁) (evalTerm S (fun x => ρ x i) t₂)
        rw [ih₁, ih₂]
    rw [hi e.1, hi e.2]
    exact hS e he (fun x => ρ x i)

-- ============================================================================
-- Section 3: Trivial Variety Resolution (Positive Part)
-- ============================================================================

def trivialEqs : (Term × Term) → Prop :=
  fun e => e = (Term.var 0, Term.var 1)

def trivialVariety : Variety.{u} := equationalVariety trivialEqs

theorem trivialVariety_iff (S : Semigroup.{u}) :
    trivialVariety.mem S ↔ ∀ x y : S.Carrier, x = y := by
  constructor
  · intro h x y
    have h0 := h (Term.var 0, Term.var 1) rfl (fun n => if n = 0 then x else y)
    simpa [evalTerm] using h0
  · intro h e he ρ
    subst he
    exact h (ρ 0) (ρ 1)

theorem trivialVariety_fin_eq (S : Semigroup.{u}) :
    (trivialVariety.mem S ∧ IsFinite S) ↔ trivialVariety.mem S := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    obtain ⟨x₀⟩ := S.nonempty
    refine ⟨[x₀], fun x => ?_⟩
    have hx : x = x₀ := (trivialVariety_iff S).mp h x x₀
    simp [hx]

theorem trivialVariety_fg_eq (S : Semigroup.{u}) :
    (trivialVariety.mem S ∧ IsFinGen S) ↔ trivialVariety.mem S := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, isFinite_implies_isFinGen S ((trivialVariety_fin_eq S).mpr h).2⟩

theorem trivialVariety_isElementaryInclusive :
    IsElementaryInclusiveVariety.{u} trivialVariety.mem := by
  constructor
  · refine ⟨fun inc => inc = (Term.var 0, fun v => v = Term.var 1), fun S => ?_⟩
    rw [trivialVariety_iff]
    constructor
    · intro h inc hinc ρ
      subst hinc
      exact ⟨Term.var 1, rfl, h (ρ 0) (ρ 1)⟩
    · intro h x y
      have h0 := h (Term.var 0, fun v => v = Term.var 1) rfl (fun n => if n = 0 then x else y)
      obtain ⟨v, hv, heq⟩ := h0
      subst hv
      simpa [evalTerm] using heq
  · refine ⟨fun φ => φ = Formula.eq (Term.var 0) (Term.var 1), fun S => ?_⟩
    rw [trivialVariety_iff]
    constructor
    · intro h φ hφ ρ
      subst hφ
      exact h (ρ 0) (ρ 1)
    · intro h x y
      exact h (Formula.eq (Term.var 0) (Term.var 1)) rfl (fun n => if n = 0 then x else y)

-- ============================================================================
-- Section 4: Every Nontrivial Variety Contains a Finite Semigroup of Size >= 2
-- ============================================================================

private theorem nat_strong_ind {P : Nat → Prop}
    (ih : ∀ n : Nat, (∀ m : Nat, m < n → P m) → P n) : ∀ n : Nat, P n := by
  have h : ∀ N k : Nat, k < N → P k := by
    intro N
    induction N with
    | zero => intro k hk; omega
    | succ N hN =>
      intro k hk
      exact ih k (fun m hm => hN m (by omega))
  exact fun n => h (n + 1) n (by omega)

private def powElem (S : Semigroup.{u}) (x : S.Carrier) : Nat → S.Carrier
  | 0 => x
  | n + 1 => S.mul x (powElem S x n)

private theorem powElem_add (S : Semigroup.{u}) (x : S.Carrier) (a b : Nat) :
    powElem S x (a + b + 1) = S.mul (powElem S x a) (powElem S x b) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, powElem]
  | succ a ih =>
    have h1 : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    rw [h1, powElem, ih, powElem, S.mul_assoc]

private theorem powElem_periodic (S : Semigroup.{u}) (x : S.Carrier)
    (m d : Nat) (hd : 1 ≤ d) (hmd : powElem S x m = powElem S x (m + d)) :
    ∀ k : Nat, ∃ r : Nat, r < m + d ∧ powElem S x k = powElem S x r := by
  apply nat_strong_ind
  intro k ih
  by_cases hk : k < m + d
  · exact ⟨k, hk, rfl⟩
  · have hkge : m + d ≤ k := Nat.le_of_not_lt hk
    have hksub : k - d < k := by omega
    obtain ⟨r, hr_lt, hr_eq⟩ := ih (k - d) hksub
    refine ⟨r, hr_lt, ?_⟩
    rw [← hr_eq]
    have hm_le : m ≤ k - d := by omega
    by_cases hmeq : m = k - d
    · have hkd : k = m + d := by omega
      have hsub : k - d = m := by omega
      rw [hsub, hkd, ← hmd]
    · have hm_lt : m < k - d := Nat.lt_of_le_of_ne hm_le hmeq
      obtain ⟨j, hj⟩ : ∃ j, k - d = m + j + 1 := ⟨k - d - m - 1, by omega⟩
      have hkj : k = (m + d) + j + 1 := by omega
      rw [hj, hkj, powElem_add, ← hmd, ← powElem_add]

private def cyclicSubsemigroup (S : Semigroup.{u}) (x : S.Carrier) : Semigroup.{u} where
  Carrier := { y : S.Carrier // ∃ k : Nat, y = powElem S x k }
  nonempty := ⟨⟨x, 0, rfl⟩⟩
  mul a b := ⟨S.mul a.1 b.1, by
    rcases a.2 with ⟨i, hi⟩
    rcases b.2 with ⟨j, hj⟩
    rw [hi, hj]
    exact ⟨i + j + 1, (powElem_add S x i j).symm⟩⟩
  mul_assoc a b c := Subtype.ext (S.mul_assoc a.1 b.1 c.1)

private def cyclicIncl (S : Semigroup.{u}) (x : S.Carrier) :
    Hom (cyclicSubsemigroup S x) S where
  toFun a := a.1
  map_mul _ _ := rfl

private theorem cyclicIncl_inj (S : Semigroup.{u}) (x : S.Carrier) :
    Hom.Injective (cyclicIncl S x) :=
  fun _ _ h => Subtype.ext h

private def fin2Add : Semigroup.{0} where
  Carrier := Fin 2
  nonempty := ⟨0⟩
  mul a b := ⟨(a.1 + b.1) % 2, Nat.mod_lt _ (by decide)⟩
  mul_assoc a b c := by
    apply Fin.ext
    simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private def fin2Lift : Semigroup.{u} where
  Carrier := ULift.{u} (Fin 2)
  nonempty := ⟨ULift.up 0⟩
  mul a b := ULift.up (fin2Add.mul a.down b.down)
  mul_assoc a b c := by
    apply congrArg ULift.up
    exact fin2Add.mul_assoc a.down b.down c.down

private def listToFin {α : Type u} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => f n :: listToFin f n

private theorem mem_listToFin {α : Type u} (f : Nat → α) (n k : Nat) (hk : k < n) :
    f k ∈ listToFin f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [listToFin, List.mem_cons]
    by_cases hkn : k = n
    · exact Or.inl (congrArg f hkn)
    · exact Or.inr (ih (by omega))

-- Band 2-generated closure: {a, b, ab, ba, aba, bab}
private theorem band_two_gen_closed (S : Semigroup.{u})
    (hid : ∀ x : S.Carrier, S.mul x x = x) (a b : S.Carrier) :
    let L : List S.Carrier :=
      [a, b, S.mul a b, S.mul b a, S.mul (S.mul a b) a, S.mul (S.mul b a) b]
    ∀ x y : S.Carrier, x ∈ L → y ∈ L → S.mul x y ∈ L := by
  intro L x y hx hy
  have ha_left : ∀ z ∈ L, S.mul a z ∈ L := by
    intro z hz
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with h | h | h | h | h | h <;> rw [h]
    · rw [hid a]; exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [← S.mul_assoc, hid a]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [← S.mul_assoc]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [← S.mul_assoc, ← S.mul_assoc, hid a]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · have h1 : S.mul a (S.mul (S.mul b a) b) = S.mul (S.mul a b) (S.mul a b) := by
        simp only [S.mul_assoc]
      rw [h1, hid (S.mul a b)]
      exact Or.inr (Or.inr (Or.inl rfl))
  have hb_left : ∀ z ∈ L, S.mul b z ∈ L := by
    intro z hz
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    rcases hz with h | h | h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hid b]; exact Or.inr (Or.inl rfl)
    · rw [← S.mul_assoc]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [← S.mul_assoc, hid b]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have h1 : S.mul b (S.mul (S.mul a b) a) = S.mul (S.mul b a) (S.mul b a) := by
        simp only [S.mul_assoc]
      rw [h1, hid (S.mul b a)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [← S.mul_assoc, ← S.mul_assoc, hid b]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h <;> rw [h]
  · exact ha_left y hy
  · exact hb_left y hy
  · rw [S.mul_assoc]; exact ha_left _ (hb_left y hy)
  · rw [S.mul_assoc]; exact hb_left _ (ha_left y hy)
  · rw [S.mul_assoc, S.mul_assoc]; exact ha_left _ (hb_left _ (ha_left y hy))
  · rw [S.mul_assoc, S.mul_assoc]; exact hb_left _ (ha_left _ (hb_left y hy))

theorem variety_has_finite_nontrivial (V : Variety.{u})
    (hV : ∃ S : Semigroup.{u}, V.mem S ∧ IsNontrivial S) :
    ∃ F : Semigroup.{u}, V.mem F ∧ IsFinite F ∧ IsNontrivial F := by
  rcases hV with ⟨S, hS_mem, a, b, hab⟩
  by_cases hid : ∀ x : S.Carrier, S.mul x x = x
  · -- Case 2: S is a band, take the 2-generated subband of size <= 6
    let L : List S.Carrier :=
      [a, b, S.mul a b, S.mul b a, S.mul (S.mul a b) a, S.mul (S.mul b a) b]
    have hclosed := band_two_gen_closed S hid a b
    let F : Semigroup.{u} := {
      Carrier := { x : S.Carrier // x ∈ L }
      nonempty := ⟨⟨a, by simp [L]⟩⟩
      mul x y := ⟨S.mul x.1 y.1, hclosed x.1 y.1 x.2 y.2⟩
      mul_assoc x y z := Subtype.ext (S.mul_assoc x.1 y.1 z.1)
    }
    let inc : Hom F S := { toFun := Subtype.val, map_mul := fun _ _ => rfl }
    have hF_mem : V.mem F := V.closed_sub hS_mem ⟨inc, fun _ _ h => Subtype.ext h⟩
    have hF_fin : IsFinite F := by
      refine ⟨L.attach.map (fun x => ⟨x.1, x.2⟩), fun x => ?_⟩
      rw [List.mem_map]
      refine ⟨⟨x.1, x.2⟩, List.mem_attach L ⟨x.1, x.2⟩, Subtype.ext rfl⟩
    have hF_nt : IsNontrivial F :=
      ⟨⟨a, by simp [L]⟩, ⟨b, by simp [L]⟩, fun h => hab (congrArg Subtype.val h)⟩
    exact ⟨F, hF_mem, hF_fin, hF_nt⟩
  · -- Case 1: there exists non-idempotent x
    have hnonid : ∃ x : S.Carrier, S.mul x x ≠ x :=
      Classical.byContradiction fun h => hid fun x =>
        Classical.byContradiction fun hx => h ⟨x, hx⟩
    rcases hnonid with ⟨x, hx⟩
    let C := cyclicSubsemigroup S x
    have hC_mem : V.mem C := V.closed_sub hS_mem ⟨cyclicIncl S x, cyclicIncl_inj S x⟩
    by_cases hper : ∃ m n : Nat, m < n ∧ powElem S x m = powElem S x n
    · rcases hper with ⟨m, n, hmn, hmeq⟩
      let d := n - m
      have hd : 1 ≤ d := by omega
      have hmd : powElem S x m = powElem S x (m + d) := by
        have h : m + d = n := by omega
        rw [h]; exact hmeq
      have hbound := powElem_periodic S x m d hd hmd
      have hC_fin : IsFinite C := by
        let f : Nat → C.Carrier := fun k => ⟨powElem S x k, k, rfl⟩
        refine ⟨listToFin f (m + d), fun y => ?_⟩
        rcases y.2 with ⟨k, hk⟩
        obtain ⟨r, hr_lt, hr_eq⟩ := hbound k
        have hy : y = f r := Subtype.ext (hk.trans hr_eq)
        rw [hy]
        exact mem_listToFin f (m + d) r hr_lt
      have hC_nt : IsNontrivial C := by
        refine ⟨⟨powElem S x 1, 1, rfl⟩, ⟨powElem S x 0, 0, rfl⟩, fun h => ?_⟩
        have hval := congrArg Subtype.val h
        simp only [powElem] at hval
        exact hx hval
      exact ⟨C, hC_mem, hC_fin, hC_nt⟩
    · -- C is infinite cyclic, map onto Z/2Z
      have hinj : ∀ m n : Nat, powElem S x m = powElem S x n → m = n := by
        intro m n hmn
        rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
        · exact absurd ⟨m, n, hlt, hmn⟩ hper
        · rfl
        · exact absurd ⟨n, m, hgt, hmn.symm⟩ hper
      let F : Semigroup.{u} := fin2Lift.{u}
      let q : C.Carrier → F.Carrier := fun c =>
        ULift.up ⟨(Classical.choose c.2 + 1) % 2, Nat.mod_lt _ (by decide)⟩
      let hq_hom : Hom C F := {
        toFun := q
        map_mul := fun a b => by
          have ha : powElem S x (Classical.choose a.2) = a.1 :=
            (Classical.choose_spec a.2).symm
          have hb : powElem S x (Classical.choose b.2) = b.1 :=
            (Classical.choose_spec b.2).symm
          have hab_spec : powElem S x (Classical.choose (C.mul a b).2) = (C.mul a b).1 :=
            (Classical.choose_spec (C.mul a b).2).symm
          have hpow : powElem S x (Classical.choose a.2 + Classical.choose b.2 + 1) =
              (C.mul a b).1 := by
            rw [powElem_add, ha, hb]; rfl
          have hidx : Classical.choose (C.mul a b).2 =
              Classical.choose a.2 + Classical.choose b.2 + 1 :=
            hinj _ _ (hab_spec.trans hpow.symm)
          dsimp only [q, F, fin2Lift, fin2Add]
          apply congrArg ULift.up
          apply Fin.ext
          rw [hidx]
          simp only [Nat.add_mod_mod, Nat.mod_add_mod]
          congr 1
          omega
      }
      have hq_surj : Hom.Surjective hq_hom := by
        intro y
        rcases y with ⟨⟨k, hk⟩⟩
        match k with
        | 0 =>
          refine ⟨⟨powElem S x 1, 1, rfl⟩, ?_⟩
          have hidx : Classical.choose (⟨powElem S x 1, 1, rfl⟩ : C.Carrier).2 = 1 :=
            hinj _ _ (Classical.choose_spec (⟨powElem S x 1, 1, rfl⟩ : C.Carrier).2).symm
          dsimp only [hq_hom, q]
          apply congrArg ULift.up
          apply Fin.ext
          rw [hidx]
        | 1 =>
          refine ⟨⟨powElem S x 0, 0, rfl⟩, ?_⟩
          have hidx : Classical.choose (⟨powElem S x 0, 0, rfl⟩ : C.Carrier).2 = 0 :=
            hinj _ _ (Classical.choose_spec (⟨powElem S x 0, 0, rfl⟩ : C.Carrier).2).symm
          dsimp only [hq_hom, q]
          apply congrArg ULift.up
          apply Fin.ext
          rw [hidx]
        | k + 2 => omega
      have hF_mem : V.mem F := V.closed_hom hC_mem ⟨hq_hom, hq_surj⟩
      have hF_fin : IsFinite F := by
        refine ⟨[ULift.up 0, ULift.up 1], fun y => ?_⟩
        rcases y with ⟨⟨k, hk⟩⟩
        match k with
        | 0 => exact List.mem_cons_self
        | 1 => exact List.mem_cons_of_mem _ List.mem_cons_self
        | k + 2 => omega
      have hF_nt : IsNontrivial F :=
        ⟨ULift.up 0, ULift.up 1, fun h => by
          have := congrArg (fun z => z.down.1) h
          exact absurd this (by decide)⟩
      exact ⟨F, hF_mem, hF_fin, hF_nt⟩

-- ============================================================================
-- Section 5: Zorn's Lemma (from Classical.choice) and Non-Principal Ultrafilter on Nat
-- ============================================================================

section Zorn

attribute [local instance] Classical.propDecidable

private noncomputable def zornStep {α : Type w} (P : (α → Prop) → Prop)
    (hnonempty : ∃ A, P A)
    (hchain : ∀ C : (α → Prop) → Prop, (∃ A, C A) → (∀ A, C A → P A) →
      (∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) →
      ∃ U, P U ∧ ∀ A, C A → ∀ x, A x → U x)
    (hstrict : ∀ A, P A → ∃ B, P B ∧ (∀ x, A x → B x) ∧ (∃ x, B x ∧ ¬ A x))
    (C : (α → Prop) → Prop) : α → Prop :=
  if h : ((∀ A, C A → P A) ∧ ∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) ∧ ∃ A, C A then
    let U := Classical.choose (hchain C h.2 h.1.1 h.1.2)
    Classical.choose (hstrict U (Classical.choose_spec (hchain C h.2 h.1.1 h.1.2)).1)
  else
    Classical.choose hnonempty

private theorem zorn_subset {α : Type w} (P : (α → Prop) → Prop)
    (hnonempty : ∃ A, P A)
    (hchain : ∀ C : (α → Prop) → Prop, (∃ A, C A) → (∀ A, C A → P A) →
      (∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) →
      ∃ U, P U ∧ ∀ A, C A → ∀ x, A x → U x) :
    ∃ M, P M ∧ ∀ A, P A → (∀ x, M x → A x) → ∀ x, A x → M x := by
  apply Classical.byContradiction
  intro hnoMax
  have hstrict : ∀ A, P A → ∃ B, P B ∧ (∀ x, A x → B x) ∧ (∃ x, B x ∧ ¬ A x) := by
    intro A hPA
    apply Classical.byContradiction
    intro hnoB
    apply hnoMax
    refine ⟨A, hPA, fun B hPB hAB => Classical.byContradiction fun hnotBA => ?_⟩
    apply hnoB
    refine ⟨B, hPB, hAB, Classical.byContradiction fun hnoDiff => hnotBA fun x hx =>
      Classical.byContradiction fun hnAx => hnoDiff ⟨x, hx, hnAx⟩⟩
  let sub (A B : α → Prop) : Prop := ∀ x, A x → B x
  let ssub (A B : α → Prop) : Prop := sub A B ∧ ∃ x, B x ∧ ¬ A x
  have ssub_trans : ∀ {A B C : α → Prop}, ssub A B → ssub B C → ssub A C := by
    rintro A B C ⟨hAB, x, hxB, hnxA⟩ ⟨hBC, _⟩
    exact ⟨fun z hz => hBC z (hAB z hz), x, hBC x hxB, hnxA⟩
  let isChain (C : (α → Prop) → Prop) : Prop :=
    (∀ A, C A → P A) ∧ ∀ A B, C A → C B → sub A B ∨ sub B A
  let g := zornStep P hnonempty hchain hstrict
  have hg_prop : ∀ C, isChain C → P (g C) ∧ ∀ A, C A → ssub A (g C) := by
    intro C hC
    by_cases hne : ∃ A, C A
    · have hcond : ((∀ A, C A → P A) ∧ ∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) ∧ ∃ A, C A :=
        ⟨hC, hne⟩
      dsimp only [g, zornStep]
      rw [dite_eq_left hcond]
      let U := Classical.choose (hchain C hne hC.1 hC.2)
      have hU := Classical.choose_spec (hchain C hne hC.1 hC.2)
      have hB := Classical.choose_spec (hstrict U hU.1)
      refine ⟨hB.1, fun A hCA => ⟨fun x hx => hB.2.1 x (hU.2 A hCA x hx), ?_⟩⟩
      rcases hB.2.2 with ⟨x, hxB, hnxU⟩
      exact ⟨x, hxB, fun hxA => hnxU (hU.2 A hCA x hxA)⟩
    · have hcond : ¬ (((∀ A, C A → P A) ∧ ∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) ∧ ∃ A, C A) :=
        fun h => hne h.2
      dsimp only [g, zornStep]
      rw [dite_eq_right hcond]
      exact ⟨Classical.choose_spec hnonempty, fun A hCA => absurd ⟨A, hCA⟩ hne⟩
  let seg (T : (α → Prop) → Prop) (X : α → Prop) : (α → Prop) → Prop :=
    fun Y => T Y ∧ ssub Y X
  let isWO (T : (α → Prop) → Prop) : Prop :=
    ∀ S : (α → Prop) → Prop, (∃ A, S A) → (∀ A, S A → T A) →
      ∃ M, S M ∧ ∀ A, S A → sub M A
  let isTower (T : (α → Prop) → Prop) : Prop :=
    isChain T ∧ isWO T ∧ ∀ X, T X → X = g (seg T X)
  have ssub_trichotomy : ∀ {T}, isChain T → ∀ {A B}, T A → T B →
      ssub A B ∨ A = B ∨ ssub B A := by
    intro T hT A B hA hB
    rcases hT.2 A B hA hB with hAB | hBA
    · by_cases hBA : sub B A
      · exact Or.inr (Or.inl (funext fun x => propext ⟨hAB x, hBA x⟩))
      · exact Or.inl ⟨hAB, Classical.byContradiction fun hno => hBA fun x hx =>
          Classical.byContradiction fun hnx => hno ⟨x, hx, hnx⟩⟩
    · by_cases hAB : sub A B
      · exact Or.inr (Or.inl (funext fun x => propext ⟨hAB x, hBA x⟩))
      · exact Or.inr (Or.inr ⟨hBA, Classical.byContradiction fun hno => hAB fun x hx =>
          Classical.byContradiction fun hnx => hno ⟨x, hx, hnx⟩⟩)
  let agree (T₁ T₂ : (α → Prop) → Prop) (X : α → Prop) : Prop :=
    T₂ X ∧ seg T₁ X = seg T₂ X
  have tower_half : ∀ {T₁ T₂}, isTower T₁ → isTower T₂ →
      (∃ X, T₁ X ∧ ¬ agree T₁ T₂ X) → (∃ Y, T₂ Y ∧ ¬ agree T₂ T₁ Y) → False := by
    intro T₁ T₂ hT₁ hT₂ hEx1 hEx2
    obtain ⟨X₀, ⟨hX₀1, hX₀na⟩, hX₀min⟩ :=
      hT₁.2.1 (fun X => T₁ X ∧ ¬ agree T₁ T₂ X) hEx1 (fun _ h => h.1)
    obtain ⟨Y₀, ⟨hY₀2, hY₀na⟩, hY₀min⟩ :=
      hT₂.2.1 (fun Y => T₂ Y ∧ ¬ agree T₂ T₁ Y) hEx2 (fun _ h => h.1)
    have hseg_eq : seg T₁ X₀ = seg T₂ Y₀ := by
      funext A
      apply propext
      constructor
      · rintro ⟨hA1, hAX₀⟩
        have hAg : agree T₁ T₂ A := Classical.byContradiction fun hna =>
          let hsub := hX₀min A ⟨hA1, hna⟩
          hAX₀.2 |> fun ⟨x, hxX₀, hnxA⟩ => hnxA (hsub x hxX₀)
        rcases ssub_trichotomy hT₂.1 hAg.1 hY₀2 with hAY₀ | rfl | hY₀A
        · exact ⟨hAg.1, hAY₀⟩
        · exfalso; exact hY₀na ⟨hA1, hAg.2.symm⟩
        · exfalso
          have hY₀_mem1 : T₁ Y₀ := by
            have h1 : seg T₂ A Y₀ := ⟨hY₀2, hY₀A⟩
            rw [← hAg.2] at h1
            exact h1.1
          have hsegY₀ : seg T₂ Y₀ = seg T₁ Y₀ := by
            funext B
            apply propext
            constructor
            · rintro ⟨hB2, hBY₀⟩
              have hBA : ssub B A := ssub_trans hBY₀ hY₀A
              have h1 : seg T₂ A B := ⟨hB2, hBA⟩
              rw [← hAg.2] at h1
              exact ⟨h1.1, hBY₀⟩
            · rintro ⟨hB1, hBY₀⟩
              have hBA : ssub B A := ssub_trans hBY₀ hY₀A
              have h1 : seg T₁ A B := ⟨hB1, hBA⟩
              rw [hAg.2] at h1
              exact ⟨h1.1, hBY₀⟩
          exact hY₀na ⟨hY₀_mem1, hsegY₀⟩
      · rintro ⟨hA2, hAY₀⟩
        have hAg : agree T₂ T₁ A := Classical.byContradiction fun hna =>
          let hsub := hY₀min A ⟨hA2, hna⟩
          hAY₀.2 |> fun ⟨x, hxY₀, hnxA⟩ => hnxA (hsub x hxY₀)
        rcases ssub_trichotomy hT₁.1 hAg.1 hX₀1 with hAX₀ | rfl | hX₀A
        · exact ⟨hAg.1, hAX₀⟩
        · exfalso; exact hX₀na ⟨hA2, hAg.2.symm⟩
        · exfalso
          have hX₀_mem2 : T₂ X₀ := by
            have h1 : seg T₁ A X₀ := ⟨hX₀1, hX₀A⟩
            rw [← hAg.2] at h1
            exact h1.1
          have hsegX₀ : seg T₁ X₀ = seg T₂ X₀ := by
            funext B
            apply propext
            constructor
            · rintro ⟨hB1, hBX₀⟩
              have hBA : ssub B A := ssub_trans hBX₀ hX₀A
              have h1 : seg T₁ A B := ⟨hB1, hBA⟩
              rw [← hAg.2] at h1
              exact ⟨h1.1, hBX₀⟩
            · rintro ⟨hB2, hBX₀⟩
              have hBA : ssub B A := ssub_trans hBX₀ hX₀A
              have h1 : seg T₂ A B := ⟨hB2, hBA⟩
              rw [hAg.2] at h1
              exact ⟨h1.1, hBX₀⟩
          exact hX₀na ⟨hX₀_mem2, hsegX₀⟩
    have hXY : X₀ = Y₀ := by
      rw [hT₁.2.2 X₀ hX₀1, hT₂.2.2 Y₀ hY₀2, hseg_eq]
    rw [hXY] at hX₀na hseg_eq
    exact hX₀na ⟨hY₀2, hseg_eq⟩
  have tower_comp : ∀ T₁ T₂, isTower T₁ → isTower T₂ →
      (∀ X, T₁ X → agree T₁ T₂ X) ∨ (∀ Y, T₂ Y → agree T₂ T₁ Y) := by
    intro T₁ T₂ hT₁ hT₂
    by_cases h1 : ∀ X, T₁ X → agree T₁ T₂ X
    · exact Or.inl h1
    · by_cases h2 : ∀ Y, T₂ Y → agree T₂ T₁ Y
      · exact Or.inr h2
      · exfalso
        apply tower_half hT₁ hT₂
        · exact Classical.byContradiction fun h => h1 fun X hX =>
            Classical.byContradiction fun hna => h ⟨X, hX, hna⟩
        · exact Classical.byContradiction fun h => h2 fun Y hY =>
            Classical.byContradiction fun hna => h ⟨Y, hY, hna⟩
  let Uall : (α → Prop) → Prop := fun X => ∃ T, isTower T ∧ T X
  have hU_chain : isChain Uall := by
    constructor
    · rintro A ⟨T, hT, hTA⟩
      exact hT.1.1 A hTA
    · rintro A B ⟨T₁, hT₁, hTA⟩ ⟨T₂, hT₂, hTB⟩
      rcases tower_comp T₁ T₂ hT₁ hT₂ with h12 | h21
      · exact hT₂.1.2 A B (h12 A hTA).1 hTB
      · exact hT₁.1.2 A B hTA (h21 B hTB).1
  have hU_wo : isWO Uall := by
    intro S ⟨A₀, hSA₀⟩ hSU
    rcases hSU A₀ hSA₀ with ⟨T₀, hT₀, hA₀T₀⟩
    obtain ⟨M, ⟨hSM, hMT₀⟩, hMmin⟩ :=
      hT₀.2.1 (fun X => S X ∧ T₀ X) ⟨A₀, hSA₀, hA₀T₀⟩ (fun _ h => h.2)
    refine ⟨M, hSM, fun B hSB => ?_⟩
    rcases hSU B hSB with ⟨T₁, hT₁, hBT₁⟩
    rcases tower_comp T₀ T₁ hT₀ hT₁ with h01 | h10
    · by_cases hBT₀ : T₀ B
      · exact hMmin B ⟨hSB, hBT₀⟩
      · have hMT₁ := (h01 M hMT₀).1
        rcases hT₁.1.2 M B hMT₁ hBT₁ with hMB | hBM
        · exact hMB
        · exfalso
          by_cases hMeqB : M = B
          · rw [← hMeqB] at hBT₀; exact hBT₀ hMT₀
          · have hss : ssub B M := ⟨hBM, Classical.byContradiction fun hno => hMeqB
              (funext fun x => propext ⟨fun hxM => Classical.byContradiction fun hnxB =>
                hno ⟨x, hxM, hnxB⟩, hBM x⟩)⟩
            have h1 : seg T₁ M B := ⟨hBT₁, hss⟩
            rw [← (h01 M hMT₀).2] at h1
            exact hBT₀ h1.1
    · exact hMmin B ⟨hSB, (h10 B hBT₁).1⟩
  have hU_seg : ∀ T, isTower T → ∀ X, T X → seg Uall X = seg T X := by
    intro T hT X hTX
    funext Y
    apply propext
    constructor
    · rintro ⟨⟨T', hT', hYT'⟩, hYX⟩
      rcases tower_comp T T' hT hT' with hTT' | hT'T
      · have h1 : seg T' X Y := ⟨hYT', hYX⟩
        rw [← (hTT' X hTX).2] at h1
        exact h1
      · exact ⟨(hT'T Y hYT').1, hYX⟩
    · rintro ⟨hYT, hYX⟩
      exact ⟨⟨T, hT, hYT⟩, hYX⟩
  have hU_tower : isTower Uall := by
    refine ⟨hU_chain, hU_wo, fun X ⟨T, hT, hTX⟩ => ?_⟩
    rw [hU_seg T hT X hTX]
    exact hT.2.2 X hTX
  let Xnext := g Uall
  have hXnext_prop := hg_prop Uall hU_chain
  let Unext : (α → Prop) → Prop := fun Y => Uall Y ∨ Y = Xnext
  have hUnext_chain : isChain Unext := by
    constructor
    · rintro A (hA | rfl)
      · exact hU_chain.1 A hA
      · exact hXnext_prop.1
    · rintro A B (hA | rfl) (hB | rfl)
      · exact hU_chain.2 A B hA hB
      · exact Or.inl (hXnext_prop.2 A hA).1
      · exact Or.inr (hXnext_prop.2 B hB).1
      · exact Or.inl (fun _ h => h)
  have hUnext_wo : isWO Unext := by
    intro S ⟨A₀, hSA₀⟩ hSU
    by_cases hU : ∃ A, S A ∧ Uall A
    · obtain ⟨M, ⟨hSM, hMU⟩, hMmin⟩ := hU_wo (fun A => S A ∧ Uall A) hU (fun _ h => h.2)
      refine ⟨M, hSM, fun B hSB => ?_⟩
      rcases hSU B hSB with hBU | rfl
      · exact hMmin B ⟨hSB, hBU⟩
      · exact (hXnext_prop.2 M hMU).1
    · refine ⟨Xnext, ?_, fun B hSB => ?_⟩
      · have hA₀ : Uall A₀ ∨ A₀ = Xnext := hSU A₀ hSA₀
        rcases hA₀ with hAU | rfl
        · exact absurd ⟨A₀, hSA₀, hAU⟩ hU
        · exact hSA₀
      · rcases hSU B hSB with hBU | rfl
        · exact absurd ⟨B, hSB, hBU⟩ hU
        · exact fun _ h => h
  have hUnext_seg_Xnext : seg Unext Xnext = Uall := by
    funext Y
    apply propext
    constructor
    · rintro ⟨(hYU | rfl), hYX⟩
      · exact hYU
      · exfalso; exact hYX.2 |> fun ⟨x, hx1, hx2⟩ => hx2 hx1
    · intro hYU
      exact ⟨Or.inl hYU, hXnext_prop.2 Y hYU⟩
  have hUnext_seg_old : ∀ Y, Uall Y → seg Unext Y = seg Uall Y := by
    intro Y hYU
    funext Z
    apply propext
    constructor
    · rintro ⟨(hZU | rfl), hZY⟩
      · exact ⟨hZU, hZY⟩
      · exfalso
        have hYX := hXnext_prop.2 Y hYU
        obtain ⟨x, hxX, hnxY⟩ := hYX.2
        exact hnxY (hZY.1 x hxX)
    · rintro ⟨hZU, hZY⟩
      exact ⟨Or.inl hZU, hZY⟩
  have hUnext_tower : isTower Unext := by
    refine ⟨hUnext_chain, hUnext_wo, fun Y hY => ?_⟩
    rcases hY with hYU | rfl
    · rw [hUnext_seg_old Y hYU]
      exact hU_tower.2.2 Y hYU
    · rw [hUnext_seg_Xnext]
  have hXnext_in_U : Uall Xnext := ⟨Unext, hUnext_tower, Or.inr rfl⟩
  have hss := hXnext_prop.2 Xnext hXnext_in_U
  rcases hss.2 with ⟨x, hx1, hx2⟩
  exact hx2 hx1

end Zorn

structure NatFilter : Type where
  sets : (Nat → Prop) → Prop
  univ_mem : sets (fun _ => True)
  inter_mem : ∀ {A B}, sets A → sets B → sets (fun n => A n ∧ B n)
  up_mem : ∀ {A B}, (∀ n, A n → B n) → sets A → sets B
  empty_not_mem : ¬ sets (fun _ => False)

def frechetFilter : NatFilter where
  sets A := ∃ N : Nat, ∀ n : Nat, N ≤ n → A n
  univ_mem := ⟨0, fun _ _ => trivial⟩
  inter_mem := by
    rintro A B ⟨N₁, h1⟩ ⟨N₂, h2⟩
    refine ⟨max N₁ N₂, fun n hn => ⟨h1 n (Nat.le_trans (Nat.le_max_left _ _) hn),
      h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩
  up_mem := by
    rintro A B hAB ⟨N, hA⟩
    exact ⟨N, fun n hn => hAB n (hA n hn)⟩
  empty_not_mem := by
    rintro ⟨N, h⟩
    exact h N (Nat.le_refl N)

structure Ultrafilter extends NatFilter where
  ultra : ∀ A : Nat → Prop, sets A ∨ sets (fun n => ¬ A n)

private def isFilterExtFrechet (S : (Nat → Prop) → Prop) : Prop :=
  S (fun _ => True) ∧
  (∀ A B, S A → S B → S (fun n => A n ∧ B n)) ∧
  (∀ A B, (∀ n, A n → B n) → S A → S B) ∧
  ¬ S (fun _ => False) ∧
  (∀ A, frechetFilter.sets A → S A)

theorem exists_nonprincipal_ultrafilter :
    ∃ U : Ultrafilter, ∀ A : Nat → Prop, frechetFilter.sets A → U.sets A := by
  have hne : ∃ S, isFilterExtFrechet S :=
    ⟨frechetFilter.sets, frechetFilter.univ_mem, fun _ _ => frechetFilter.inter_mem,
      fun _ _ => frechetFilter.up_mem, frechetFilter.empty_not_mem, fun _ h => h⟩
  have hchain : ∀ C : ((Nat → Prop) → Prop) → Prop,
      (∃ A, C A) → (∀ A, C A → isFilterExtFrechet A) →
      (∀ A B, C A → C B → (∀ x, A x → B x) ∨ (∀ x, B x → A x)) →
      ∃ U, isFilterExtFrechet U ∧ ∀ A, C A → ∀ x, A x → U x := by
    intro C ⟨F₀, hF₀⟩ hCP hCch
    let U : (Nat → Prop) → Prop := fun X => ∃ F, C F ∧ F X
    refine ⟨U, ⟨?_, ?_, ?_, ?_, ?_⟩, fun F hCF X hFX => ⟨F, hCF, hFX⟩⟩
    · exact ⟨F₀, hF₀, (hCP F₀ hF₀).1⟩
    · rintro A B ⟨F₁, hCF₁, hAF₁⟩ ⟨F₂, hCF₂, hBF₂⟩
      rcases hCch F₁ F₂ hCF₁ hCF₂ with h12 | h21
      · exact ⟨F₂, hCF₂, (hCP F₂ hCF₂).2.1 A B (h12 A hAF₁) hBF₂⟩
      · exact ⟨F₁, hCF₁, (hCP F₁ hCF₁).2.1 A B hAF₁ (h21 B hBF₂)⟩
    · rintro A B hAB ⟨F, hCF, hAF⟩
      exact ⟨F, hCF, (hCP F hCF).2.2.1 A B hAB hAF⟩
    · rintro ⟨F, hCF, hFalse⟩
      exact (hCP F hCF).2.2.2.1 hFalse
    · intro A hA
      exact ⟨F₀, hF₀, (hCP F₀ hF₀).2.2.2.2 A hA⟩
  obtain ⟨M, hMP, hMmax⟩ := zorn_subset isFilterExtFrechet hne hchain
  have hM_ultra : ∀ A : Nat → Prop, M A ∨ M (fun n => ¬ A n) := by
    intro A
    by_cases hneg : M (fun n => ¬ A n)
    · exact Or.inr hneg
    · left
      let M' : (Nat → Prop) → Prop := fun B => M (fun n => A n → B n)
      have hM'P : isFilterExtFrechet M' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact hMP.2.2.1 _ _ (fun _ _ _ => trivial) hMP.1
        · intro B C hB hC
          exact hMP.2.2.1 _ _ (fun n ⟨h1, h2⟩ hA => ⟨h1 hA, h2 hA⟩) (hMP.2.1 _ _ hB hC)
        · intro B C hBC hB
          exact hMP.2.2.1 _ _ (fun n h nA => hBC n (h nA)) hB
        · intro hFalse
          exact hneg (hMP.2.2.1 _ _ (fun n h hnA => h hnA) hFalse)
        · intro B hB
          exact hMP.2.2.1 _ _ (fun n h _ => h) (hMP.2.2.2.2 B hB)
      have hM_sub_M' : ∀ B, M B → M' B :=
        fun B hB => hMP.2.2.1 _ _ (fun n h _ => h) hB
      have hM'_sub_M := hMmax M' hM'P hM_sub_M'
      exact hM'_sub_M A (hMP.2.2.1 _ _ (fun _ _ hA => hA) hMP.1)
  refine ⟨{
    toNatFilter := {
      sets := M
      univ_mem := hMP.1
      inter_mem := fun h1 h2 => hMP.2.1 _ _ h1 h2
      up_mem := fun h1 h2 => hMP.2.2.1 _ _ h1 h2
      empty_not_mem := hMP.2.2.2.1
    }
    ultra := hM_ultra
  }, hMP.2.2.2.2⟩

-- ============================================================================
-- Section 6: Ultraproducts and Los's Theorem
-- ============================================================================

def ultraSetoid (S : Nat → Semigroup.{u}) (U : Ultrafilter) :
    Setoid (∀ n : Nat, (S n).Carrier) where
  r f g := U.sets (fun n => f n = g n)
  iseqv := {
    refl := fun _ => U.up_mem (fun _ _ => rfl) U.univ_mem
    symm := fun h => U.up_mem (fun _ e => e.symm) h
    trans := fun h1 h2 => U.up_mem (fun _ ⟨e1, e2⟩ => e1.trans e2) (U.inter_mem h1 h2)
  }

def Ultraproduct (S : Nat → Semigroup.{u}) (U : Ultrafilter) : Semigroup.{u} where
  Carrier := Quotient (ultraSetoid S U)
  nonempty := ⟨Quotient.mk (ultraSetoid S U) (fun n => Classical.choice (S n).nonempty)⟩
  mul := Quotient.lift₂
    (fun f g => Quotient.mk (ultraSetoid S U) (fun n => (S n).mul (f n) (g n)))
    (fun f₁ g₁ f₂ g₂ hf hg => Quotient.sound <|
      U.up_mem (fun n ⟨h1, h2⟩ => congr (congrArg (S n).mul h1) h2) (U.inter_mem hf hg))
  mul_assoc := fun x y z => by
    rcases Quotient.exists_rep x with ⟨f, rfl⟩
    rcases Quotient.exists_rep y with ⟨g, rfl⟩
    rcases Quotient.exists_rep z with ⟨h, rfl⟩
    exact Quotient.sound <|
      U.up_mem (fun n _ => (S n).mul_assoc (f n) (g n) (h n)) U.univ_mem

theorem evalTerm_ultraproduct (S : Nat → Semigroup.{u}) (U : Ultrafilter)
    (ρ : Nat → ∀ n : Nat, (S n).Carrier) (t : Term) :
    evalTerm (Ultraproduct S U) (fun x => Quotient.mk (ultraSetoid S U) (ρ x)) t =
    Quotient.mk (ultraSetoid S U) (fun n => evalTerm (S n) (fun x => ρ x n) t) := by
  induction t with
  | var x => rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    change (Ultraproduct S U).mul
      (evalTerm (Ultraproduct S U) (fun x => Quotient.mk (ultraSetoid S U) (ρ x)) t₁)
      (evalTerm (Ultraproduct S U) (fun x => Quotient.mk (ultraSetoid S U) (ρ x)) t₂) =
      Quotient.mk (ultraSetoid S U) (fun n => (S n).mul (evalTerm (S n) (fun x => ρ x n) t₁)
        (evalTerm (S n) (fun x => ρ x n) t₂))
    rw [ih₁, ih₂]
    rfl

private theorem quotient_eq_iff {α : Type u} {s : Setoid α} (a b : α) :
    Quotient.mk s a = Quotient.mk s b ↔ s.r a b :=
  ⟨Quotient.exact, Quotient.sound⟩

private noncomputable def qOut {α : Type u} {s : Setoid α} (x : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep x)

private theorem qOut_eq {α : Type u} {s : Setoid α} (x : Quotient s) :
    Quotient.mk s (qOut x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

theorem los_theorem (S : Nat → Semigroup.{u}) (U : Ultrafilter) (φ : Formula) :
    ∀ ρ : Nat → ∀ n : Nat, (S n).Carrier,
    evalFormula (Ultraproduct S U) (fun x => Quotient.mk (ultraSetoid S U) (ρ x)) φ ↔
    U.sets (fun n => evalFormula (S n) (fun x => ρ x n) φ) := by
  letI := Classical.propDecidable
  induction φ with
  | eq t₁ t₂ =>
    intro ρ
    simp only [evalFormula, evalTerm_ultraproduct]
    exact quotient_eq_iff _ _
  | neg ψ ih =>
    intro ρ
    simp only [evalFormula, ih ρ]
    constructor
    · intro hnot
      rcases U.ultra (fun n => evalFormula (S n) (fun x => ρ x n) ψ) with h | h
      · exact absurd h hnot
      · exact h
    · intro hneg hpos
      exact U.empty_not_mem (U.up_mem (fun n ⟨hp, hn⟩ => hn hp) (U.inter_mem hpos hneg))
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro ρ
    simp only [evalFormula, ih₁ ρ, ih₂ ρ]
    constructor
    · intro himp
      rcases U.ultra (fun n => evalFormula (S n) (fun x => ρ x n) ψ₁) with h1 | hn1
      · exact U.up_mem (fun _ h2 _ => h2) (himp h1)
      · exact U.up_mem (fun _ hn h1 => absurd h1 hn) hn1
    · intro himp h1
      exact U.up_mem (fun _ ⟨h12, h⟩ => h12 h) (U.inter_mem himp h1)
  | forall_ x ψ ih =>
    intro ρ
    constructor
    · intro hfa
      by_cases hU : U.sets (fun n => ∀ a, evalFormula (S n) (update (fun y => ρ y n) x a) ψ)
      · exact hU
      · exfalso
        have hex : U.sets (fun n => ∃ a, ¬ evalFormula (S n) (update (fun y => ρ y n) x a) ψ) := by
          rcases U.ultra (fun n => ∀ a, evalFormula (S n) (update (fun y => ρ y n) x a) ψ) with h | h
          · exact absurd h hU
          · exact U.up_mem (fun n hna => Classical.byContradiction fun hne =>
              hna fun a => Classical.byContradiction fun hnp => hne ⟨a, hnp⟩) h
        let f : ∀ n : Nat, (S n).Carrier := fun n =>
          if h : ∃ a, ¬ evalFormula (S n) (update (fun y => ρ y n) x a) ψ
          then Classical.choose h
          else Classical.choice (S n).nonempty
        have hspec := hfa (Quotient.mk (ultraSetoid S U) f)
        have hupd1 : update (fun y => Quotient.mk (ultraSetoid S U) (ρ y)) x
            (Quotient.mk (ultraSetoid S U) f) =
            (fun y => Quotient.mk (ultraSetoid S U) (update ρ x f y)) := by
          funext y
          simp only [update]
          split <;> rfl
        have hspec' : evalFormula (Ultraproduct S U)
            (fun y => Quotient.mk (ultraSetoid S U) (update ρ x f y)) ψ :=
          hupd1 ▸ hspec
        rw [ih (update ρ x f)] at hspec'
        have hbad : U.sets (fun n => ¬ evalFormula (S n) (update (fun y => ρ y n) x (f n)) ψ) :=
          U.up_mem (fun n hn => by
            have hf_eq : f n = Classical.choose hn := dite_eq_left hn
            rw [hf_eq]
            exact Classical.choose_spec hn) hex
        have hgood : U.sets (fun n => evalFormula (S n) (update (fun y => ρ y n) x (f n)) ψ) :=
          U.up_mem (fun n h => by
            have hupd2 : (fun y => update ρ x f y n) = update (fun y => ρ y n) x (f n) := by
              funext y
              simp only [update]
              split <;> rfl
            rwa [← hupd2]) hspec'
        exact U.empty_not_mem (U.up_mem (fun _ ⟨hg, hb⟩ => hb hg) (U.inter_mem hgood hbad))
    · intro hU a_bar
      rcases Quotient.exists_rep a_bar with ⟨f, rfl⟩
      have hupd1 : update (fun y => Quotient.mk (ultraSetoid S U) (ρ y)) x
          (Quotient.mk (ultraSetoid S U) f) =
          (fun y => Quotient.mk (ultraSetoid S U) (update ρ x f y)) := by
        funext y
        simp only [update]
        split <;> rfl
      refine hupd1.symm ▸ ?_
      rw [ih (update ρ x f)]
      refine U.up_mem (fun n hn => ?_) hU
      have hupd2 : (fun y => update ρ x f y n) = update (fun y => ρ y n) x (f n) := by
        funext y
        simp only [update]
        split <;> rfl
      rw [hupd2]
      exact hn (f n)

theorem los_models (S : Nat → Semigroup.{u}) (U : Ultrafilter)
    (Th : Formula → Prop) (hS : ∀ n : Nat, Models (S n) Th) :
    Models (Ultraproduct S U) Th := by
  intro φ hφ ρ_bar
  let ρ : Nat → ∀ n : Nat, (S n).Carrier := fun x => qOut (ρ_bar x)
  have hρ : (fun x => Quotient.mk (ultraSetoid S U) (ρ x)) = ρ_bar :=
    funext fun x => qOut_eq (ρ_bar x)
  rw [← hρ, los_theorem]
  exact U.up_mem (fun n _ => hS n φ hφ (fun x => ρ x n)) U.univ_mem

-- ============================================================================
-- Section 7: Uncountability vs Countability and Main Negative Theorems
-- ============================================================================

private theorem two_pow_odd_inj :
    ∀ a₁ a₂ b₁ b₂ : Nat, 2 ^ a₁ * (2 * b₁ + 1) = 2 ^ a₂ * (2 * b₂ + 1) →
    a₁ = a₂ ∧ b₁ = b₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ b₁ b₂ h
    cases a₂ with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
    | succ a₂ =>
      exfalso
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ a₂) 2, Nat.mul_assoc] at h
      omega
  | succ a₁ ih =>
    intro a₂ b₁ b₂ h
    cases a₂ with
    | zero =>
      exfalso
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ a₁) 2, Nat.mul_assoc] at h
      omega
    | succ a₂ =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2 ^ a₁) 2, Nat.mul_comm (2 ^ a₂) 2,
        Nat.mul_assoc, Nat.mul_assoc] at h
      have hdiv : 2 ^ a₁ * (2 * b₁ + 1) = 2 ^ a₂ * (2 * b₂ + 1) := by omega
      obtain ⟨ha, hb⟩ := ih a₂ b₁ b₂ hdiv
      exact ⟨congrArg Nat.succ ha, hb⟩

private def encodeTerm : Term → Nat
  | Term.var n => 2 * n
  | Term.mul t₁ t₂ => 2 * (2 ^ (encodeTerm t₁) * (2 * encodeTerm t₂ + 1)) + 1

private theorem encodeTerm_inj : ∀ t₁ t₂ : Term, encodeTerm t₁ = encodeTerm t₂ → t₁ = t₂ := by
  intro t₁
  induction t₁ with
  | var n₁ =>
    intro t₂ h
    cases t₂ with
    | var n₂ =>
      simp only [encodeTerm] at h
      exact congrArg Term.var (by omega)
    | mul s₁ s₂ =>
      simp only [encodeTerm] at h
      omega
  | mul a₁ b₁ iha ihb =>
    intro t₂ h
    cases t₂ with
    | var n₂ =>
      simp only [encodeTerm] at h
      omega
    | mul a₂ b₂ =>
      simp only [encodeTerm] at h
      have h' : 2 ^ encodeTerm a₁ * (2 * encodeTerm b₁ + 1) =
          2 ^ encodeTerm a₂ * (2 * encodeTerm b₂ + 1) := by omega
      obtain ⟨ha, hb⟩ := two_pow_odd_inj _ _ _ _ h'
      exact congr (congrArg Term.mul (iha a₂ ha)) (ihb b₂ hb)

private def shiftTerm : Term → Term
  | Term.var n => Term.var (n + 1)
  | Term.mul a b => Term.mul (shiftTerm a) (shiftTerm b)

private theorem mem_evalTerm (S : Semigroup.{u}) :
    ∀ (G : List S.Carrier) (y : S.Carrier), y ∈ G →
    ∃ t : Term, evalTerm S (fun i => G.getD i (Classical.choice S.nonempty)) t = y := by
  intro G y hy
  induction G with
  | nil => simp at hy
  | cons g gs ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨Term.var 0, rfl⟩
    · obtain ⟨t, ht⟩ := ih hy
      have hshift : ∀ s : Term,
          evalTerm S (fun i => (g :: gs).getD i (Classical.choice S.nonempty)) (shiftTerm s) =
          evalTerm S (fun i => gs.getD i (Classical.choice S.nonempty)) s := by
        intro s
        induction s with
        | var n => rfl
        | mul a b iha ihb => simp only [shiftTerm, evalTerm, iha, ihb]
      exact ⟨shiftTerm t, (hshift t).trans ht⟩

private theorem inSubsemigroup_evalTerm (S : Semigroup.{u}) (G : List S.Carrier) :
    ∀ x : S.Carrier, InSubsemigroup S G x →
    ∃ t : Term, evalTerm S (fun i => G.getD i (Classical.choice S.nonempty)) t = x := by
  intro x hx
  induction hx with
  | mem y hy => exact mem_evalTerm S G y hy
  | mul a b _ _ iha ihb =>
    obtain ⟨ta, hta⟩ := iha
    obtain ⟨tb, htb⟩ := ihb
    exact ⟨Term.mul ta tb, by simp only [evalTerm, hta, htb]⟩

private theorem cantor_no_inj_bool_seq (g : (Nat → Bool) → Nat)
    (hg : ∀ r s : Nat → Bool, g r = g s → r = s) : False := by
  letI := Classical.propDecidable
  let diag : Nat → Bool := fun n =>
    if h : ∃ r : Nat → Bool, g r = n
    then !(Classical.choose h n)
    else false
  have hex : ∃ r : Nat → Bool, g r = g diag := ⟨diag, rfl⟩
  have hch : Classical.choose hex = diag := hg _ _ (Classical.choose_spec hex)
  have heq : diag (g diag) = !(Classical.choose hex (g diag)) := by
    dsimp only [diag]
    exact dite_eq_left hex
  rw [hch] at heq
  cases hval : diag (g diag) <;> rw [hval] at heq <;> cases heq

theorem not_isFinGen_of_inj_bool_seq (S : Semigroup.{u})
    (emb : (Nat → Bool) → S.Carrier)
    (hemb : ∀ r s : Nat → Bool, emb r = emb s → r = s) : ¬ IsFinGen S := by
  rintro ⟨G, hG⟩
  let g : (Nat → Bool) → Nat := fun r =>
    encodeTerm (Classical.choose (inSubsemigroup_evalTerm S G (emb r) (hG (emb r))))
  apply cantor_no_inj_bool_seq g
  intro r s hrs
  have hterm := encodeTerm_inj _ _ hrs
  have h1 := Classical.choose_spec (inSubsemigroup_evalTerm S G (emb r) (hG (emb r)))
  have h2 := Classical.choose_spec (inSubsemigroup_evalTerm S G (emb s) (hG (emb s)))
  rw [hterm] at h1
  exact hemb r s (h1.symm.trans h2)

theorem ultraproduct_pow_not_isFinGen (F : Semigroup.{u}) (hF : IsNontrivial F)
    (U : Ultrafilter) (hU : ∀ A, frechetFilter.sets A → U.sets A) :
    ¬ IsFinGen (Ultraproduct (powSemigroup F) U) := by
  rcases hF with ⟨a, b, hab⟩
  let emb : (Nat → Bool) → (Ultraproduct (powSemigroup F) U).Carrier := fun r =>
    Quotient.mk (ultraSetoid (powSemigroup F) U) (fun _ i => if r i.1 then a else b)
  apply not_isFinGen_of_inj_bool_seq _ emb
  intro r s hrs
  have heq : U.sets (fun n => (fun i : Fin (n + 1) => if r i.1 then a else b) =
      (fun i : Fin (n + 1) => if s i.1 then a else b)) :=
    (quotient_eq_iff _ _).mp hrs
  funext k
  apply Classical.byContradiction
  intro hne
  have hfrechet : U.sets (fun n => k < n + 1) := hU _ ⟨k, fun n hn => by omega⟩
  have hinter := U.inter_mem heq hfrechet
  apply U.empty_not_mem
  refine U.up_mem (fun n ⟨hfn, hk⟩ => ?_) hinter
  have hval := congrFun hfn ⟨k, hk⟩
  cases hrk : r k <;> cases hsk : s k
  · rw [hrk, hsk] at hne; exact hne rfl
  · rw [hrk, hsk] at hval; simp at hval; exact hab hval.symm
  · rw [hrk, hsk] at hval; simp at hval; exact hab hval
  · rw [hrk, hsk] at hne; exact hne rfl

private def finCons {α : Type u} {m : Nat} (c : α) (g : Fin m → α) : Fin (m + 1) → α :=
  fun i => match i with
  | ⟨0, _⟩ => c
  | ⟨j + 1, hj⟩ => g ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private def finTail {α : Type u} {m : Nat} (f : Fin (m + 1) → α) : Fin m → α :=
  fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

private theorem powSemigroup_isFinite (F : Semigroup.{u}) (hF_fin : IsFinite F) (n : Nat) :
    IsFinite (powSemigroup F n) := by
  rcases hF_fin with ⟨L, hL⟩
  have hpow_fin : ∀ m : Nat, ∃ Lf : List (Fin m → F.Carrier), ∀ f, f ∈ Lf := by
    intro m
    induction m with
    | zero =>
      refine ⟨[Fin.elim0], fun f => ?_⟩
      have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [hf]
    | succ m ih =>
      obtain ⟨Lm, hLm⟩ := ih
      refine ⟨L.flatMap (fun c => Lm.map (fun g => finCons c g)), fun f => ?_⟩
      rw [List.mem_flatMap]
      refine ⟨f ⟨0, Nat.zero_lt_succ m⟩, hL _, ?_⟩
      rw [List.mem_map]
      refine ⟨finTail f, hLm (finTail f), ?_⟩
      funext i
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => rfl
      | succ j => rfl
  exact hpow_fin (n + 1)

-- Main Theorem 1: For every nontrivial variety V, FG(V) is NOT elementary
theorem nontrivial_variety_fg_not_elementary (V : Variety.{u})
    (hV : ∃ S : Semigroup.{u}, V.mem S ∧ IsNontrivial S) :
    ¬ IsElementary (fun S => V.mem S ∧ IsFinGen S) := by
  rintro ⟨Th, hTh⟩
  obtain ⟨F, hF_mem, hF_fin, hF_nt⟩ := variety_has_finite_nontrivial V hV
  obtain ⟨U, hU⟩ := exists_nonprincipal_ultrafilter
  have hpow_models : ∀ n : Nat, Models (powSemigroup F n) Th := by
    intro n
    apply (hTh (powSemigroup F n)).mp
    exact ⟨V.closed_pow n hF_mem, isFinite_implies_isFinGen _ (powSemigroup_isFinite F hF_fin n)⟩
  have hM_models : Models (Ultraproduct (powSemigroup F) U) Th :=
    los_models (powSemigroup F) U Th hpow_models
  have hM_fg : IsFinGen (Ultraproduct (powSemigroup F) U) :=
    ((hTh _).mpr hM_models).2
  exact ultraproduct_pow_not_isFinGen F hF_nt U hU hM_fg

-- Main Theorem 2: For every nontrivial variety V, Fin(V) is NOT elementary
theorem nontrivial_variety_fin_not_elementary (V : Variety.{u})
    (hV : ∃ S : Semigroup.{u}, V.mem S ∧ IsNontrivial S) :
    ¬ IsElementary (fun S => V.mem S ∧ IsFinite S) := by
  rintro ⟨Th, hTh⟩
  obtain ⟨F, hF_mem, hF_fin, hF_nt⟩ := variety_has_finite_nontrivial V hV
  obtain ⟨U, hU⟩ := exists_nonprincipal_ultrafilter
  have hpow_models : ∀ n : Nat, Models (powSemigroup F n) Th := by
    intro n
    apply (hTh (powSemigroup F n)).mp
    exact ⟨V.closed_pow n hF_mem, powSemigroup_isFinite F hF_fin n⟩
  have hM_models : Models (Ultraproduct (powSemigroup F) U) Th :=
    los_models (powSemigroup F) U Th hpow_models
  have hM_fin : IsFinite (Ultraproduct (powSemigroup F) U) :=
    ((hTh _).mpr hM_models).2
  exact ultraproduct_pow_not_isFinGen F hF_nt U hU (isFinite_implies_isFinGen _ hM_fin)

-- Corollaries directly stating ¬ IsElementaryInclusiveVariety
theorem nontrivial_variety_fin_not_elementary_inclusive (V : Variety.{u})
    (hV : ∃ S : Semigroup.{u}, V.mem S ∧ IsNontrivial S) :
    ¬ IsElementaryInclusiveVariety (fun S => V.mem S ∧ IsFinite S) :=
  fun h => nontrivial_variety_fin_not_elementary V hV h.2

theorem nontrivial_variety_fg_not_elementary_inclusive (V : Variety.{u})
    (hV : ∃ S : Semigroup.{u}, V.mem S ∧ IsNontrivial S) :
    ¬ IsElementaryInclusiveVariety (fun S => V.mem S ∧ IsFinGen S) :=
  fun h => nontrivial_variety_fg_not_elementary V hV h.2

theorem trivialVariety_fin_isElementaryInclusive :
    IsElementaryInclusiveVariety.{u} (fun S => trivialVariety.mem S ∧ IsFinite S) := by
  rcases trivialVariety_isElementaryInclusive.{u} with ⟨⟨Incs, hIncs⟩, ⟨Th, hTh⟩⟩
  refine ⟨⟨Incs, fun S => ?_⟩, ⟨Th, fun S => ?_⟩⟩
  · dsimp only; rw [trivialVariety_fin_eq S]; exact hIncs S
  · dsimp only; rw [trivialVariety_fin_eq S]; exact hTh S

theorem trivialVariety_fg_isElementaryInclusive :
    IsElementaryInclusiveVariety.{u} (fun S => trivialVariety.mem S ∧ IsFinGen S) := by
  rcases trivialVariety_isElementaryInclusive.{u} with ⟨⟨Incs, hIncs⟩, ⟨Th, hTh⟩⟩
  refine ⟨⟨Incs, fun S => ?_⟩, ⟨Th, fun S => ?_⟩⟩
  · dsimp only; rw [trivialVariety_fg_eq S]; exact hIncs S
  · dsimp only; rw [trivialVariety_fg_eq S]; exact hTh S

theorem nontrivial_equational_variety_fin_not_elementary_inclusive
    (E : (Term × Term) → Prop)
    (hV : ∃ S : Semigroup.{u}, (equationalVariety.{u} E).mem S ∧ IsNontrivial S) :
    ¬ IsElementaryInclusiveVariety.{u} (fun S => (equationalVariety.{u} E).mem S ∧ IsFinite S) :=
  nontrivial_variety_fin_not_elementary_inclusive.{u} (equationalVariety.{u} E) hV

theorem nontrivial_equational_variety_fg_not_elementary_inclusive
    (E : (Term × Term) → Prop)
    (hV : ∃ S : Semigroup.{u}, (equationalVariety.{u} E).mem S ∧ IsNontrivial S) :
    ¬ IsElementaryInclusiveVariety.{u} (fun S => (equationalVariety.{u} E).mem S ∧ IsFinGen S) :=
  nontrivial_variety_fg_not_elementary_inclusive.{u} (equationalVariety.{u} E) hV

end LyapinProb6_8

-- ============================================================================
-- Axiom Verification
-- ============================================================================

#print axioms LyapinProb6_8.trivialVariety_isElementaryInclusive
#print axioms LyapinProb6_8.trivialVariety_fin_isElementaryInclusive
#print axioms LyapinProb6_8.trivialVariety_fg_isElementaryInclusive
#print axioms LyapinProb6_8.nontrivial_variety_fin_not_elementary_inclusive
#print axioms LyapinProb6_8.nontrivial_variety_fg_not_elementary_inclusive
#print axioms LyapinProb6_8.nontrivial_equational_variety_fin_not_elementary_inclusive
#print axioms LyapinProb6_8.nontrivial_equational_variety_fg_not_elementary_inclusive
