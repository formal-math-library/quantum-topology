/-
Lemmas on the Koszul exponent of a list of letters with degrees and on the Casimir tensor of a
metrized Lie superalgebra.
-/
import Canon.LieSuper.Koszul
import Canon.LieSuper.Metrized
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Koszul exponent and the Casimir tensor

## The Koszul exponent

The Koszul exponent `LieSuper.koszul` of a list of letters with degrees is additive for
concatenation up to a bilinear cross term, and taking out a letter that occurs twice with the
same degree changes it by the degree times the total degree of the stretch between the two
occurrences.

## The Casimir tensor of a metrized Lie superalgebra

Let `b` be a homogeneous basis of a metrized Lie superalgebra and `b*` the dual basis with respect
to the form, `B (b* i) (b j) = δ i j`. The Casimir tensor is `∑ i, b i ⊗ b* i`. The lemmas below
speak of a bilinear map `F` evaluated on this tensor, possibly with coefficients `s (|b i|)`
depending on the degree: such a sum

* does not depend on the homogeneous basis (`LieSuper.casimir_basis_indep`),
* is supersymmetric (`LieSuper.casimir_symm`),
* is invariant (`LieSuper.casimir_invariant`),
* vanishes for the bracket, if `2` is invertible (`LieSuper.casimir_bracket`).
-/

namespace LieSuper

section Sign

variable (R : Type*) [Ring R]

theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 :=
  (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i

@[simp]
theorem sign_zero : sign R 0 = 1 := by
  simp [sign]

@[simp]
theorem sign_one : sign R 1 = -1 := by
  simp [sign, ZMod.val_one]

theorem sign_add (a b : ZMod 2) : sign R (a + b) = sign R a * sign R b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · have h : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h]
    simp

theorem sign_mul_self (a : ZMod 2) : sign R a * sign R a = 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> simp

theorem sign_mul (i j : ZMod 2) : sign R (i * j) = (-1) ^ (i.val * j.val) := by
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    simp [ZMod.val_one]

end Sign

section Koszul

variable {α : Type*} [LinearOrder α]

/-- The total degree of a list of letters with degrees. -/
def degSum (l : List (α × ZMod 2)) : ZMod 2 :=
  (l.map Prod.snd).sum

/-- The contribution of two letters with degrees, the first standing before the second, to the
Koszul exponent. -/
def inv (x y : α × ZMod 2) : ZMod 2 :=
  if y.1 < x.1 then x.2 * y.2 else 0

/-- The cross term of the Koszul exponent of a concatenation. -/
def cross (l₁ l₂ : List (α × ZMod 2)) : ZMod 2 :=
  (l₁.map fun x => (l₂.map fun y => inv x y).sum).sum

omit [LinearOrder α] in
@[simp]
theorem degSum_nil : degSum ([] : List (α × ZMod 2)) = 0 :=
  rfl

omit [LinearOrder α] in
@[simp]
theorem degSum_cons (x : α × ZMod 2) (l : List (α × ZMod 2)) :
    degSum (x :: l) = x.2 + degSum l := by
  simp [degSum]

omit [LinearOrder α] in
@[simp]
theorem degSum_append (l₁ l₂ : List (α × ZMod 2)) :
    degSum (l₁ ++ l₂) = degSum l₁ + degSum l₂ := by
  simp [degSum]

theorem sum_map_inv (x : α × ZMod 2) (l : List (α × ZMod 2)) :
    (l.map fun y => inv x y).sum = x.2 * ((l.filter fun y => y.1 < x.1).map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : y.1 < x.1
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, mul_add]
      simp [inv, h]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp [inv, h]

theorem koszul_cons (x : α × ZMod 2) (l : List (α × ZMod 2)) :
    koszul (x :: l) = (l.map fun y => inv x y).sum + koszul l := by
  rw [sum_map_inv]
  rfl

@[simp]
theorem koszul_nil : koszul ([] : List (α × ZMod 2)) = 0 :=
  rfl

@[simp]
theorem cross_nil_left (l : List (α × ZMod 2)) : cross [] l = 0 :=
  rfl

@[simp]
theorem cross_nil_right (l : List (α × ZMod 2)) : cross l [] = 0 := by
  simp [cross]

theorem cross_cons_left (x : α × ZMod 2) (l₁ l₂ : List (α × ZMod 2)) :
    cross (x :: l₁) l₂ = (l₂.map fun y => inv x y).sum + cross l₁ l₂ := by
  simp [cross]

theorem cross_cons_right (y : α × ZMod 2) (l₁ l₂ : List (α × ZMod 2)) :
    cross l₁ (y :: l₂) = (l₁.map fun x => inv x y).sum + cross l₁ l₂ := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    rw [cross_cons_left, cross_cons_left, ih]
    simp only [List.map_cons, List.sum_cons]
    abel

theorem cross_append_right (l₁ l₂ l₂' : List (α × ZMod 2)) :
    cross l₁ (l₂ ++ l₂') = cross l₁ l₂ + cross l₁ l₂' := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    rw [cross_cons_left, cross_cons_left, cross_cons_left, ih]
    simp only [List.map_append, List.sum_append]
    abel

theorem koszul_append (l₁ l₂ : List (α × ZMod 2)) :
    koszul (l₁ ++ l₂) = koszul l₁ + koszul l₂ + cross l₁ l₂ := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    rw [List.cons_append, koszul_cons, koszul_cons, ih, cross_cons_left]
    simp only [List.map_append, List.sum_append]
    abel

/-- Moving a letter across a list in which it does not occur changes the Koszul exponent by the
degree of the letter times the total degree of the list. -/
theorem sum_inv_add_sum_inv (x : α × ZMod 2) (l : List (α × ZMod 2))
    (h : x.1 ∉ l.map Prod.fst) :
    (l.map fun y => inv x y).sum + (l.map fun y => inv y x).sum = x.2 * degSum l := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hy : x.1 ≠ y.1 := fun e => h (by simp [e])
    have hl : x.1 ∉ l.map Prod.fst := fun e => h (by
      simp only [List.map_cons, List.mem_cons]
      exact Or.inr e)
    have key : inv x y + inv y x = x.2 * y.2 := by
      rcases lt_or_gt_of_ne hy with h1 | h1
      · simp [inv, h1, not_lt_of_gt h1, mul_comm]
      · simp [inv, h1, not_lt_of_gt h1]
    simp only [List.map_cons, List.sum_cons, degSum_cons, mul_add]
    linear_combination key + ih hl

/-- Taking out a letter that occurs twice with the same degree changes the Koszul exponent by
the degree times the total degree of the stretch between the two occurrences, if the letter does
not occur in that stretch. -/
theorem koszul_remove (lu lv lz : List (α × ZMod 2)) (a : α) (p : ZMod 2)
    (hv : a ∉ lv.map Prod.fst) :
    koszul (lu ++ (a, p) :: (lv ++ (a, p) :: lz)) = koszul (lu ++ (lv ++ lz)) + p * degSum lv := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have key := sum_inv_add_sum_inv (a, p) lv hv
  have hself : inv (a, p) (a, p) = 0 := by simp [inv]
  rw [koszul_append, koszul_cons, koszul_append, koszul_cons, koszul_append, koszul_append,
    cross_cons_right, cross_append_right, cross_cons_right, cross_append_right,
    cross_cons_right]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hself]
  simp only [] at key
  linear_combination key + ((lu.map fun y => inv y (a, p)).sum +
    (lz.map fun y => inv (a, p) y).sum) * h2

/-- Exchanging two neighbours with different letters changes the Koszul exponent by the product
of their degrees. -/
theorem koszul_swap (l₁ l₂ : List (α × ZMod 2)) (x y : α × ZMod 2) (h : x.1 ≠ y.1) :
    koszul (l₁ ++ x :: y :: l₂) = koszul (l₁ ++ y :: x :: l₂) + x.2 * y.2 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have key : inv x y + inv y x = x.2 * y.2 := by
    rcases lt_or_gt_of_ne h with h1 | h1
    · simp [inv, h1, not_lt_of_gt h1, mul_comm]
    · simp [inv, h1, not_lt_of_gt h1]
  rw [koszul_append, koszul_cons, koszul_cons, koszul_append, koszul_cons, koszul_cons,
    cross_cons_right, cross_cons_right, cross_cons_right, cross_cons_right]
  simp only [List.map_cons, List.sum_cons]
  linear_combination key - (inv y x) * h2

end Koszul

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {I : Type*} [Fintype I] [DecidableEq I]

/-- An even form pairs elements of different degrees to zero. -/
theorem apply_eq_zero_of_ne (hev : g.IsEvenForm B) {p q : ZMod 2} (hpq : p ≠ q) {x y : L}
    (hx : x ∈ g.part p) (hy : y ∈ g.part q) : B x y = 0 := by
  rcases zmod_two_cases p with rfl | rfl <;> rcases zmod_two_cases q with rfl | rfl
  · exact absurd rfl hpq
  · exact (hev x hx y hy).1
  · exact (hev y hy x hx).2
  · exact absurd rfl hpq

/-- Every element is the sum of an element of degree `p` and an element of degree `p + 1`. -/
theorem exists_add_part (g : LieSuperalgebraB K L) (p : ZMod 2) (y : L) :
    ∃ u ∈ g.part p, ∃ v ∈ g.part (p + 1), u + v = y := by
  have h : y ∈ g.part 0 ⊔ g.part 1 := by
    rw [g.isCompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
  rcases zmod_two_cases p with rfl | rfl
  · exact ⟨u, hu, v, by simpa using hv, huv⟩
  · refine ⟨v, hv, u, ?_, by rw [add_comm]; exact huv⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11]
    exact hu

section Dual

variable (hB : B.Nondegenerate) (b : Basis I K L)

/-- The coordinates in a basis are the pairings with the dual basis. -/
theorem repr_eq_dualBasis (y : L) (k : I) : b.repr y k = B (B.dualBasis hB b k) y := by
  have h1 : B (B.dualBasis hB b k) y = ∑ j, b.repr y j * B (B.dualBasis hB b k) (b j) := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h1]
  simp [LinearMap.BilinForm.apply_dualBasis_left]

theorem sum_dualBasis_left (y : L) : ∑ j, B (B.dualBasis hB b j) y • b j = y := by
  conv_rhs => rw [← b.sum_repr y]
  exact Finset.sum_congr rfl fun j _ => by rw [repr_eq_dualBasis hB b]

theorem sum_dualBasis_right (y : L) : ∑ j, B y (b j) • B.dualBasis hB b j = y := by
  conv_rhs => rw [← (B.dualBasis hB b).sum_repr y]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.BilinForm.dualBasis_repr_apply]

/-- The dual basis of a homogeneous basis with respect to an even form is homogeneous, with the
same degrees. -/
theorem dualBasis_mem_part (hev : g.IsEvenForm B) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) (i : I) : B.dualBasis hB b i ∈ g.part (par i) := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_add_part g (par i) (B.dualBasis hB b i)
  have hv0 : v = 0 := by
    refine hB.1 v fun z => ?_
    have hlin : B v = 0 := by
      refine b.ext fun j => ?_
      rw [LinearMap.zero_apply]
      by_cases hj : par j = par i
      · exact apply_eq_zero_of_ne hev (by rw [hj]; simp) hv (hb j)
      · have hji : j ≠ i := fun e => hj (by rw [e])
        have h1 : B (B.dualBasis hB b i) (b j) = 0 := by
          rw [LinearMap.BilinForm.apply_dualBasis_left, if_neg hji]
        have h2 : B u (b j) = 0 := apply_eq_zero_of_ne hev (Ne.symm hj) hu (hb j)
        rw [← huv, map_add, LinearMap.add_apply, h2, zero_add] at h1
        exact h1
    rw [hlin, LinearMap.zero_apply]
  rw [← huv, hv0, add_zero]
  exact hu

end Dual

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- **Invariance of the Casimir tensor.** For `X` of degree `d` the sum over a homogeneous basis
of `s₁ • F [X, b i] (b* i) + s₂ • F (b i) [X, b* i]` vanishes, if the coefficients, which depend
on the degree `p` of `b i`, satisfy `s₂ p = (-1)^(d p) s₁ (p + d)`. -/
theorem casimir_invariant (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) {d : ZMod 2} {X : L} (hX : X ∈ g.part d)
    (F : L →ₗ[K] L →ₗ[K] M) (s₁ s₂ : ZMod 2 → K)
    (hs : ∀ p, s₂ p = sign K (d * p) * s₁ (p + d)) :
    ∑ i, (s₁ (par i) • F (g.bracket X (b i)) (B.dualBasis h.nondegenerate b i) +
      s₂ (par i) • F (b i) (g.bracket X (B.dualBasis h.nondegenerate b i))) = 0 := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  have t1 : ∑ i, s₁ (par i) • F (g.bracket X (b i)) (bd i) =
      ∑ i, ∑ k, (s₁ (par i) * B (bd k) (g.bracket X (b i))) • F (b k) (bd i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← sum_dualBasis_left h.nondegenerate b (g.bracket X (b i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, ← hbd]
  have t2 : ∑ i, s₂ (par i) • F (b i) (g.bracket X (bd i)) =
      ∑ i, ∑ k, (s₂ (par k) * B (g.bracket X (bd k)) (b i)) • F (b k) (bd i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← sum_dualBasis_right h.nondegenerate b (g.bracket X (bd i))]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← hbd]
  rw [Finset.sum_add_distrib, t1, t2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← add_smul]
  have hk : bd k ∈ g.part (par k) := dualBasis_mem_part h.nondegenerate b h.even hb k
  have hbr := g.bracket_skew d (par k) X (bd k) hX hk
  have key : s₁ (par i) * B (bd k) (g.bracket X (b i)) +
      s₂ (par k) * B (g.bracket X (bd k)) (b i) = 0 := by
    rw [hbr]
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h.invariant (bd k) X (b i)]
    by_cases hpar : par k = d + par i
    · have hp : par k + d = par i := by
        rw [hpar, add_comm d, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hs (par k), sign_mul, hp]
      have hsq : ((-1 : K) ^ (d.val * (par k).val)) * ((-1 : K) ^ (d.val * (par k).val)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      linear_combination (-(s₁ (par i) * B (bd k) (g.bracket X (b i)))) * hsq
    · have h0 : B (bd k) (g.bracket X (b i)) = 0 :=
        apply_eq_zero_of_ne h.even hpar hk (g.bracket_mem d (par i) X (b i) hX (hb i))
      rw [h0]
      simp
  rw [key, zero_smul]

/-- **Supersymmetry of the Casimir tensor.** -/
theorem casimir_symm (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) (F : L →ₗ[K] L →ₗ[K] M) (s : ZMod 2 → K) :
    ∑ i, s (par i) • F (b i) (B.dualBasis h.nondegenerate b i) =
      ∑ i, (s (par i) * sign K (par i)) • F (B.dualBasis h.nondegenerate b i) (b i) := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  have t1 : ∑ i, s (par i) • F (b i) (bd i) =
      ∑ i, ∑ j, (s (par i) * B (b i) (b j)) • F (bd j) (bd i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← sum_dualBasis_right h.nondegenerate b (b i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, ← hbd]
  have t2 : ∑ i, (s (par i) * sign K (par i)) • F (bd i) (b i) =
      ∑ i, ∑ j, (s (par j) * sign K (par j) * B (b j) (b i)) • F (bd j) (bd i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← sum_dualBasis_right h.nondegenerate b (b i)]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← hbd]
  rw [t1, t2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  by_cases hij : par i = par j
  · rw [h.supersymmetric (par i) (par j) (b i) (b j) (hb i) (hb j), hij]
    have hs : (-1 : K) ^ ((par j).val * (par j).val) = sign K (par j) := by
      rcases zmod_two_cases (par j) with e | e <;> rw [e] <;> simp [ZMod.val_one]
    rw [hs]
    ring
  · rw [apply_eq_zero_of_ne h.even hij (hb i) (hb j),
      apply_eq_zero_of_ne h.even (Ne.symm hij) (hb j) (hb i)]
    simp

/-- The Casimir tensor is killed by the bracket, if `2` is invertible. -/
theorem casimir_bracket (h2 : (2 : K) ≠ 0) (h : g.IsMetrized B) (b : Basis I K L)
    {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) (s : ZMod 2 → K) :
    ∑ i, s (par i) • g.bracket (b i) (B.dualBasis h.nondegenerate b i) = 0 := by
  have key := casimir_symm h b hb g.bracket s
  have h3 : ∑ i, (s (par i) * sign K (par i)) •
      g.bracket (B.dualBasis h.nondegenerate b i) (b i) =
      -∑ i, s (par i) • g.bracket (b i) (B.dualBasis h.nondegenerate b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk := dualBasis_mem_part h.nondegenerate b h.even hb i
    rw [g.bracket_skew (par i) (par i) _ _ hk (hb i)]
    have hs : (-1 : K) ^ ((par i).val * (par i).val) = sign K (par i) := by
      rcases zmod_two_cases (par i) with e | e <;> rw [e] <;> simp [ZMod.val_one]
    rw [hs, smul_neg, smul_smul, mul_assoc, sign_mul_self, mul_one]
  rw [h3] at key
  have h4 : (2 : K) • ∑ i, s (par i) • g.bracket (b i) (B.dualBasis h.nondegenerate b i) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [key]
    rw [neg_add_cancel]
  exact (smul_eq_zero.mp h4).resolve_left h2

/-- **The Casimir tensor does not depend on the homogeneous basis.** -/
theorem casimir_basis_indep (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) {I' : Type*} [Fintype I'] [DecidableEq I']
    (b' : Basis I' K L) {par' : I' → ZMod 2} (hb' : ∀ j, b' j ∈ g.part (par' j))
    (F : L →ₗ[K] L →ₗ[K] M) (s : ZMod 2 → K) :
    ∑ j, s (par' j) • F (b' j) (B.dualBasis h.nondegenerate b' j) =
      ∑ i, s (par i) • F (b i) (B.dualBasis h.nondegenerate b i) := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  set bd' := B.dualBasis h.nondegenerate b' with hbd'
  have t1 : ∑ j, s (par' j) • F (b' j) (bd' j) =
      ∑ j, ∑ i, ∑ k, (s (par i) * (B (bd i) (b' j) * B (bd' j) (b k))) • F (b i) (bd k) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← sum_dualBasis_left h.nondegenerate b (b' j),
      ← sum_dualBasis_right h.nondegenerate b (bd' j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, ← hbd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hij : par i = par' j
    · rw [hij]
      congr 1
      ring
    · have h0 : B (bd i) (b' j) = 0 := apply_eq_zero_of_ne h.even hij
        (dualBasis_mem_part h.nondegenerate b h.even hb i) (hb' j)
      rw [h0]
      simp
  rw [t1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have t2 : ∀ k, ∑ j, (s (par i) * (B (bd i) (b' j) * B (bd' j) (b k))) • F (b i) (bd k) =
      (s (par i) * if k = i then 1 else 0) • F (b i) (bd k) := by
    intro k
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    congr 2
    have e : ∑ j, B (bd i) (b' j) * B (bd' j) (b k) = B (bd i) (b k) := by
      conv_rhs => rw [← sum_dualBasis_left h.nondegenerate b' (b k)]
      simp only [map_sum, map_smul, smul_eq_mul, ← hbd']
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e, hbd, LinearMap.BilinForm.apply_dualBasis_left]
  simp only [t2]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end LieSuper
