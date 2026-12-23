import Canon.Lemmas.LieSuper.Ladder.BrauerTensor

/-!
# The supercommutator of antisymmetric tensors with two indices

In the setting of `LieSuper.FormData`, the matrices that preserve the form correspond, by
lowering an index with the inverse form, to the tensors with two indices that are antisymmetric
in the graded sense. This file computes, in these terms, the double supercommutator
`[x, [y, z]]` where `z` runs over the tensors `zcas c d`, the antisymmetrised inverse form with
the indices `c`, `d` fixed: up to sign its entry at `a`, `b` is the entry at `a`, `b`, `c`, `d`
of `H (x ⊗ y)`, for the operator `H = A (s₂ - e₂)` of `LieSuper.FormData.ladder`.

## Main definitions

* `LieSuper.FormData.IsSkew`: antisymmetry in the graded sense.
* `LieSuper.FormData.hbr`: the supercommutator of matrices, with lowered indices.
* `LieSuper.FormData.zcas`: the tensors `(Gi a d * Gi b c - κ a b * Gi a c * Gi b d) / 2`.
* `LieSuper.FormData.tprod`: the product `x a b * y c d` of two tensors with two indices.

## Main results

* `LieSuper.FormData.neg_hbr_hbr_zcas`: `-[x, [y, zcas c d]] a b = H (x ⊗ y) a b c d`.
-/

open Finset

/- The sums are evaluated with one fixed list of rewriting rules, of which every proof uses a
part. -/
set_option linter.unusedSimpArgs false

namespace LieSuper

namespace FormData

variable {K : Type*} [Field K] {I : Type*} (F : FormData K I)

/-- The sign `(-1)^((ε a + ε p) (ε p + ε b))` in the entry at `a`, `b` of the supercommutator of
two matrices, for the summation index `p`. -/
def sgm (a p b : I) : K := F.κ a p * F.κ a b * F.sg p * F.κ p b

/-- The sign `sgm a p b` is the power `(-1)^((ε a + ε p) (ε p + ε b))`. -/
theorem neg_one_pow_eq_sgm (a p b : I) :
    (-1 : K) ^ ((F.ε a + F.ε p).val * (F.ε p + F.ε b).val) = F.sgm a p b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases F.ε_cases a with ha | ha <;> rcases F.ε_cases p with hp | hp <;>
    rcases F.ε_cases b with hb | hb <;> simp [sgm, κ, sg, ha, hp, hb, ZMod.val_one, h11]

/-- The sign `sgm a p b` does not change when `a` is replaced by its partner. -/
@[simp]
theorem sgm_bar_left (a p b : I) : F.sgm (F.bar a) p b = F.sgm a p b := by simp [sgm]

/-- The sign `sgm a p b` does not change when `p` is replaced by its partner. -/
@[simp]
theorem sgm_bar_mid (a p b : I) : F.sgm a (F.bar p) b = F.sgm a p b := by simp [sgm]

/-- The sign `sgm a p b` does not change when `b` is replaced by its partner. -/
@[simp]
theorem sgm_bar_right (a p b : I) : F.sgm a p (F.bar b) = F.sgm a p b := by simp [sgm]

/-- A tensor with two indices is antisymmetric in the graded sense. -/
def IsSkew (x : I → I → K) : Prop := ∀ a b, x b a = -(F.κ a b * x a b)

/-- The product of two tensors with two indices. -/
def tprod (x y : I → I → K) : Tensor₄ K I := fun a b c d => x a b * y c d

/-- The entries of the product of two tensors with two indices. -/
theorem tprod_apply (x y : I → I → K) (a b c d : I) : tprod x y a b c d = x a b * y c d := rfl

/-- The product `x ⊗ y` is antisymmetric in the places `1, 2` if `x` is antisymmetric in the graded
sense. -/
theorem s₁_tprod {x : I → I → K} (hx : F.IsSkew x) (y : I → I → K) :
    F.s₁ (tprod x y) = -tprod x y := by
  funext a b c d
  simp only [s₁_apply, tprod_apply, Pi.neg_apply, hx a b]
  linear_combination (-(x a b * y c d)) * F.κ_mul_self a b

/-- The product `x ⊗ y` is antisymmetric in the places `3, 4` if `y` is antisymmetric in the graded
sense. -/
theorem s₃_tprod (x : I → I → K) {y : I → I → K} (hy : F.IsSkew y) :
    F.s₃ (tprod x y) = -tprod x y := by
  funext a b c d
  simp only [s₃_apply, tprod_apply, Pi.neg_apply, hy c d]
  linear_combination (-(x a b * y c d)) * F.κ_mul_self c d

variable [Fintype I]

/-- The supercommutator of two matrices in terms of the matrices with lowered second index. -/
def hbr (x y : I → I → K) : I → I → K := fun a b =>
  ∑ p, F.γ p * (x a p * y (F.bar p) b - F.sgm a p b * (y a p * x (F.bar p) b))

/-- The product of two matrices in terms of the matrices with lowered second index. -/
def mid (x y : I → I → K) (a d : I) : K := ∑ p, F.γ p * (x a p * y (F.bar p) d)

/-- For antisymmetric tensors `x` and `y`, a sum of products `y c p * x (bar p) b` with the signs of
two supercommutators is, after the change of summation index `p ↦ bar p`, a signed entry of the
product `mid x y`. -/
theorem sum_skew_reindex {x y : I → I → K} (hx : F.IsSkew x) (hy : F.IsSkew y) (a b c : I) :
    ∑ p, F.γ p * (F.sgm a p b * (F.sgm a c p * (y c p * x (F.bar p) b))) =
      F.sg c * F.κ a b * F.κ a c * F.mid x y b c := by
  rw [mid, mul_sum, ← Equiv.sum_comp F.barEquiv]
  refine sum_congr rfl fun p _ => ?_
  simp only [barEquiv_apply, bar_bar]
  rw [hy (F.bar p) c, hx b p, γ_bar']
  rcases F.ε_cases a with ha | ha <;> rcases F.ε_cases b with hb | hb <;>
    rcases F.ε_cases c with hc | hc <;> rcases F.ε_cases p with hp | hp <;>
    simp only [sgm, κ, sg, ε_bar, ha, hb, hc, hp, zero_ne_one, and_self, and_true, true_and,
      and_false, false_and, if_true, if_false] <;> ring

variable [DecidableEq I]

/-- The antisymmetrised inverse form with the last two indices fixed. -/
def zcas (c d : I) : I → I → K := fun a b =>
  2⁻¹ * (F.Gi a d * F.Gi b c - F.κ a b * (F.Gi a c * F.Gi b d))

omit [Fintype I] in
/-- The entries of the tensor `zcas c d`. -/
theorem zcas_apply (c d a b : I) :
    F.zcas c d a b = 2⁻¹ * (F.Gi a d * F.Gi b c - F.κ a b * (F.Gi a c * F.Gi b d)) := rfl

/-- The supercommutator of a tensor `y` with the tensor `zcas c d`, evaluated. -/
theorem hbr_zcas (y : I → I → K) (c d a b : I) :
    F.hbr y (F.zcas c d) a b = 2⁻¹ * (y a d * F.Gi b c - F.κ c b * (y a c * F.Gi b d) -
      F.sg c * (F.sgm a c b * (F.Gi a d * y c b)) +
      F.sg d * (F.sgm a d b * (F.κ a d * (F.Gi a c * y d b)))) := by
  simp only [hbr, zcas_apply, Gi, mul_ite, ite_mul, mul_zero, zero_mul, bar_bar, bar_inj,
    Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq, sum_ite_eq_bar, Finset.mem_univ,
    if_true, κ_bar_left, κ_bar_right, ε_bar, Finset.sum_const_zero, mul_sub, sub_mul,
    Finset.sum_sub_distrib, sub_zero, zero_sub]
  split_ifs <;>
    simp only [Finset.sum_ite_eq, Finset.sum_const_zero, Finset.mem_univ, if_true, sub_zero,
      zero_sub, mul_zero, add_zero, zero_add, neg_zero, sgm, κ_bar_left, κ_bar_right, sg_bar,
      γ_bar'] <;>
    rcases F.γ_cases c with gc | gc <;> rcases F.γ_cases d with gd | gd <;>
    simp only [gc, gd] <;> ring

/-- The double supercommutator with the tensors `zcas c d`, evaluated. -/
theorem hbr_hbr_zcas {x y : I → I → K} (hx : F.IsSkew x) (hy : F.IsSkew y) (a b c d : I) :
    F.hbr x (F.hbr y (F.zcas c d)) a b =
      2⁻¹ * (F.Gi b c * F.mid x y a d - F.κ c b * (F.Gi b d * F.mid x y a c) -
          F.sg c * (F.sgm d c b * (x a d * y c b)) +
          F.sg d * (F.sgm c d b * (F.κ c d * (x a c * y d b)))) -
        2⁻¹ * (F.sg c * (F.sgm a c b * (y a d * x c b)) -
          F.sg d * (F.sgm a d b * (F.κ c d * (y a c * x d b))) -
          F.sg c * (F.Gi a d * (F.sg c * F.κ a b * F.κ a c * F.mid x y b c)) +
          F.sg d * (F.κ a d * (F.Gi a c * (F.sg d * F.κ a b * F.κ a d * F.mid x y b d)))) := by
  have P1 : ∑ p, F.γ p * (x a p * (y (F.bar p) d * F.Gi b c)) = F.Gi b c * F.mid x y a d := by
    rw [mid, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have P2 : ∑ p, F.γ p * (x a p * (F.κ c b * (y (F.bar p) c * F.Gi b d))) =
      F.κ c b * (F.Gi b d * F.mid x y a c) := by
    rw [mid, mul_sum, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have P3 : ∑ p, F.γ p * (x a p * (F.sg c * (F.sgm (F.bar p) c b * (F.Gi (F.bar p) d * y c b)))) =
      F.sg c * (F.sgm d c b * (x a d * y c b)) := by
    simp only [Gi, bar_bar, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sgm_bar_left]
    rcases F.γ_cases d with g | g <;> simp only [g] <;> ring
  have P4 : ∑ p, F.γ p * (x a p * (F.sg d * (F.sgm (F.bar p) d b *
      (F.κ (F.bar p) d * (F.Gi (F.bar p) c * y d b))))) =
      F.sg d * (F.sgm c d b * (F.κ c d * (x a c * y d b))) := by
    simp only [Gi, bar_bar, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sgm_bar_left, κ_bar_left]
    rcases F.γ_cases c with g | g <;> simp only [g] <;> ring
  have P5 : ∑ p, F.γ p * (F.sgm a p b * (y a d * F.Gi p c * x (F.bar p) b)) =
      F.sg c * (F.sgm a c b * (y a d * x c b)) := by
    simp only [Gi, bar_bar, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq_bar, sgm_bar_mid,
      γ_bar']
    rcases F.γ_cases c with g | g <;> rcases F.ε_cases c with h | h <;>
      simp only [g, sg, ε_bar, h, zero_ne_one, if_true, if_false] <;> ring
  have P6 : ∑ p, F.γ p * (F.sgm a p b * (F.κ c p * (y a c * F.Gi p d) * x (F.bar p) b)) =
      F.sg d * (F.sgm a d b * (F.κ c d * (y a c * x d b))) := by
    simp only [Gi, bar_bar, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq_bar, sgm_bar_mid,
      γ_bar', κ_bar_right]
    rcases F.γ_cases d with g | g <;> rcases F.ε_cases d with h | h <;>
      simp only [g, sg, ε_bar, h, zero_ne_one, if_true, if_false] <;> ring
  have P7 : ∑ p, F.γ p * (F.sgm a p b * (F.sg c * (F.sgm a c p * (F.Gi a d * y c p)) *
      x (F.bar p) b)) = F.sg c * (F.Gi a d * (F.sg c * F.κ a b * F.κ a c * F.mid x y b c)) := by
    rw [← F.sum_skew_reindex hx hy a b c, mul_sum, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have P8 : ∑ p, F.γ p * (F.sgm a p b * (F.sg d * (F.sgm a d p * (F.κ a d *
      (F.Gi a c * y d p))) * x (F.bar p) b)) =
      F.sg d * (F.κ a d * (F.Gi a c * (F.sg d * F.κ a b * F.κ a d * F.mid x y b d))) := by
    rw [← F.sum_skew_reindex hx hy a b d, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  rw [← P1, ← P2, ← P3, ← P4, ← P5, ← P6, ← P7, ← P8]
  simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [hbr_zcas, hbr_zcas]
  ring

/-- The double supercommutator `[x, [y, z]]` of two antisymmetric tensors with the tensors
`z = zcas c d` is, up to sign, the operator `H = A (s₂ - e₂)` on `x ⊗ y`. -/
theorem neg_hbr_hbr_zcas {x y : I → I → K} (hx : F.IsSkew x) (hy : F.IsSkew y) (a b c d : I) :
    -F.hbr x (F.hbr y (F.zcas c d)) a b = F.ladder (tprod x y) a b c d := by
  have hR : F.ladder (tprod x y) a b c d =
      2⁻¹ * (F.κ b c * (x a c * y b d) - F.κ a b * (F.κ a c * (x b c * y a d)) -
          F.κ c d * (F.κ b d * (x a d * y b c)) +
          F.κ a b * (F.κ c d * (F.κ a d * (x b d * y a c)))) -
        2⁻¹ * (F.Gi b c * F.mid x y a d - F.κ a b * (F.Gi a c * F.mid x y b d) -
          F.κ c d * (F.Gi b d * F.mid x y a c) +
          F.κ a b * (F.κ c d * (F.Gi a d * F.mid x y b c))) := by
    simp only [ladder_apply, asym_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      s₁_apply, s₂_apply, s₃_apply, e₂_apply, tprod_apply, mid]
  have g1 : F.Gi b d * F.κ c b = F.Gi b d * F.κ c d := (F.Gi_mul_κ' b d c).symm
  have g2 : F.Gi a d * F.κ a c = F.Gi a d * F.κ c d := by
    rw [← F.Gi_mul_κ a d c, F.κ_comm d c]
  rw [F.hbr_hbr_zcas hx hy, hR, hx b c, hx b d, hy b c, hy b d]
  linear_combination (norm := skip) (2⁻¹ * F.mid x y a c) * g1 -
    (2⁻¹ * F.κ a b * F.mid x y b c) * g2
  rcases F.ε_cases a with ha | ha <;> rcases F.ε_cases b with hb | hb <;>
    rcases F.ε_cases c with hc | hc <;> rcases F.ε_cases d with hd | hd <;>
    simp only [sgm, κ, sg, ha, hb, hc, hd, zero_ne_one, and_self, and_true, true_and,
      and_false, false_and, if_true, if_false] <;> ring

/-! ### The tensors `zcas` and the complete contraction -/

omit [Fintype I] in
/-- The tensors `zcas c d` are antisymmetric in the graded sense. -/
theorem isSkew_zcas (c d : I) : F.IsSkew (F.zcas c d) := by
  intro a b
  rw [zcas_apply, zcas_apply, F.κ_comm b a]
  linear_combination (-(2⁻¹ * (F.Gi a c * F.Gi b d))) * F.κ_mul_self a b

omit [Fintype I] in
/-- The antisymmetrised tensor `cas` is twice the tensor `zcas`: `A cas a b c d = 2 * zcas c d a b`.
-/
theorem asym_cas_apply (a b c d : I) : F.asym F.cas a b c d = 2 * F.zcas c d a b := by
  have g : F.κ c d * (F.Gi a c * F.Gi b d) = F.κ a b * (F.Gi a c * F.Gi b d) := by
    linear_combination F.Gi b d * F.Gi_mul_κ a c d + F.Gi a c * F.Gi_mul_κ' b d a
  rw [asym_apply, F.s₁_s₃_cas]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, s₁_apply, s₃_apply,
    cas_apply, zcas_apply]
  linear_combination (-2⁻¹ : K) * g

omit [DecidableEq I] in
/-- The complete contraction is invariant under the exchange of the two pairs of places. -/
theorem contr_tau (T : Tensor₄ K I) : F.contr (F.tau T) = F.contr T := by
  rw [contr, contr]
  simp only [tau_apply, κ_bar_left, κ_bar_right, mul_sum]
  rw [sum_comm, ← Equiv.sum_comp F.barEquiv]
  refine sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp F.barEquiv]
  refine sum_congr rfl fun q _ => ?_
  simp only [barEquiv_apply, bar_bar, κ_bar_left, κ_bar_right, κ_self, γ_bar']
  rcases F.ε_cases q with hq | hq <;> rcases F.ε_cases r with hr | hr <;>
    simp only [κ, sg, ε_bar, hq, hr, zero_ne_one, and_self, and_true, true_and, and_false,
      false_and, if_true, if_false] <;> ring

variable [CharZero K]

/-- The tensor `zcas c d` represents the evaluation at `c`, `d` of the antisymmetric tensors
with respect to the complete contraction. -/
theorem contr_tprod_zcas {x : I → I → K} (hx : F.IsSkew x) (c d : I) :
    F.contr (tprod x (F.zcas c d)) = x c d := by
  simp only [contr, tprod_apply, zcas_apply, Gi, bar_bar, κ_bar_left, κ_bar_right, mul_sub,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : (2⁻¹ : K) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  rw [hx c d]
  rcases F.γ_cases c with gc | gc <;> rcases F.γ_cases d with gd | gd <;> simp only [gc, gd] <;>
    linear_combination x c d * h2 + (2⁻¹ * x c d) * F.κ_mul_self c d

/-- The antisymmetrised tensor `cas` is an eigenvector of `H`, with eigenvalue `-(δ - 2)`. -/
theorem ladder_asym_cas : F.ladder (F.asym F.cas) = -(F.δ - 2) • F.asym F.cas := by
  rw [ladder_apply, asym_s₂_asym_cas, e₂_asym_cas, LinearMap.map_smul]
  module

end FormData

end LieSuper
