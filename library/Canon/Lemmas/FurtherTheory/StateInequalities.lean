/-
Inequalities for states of C*-algebras.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.States

/-!
# Inequalities for states

The Cauchy–Schwarz inequality of a state and the second moment of a centred element.

* `FurtherTheory.sq_re_apply_star_mul_le`: Cauchy–Schwarz.
* `FurtherTheory.apply_star_mul_self_sub`: the variance.
* `FurtherTheory.eq_zero_of_forall_nonneg`: a positive affine form has no linear part.
-/

open scoped ComplexOrder InnerProductSpace
open CStarAlgebra (IsState)

namespace FurtherTheory

universe u

variable {A : Type u} [CStarAlgebra A] {ψ : A →ₗ[ℂ] ℂ}

/-- A state respects the involution. -/
theorem apply_star (hψ : IsState ψ) (a : A) : ψ (star a) = star (ψ a) := by
  obtain ⟨H, _, _, _, π, Ω, -, h⟩ := hψ.exists_gns
  rw [h, h, StarHomClass.map_star π, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

/-- Cauchy–Schwarz for the real part of a state on `star x * y`. -/
theorem sq_re_apply_star_mul_le (hψ : IsState ψ) (x y : A) :
    (ψ (star x * y)).re ^ 2 ≤ (ψ (star x * x)).re * (ψ (star y * y)).re := by
  obtain ⟨H, _, _, _, π, Ω, -, h⟩ := hψ.exists_gns
  have key : ∀ u v : A, ψ (star u * v) = ⟪π u Ω, π v Ω⟫_ℂ := fun u v => by
    rw [h, map_mul, StarHomClass.map_star π, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [key, key, key]
  simp only [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) 2

/-- The second moment of a centred element is the variance. -/
theorem apply_star_mul_self_sub (hψ : IsState ψ) (a : A) :
    (ψ (star (a - ψ a • 1) * (a - ψ a • 1))).re = (ψ (star a * a)).re - ‖ψ a‖ ^ 2 := by
  simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, map_sub, map_smul, hψ.apply_one, smul_eq_mul, apply_star hψ]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- If `x + c̄ z` is nonnegative for every complex `c`, then `z = 0`. -/
theorem eq_zero_of_forall_nonneg {x z : ℂ} (h : ∀ c : ℂ, 0 ≤ x + star c * z) : z = 0 := by
  by_contra hne
  have hsq : 0 < Complex.normSq z := Complex.normSq_pos.2 hne
  obtain ⟨t, ht⟩ := exists_nat_gt (x.re / Complex.normSq z)
  have := (Complex.nonneg_iff.1 (h (-(t : ℂ) * z))).1
  rw [star_mul', star_neg, Complex.star_def, Complex.conj_natCast, neg_mul, neg_mul,
    Complex.add_re, Complex.neg_re, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith [(div_lt_iff₀ hsq).1 ht]

end FurtherTheory
