import Canon.Lemmas.FurtherProofs.SeidelSmith.BlockPolynomial
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The mirror image of the slice

The map `P(x) ↦ (-1)ⁿ J conj (P(-conj x)) J⁻¹` of polynomials of `2 × 2` matrices is an
antilinear isometry of the slice, its own inverse.  It carries the fibre over a configuration to
the fibre over its mirror image in the imaginary axis.

## Main definitions

* `FurtherTheory.SymplecticKhovanov.mirror n`

## Main results

* `FurtherTheory.SymplecticKhovanov.mirror_mem_fibre`
-/

open Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The mirror image as an antilinear map: the block `Y i` goes to `(-1)^(i+1) J conj (Y i) J⁻¹`. -/
private def mirrorMap (n : ℕ) : Slice n →ₗ⋆[ℂ] Slice n where
  toFun y := ⟨WithLp.toLp 2 fun p =>
    (-1) ^ (p.1.val + 1 + p.2.1.val + p.2.2.val) * conj (y.1 (p.1, p.2.1.rev, p.2.2.rev)),
    fun i hi => by
      have h := congrArg conj (y.2 i hi)
      simp only [map_add, map_zero] at h
      simp [hi, Fin.rev]
      linear_combination -h⟩
  map_add' y z := by
    ext p
    simp [mul_add]
  map_smul' c y := by
    ext p
    simp
    ring

private theorem mirrorMap_apply (y : Slice n) (i : Fin n) (a b : Fin 2) :
    (mirrorMap n y).1 (i, a, b) =
      (-1) ^ (i.val + 1 + a.val + b.val) * conj (y.1 (i, a.rev, b.rev)) :=
  rfl

private theorem mirrorMap_involutive : Function.Involutive (mirrorMap n) := fun y => by
  refine Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => ?_)
  have h : (-1 : ℂ) ^ (i.val + 1 + a.val + b.val) *
      (-1) ^ (i.val + 1 + a.rev.val + b.rev.val) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨i.val + 2, by simp only [Fin.val_rev]; omega⟩
  rw [mirrorMap_apply, mirrorMap_apply, map_mul, Complex.conj_conj, ← mul_assoc, Fin.rev_rev,
    Fin.rev_rev, map_pow, map_neg, map_one, h, one_mul]

private theorem norm_mirrorMap (y : Slice n) : ‖mirrorMap n y‖ = ‖y‖ := by
  rw [Submodule.coe_norm, Submodule.coe_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (Fin.revPerm.prodCongr Fin.revPerm)) _ _
    fun ⟨i, a, b⟩ => ?_
  rw [mirrorMap_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_conj]
  rfl

/-- The mirror image on the slice, an antilinear isometry. -/
def mirror (n : ℕ) : Slice n ≃ₗᵢ⋆[ℂ] Slice n where
  toLinearEquiv := LinearEquiv.ofInvolutive (mirrorMap n) mirrorMap_involutive
  norm_map' := norm_mirrorMap

theorem mirror_apply (y : Slice n) (i : Fin n) (a b : Fin 2) : (mirror n y).1 (i, a, b) =
    (-1) ^ (i.val + 1 + a.val + b.val) * conj (y.1 (i, a.rev, b.rev)) :=
  rfl

theorem mirror_mirror (y : Slice n) : mirror n (mirror n y) = y :=
  mirrorMap_involutive y

/-- The lower terms of the mirror image. -/
theorem tail_mirror (y : Slice n) (a b : Fin 2) : tail (mirror n y) a b =
    (-1) ^ (n + a.val + b.val) * ((tail y a.rev b.rev).map (starRingEnd ℂ)).comp (-X) := by
  change (∑ i : Fin n, monomial (n - 1 - i) ((mirror n y).1 (i, a, b)) : ℂ[X]) =
    _ * ((∑ i : Fin n, monomial (n - 1 - i) (y.1 (i, a.rev, b.rev)) : ℂ[X]).map _).comp _
  rw [Polynomial.map_sum, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (-1 : ℂ[X]) ^ (n + a.val + b.val) * (-1) ^ (n - 1 - i.val) =
      C ((-1) ^ (i.val + 1 + a.val + b.val)) := by
    rw [← pow_add, show n + a.val + b.val + (n - 1 - i.val) =
      i.val + 1 + a.val + b.val + 2 * (n - 1 - i.val) by omega, pow_add, pow_mul]
    simp
  rw [mirror_apply, map_monomial, monomial_comp, neg_pow (X : ℂ[X]), mul_left_comm,
    ← mul_assoc ((-1) ^ _), h, ← C_mul_X_pow_eq_monomial, C_mul]
  ring

/-- The mirror image as a polynomial. -/
theorem blockPolynomial_mirror (y : Slice n) (a b : Fin 2) : blockPolynomial (mirror n y) a b =
    (-1) ^ (n + a.val + b.val) *
      ((blockPolynomial y a.rev b.rev).map (starRingEnd ℂ)).comp (-X) := by
  have h : Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) a b = (-1) ^ (n + a.val + b.val) *
      ((Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) a.rev b.rev).map (starRingEnd ℂ)).comp (-X) := by
    rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, Polynomial.map_pow, map_X, X_pow_comp, neg_pow (X : ℂ[X]),
        ← mul_assoc, ← pow_add, show n + a.val + a.val + n = 2 * (n + a.val) by omega, pow_mul]
      simp
    · rw [if_neg hab, if_neg fun h => hab (Fin.rev_injective h)]
      simp
  rw [blockPolynomial, Matrix.sub_apply, tail_mirror, h, blockPolynomial, Matrix.sub_apply,
    Polynomial.map_sub, sub_comp, mul_sub]

/-- The determinant of the mirror image. -/
theorem det_blockPolynomial_mirror (y : Slice n) : (blockPolynomial (mirror n y)).det =
    ((blockPolynomial y).det.map (starRingEnd ℂ)).comp (-X) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [blockPolynomial_mirror]
  have h : (-1 : ℂ[X]) ^ n * (-1) ^ n = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨n, rfl⟩
  simp [pow_add, Fin.rev]
  linear_combination (((blockPolynomial y 0 0).map (starRingEnd ℂ)).comp (-X) *
    ((blockPolynomial y 1 1).map (starRingEnd ℂ)).comp (-X) -
    ((blockPolynomial y 0 1).map (starRingEnd ℂ)).comp (-X) *
    ((blockPolynomial y 1 0).map (starRingEnd ℂ)).comp (-X)) * h

/-- The mirror image of a point lies over the mirror image of the configuration. -/
theorem mirror_mem_fibre {μ : Fin (2 * n) → ℂ} {y : Slice n} (hy : y ∈ fibre n μ) :
    mirror n y ∈ fibre n fun k => -conj (μ k) := by
  change _ = _ at hy ⊢
  rw [charpoly_sliceMatrix] at hy ⊢
  rw [det_blockPolynomial_mirror, hy, Polynomial.map_prod, prod_comp]
  have h : ∀ k, ((X - C (μ k - (∑ j, μ j) / (2 * n))).map (starRingEnd ℂ)).comp (-X) =
      -1 * (X - C (-conj (μ k) - (∑ j, -conj (μ j)) / (2 * n))) := fun k => by
    have h2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
    simp [Finset.sum_neg_distrib, map_sum, neg_div, h2]
    ring
  rw [Finset.prod_congr rfl fun k _ => h k, Finset.prod_mul_distrib]
  simp

end FurtherTheory.SymplecticKhovanov
