/-
The isometry which carries one unit vector to another.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The isometry which carries one unit vector to another

Let `a` and `b` be unit vectors of a real or complex space whose inner product is real.  The product
of the reflections in the lines through `a` and through `a + b` carries `a` to `b`, and it depends
smoothly on `b` as long as `b` is not `-a`.

## Main definition

* `FurtherProofs.InstantonKnot.turnTo 𝕜 a b`: the isometry.

## Main results

* `FurtherProofs.InstantonKnot.turnTo_apply_self`: it carries `a` to `b`.
* `FurtherProofs.InstantonKnot.contMDiffAt_turnTo`: it is smooth in `b`.
-/

open scoped InnerProductSpace Manifold ContDiff
open RCLike

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

variable (𝕜) in
/-- The product of the reflections in the lines through `a` and through `a + b`. -/
def turnTo (a b : W) : W ≃ₗᵢ[𝕜] W := (𝕜 ∙ a).reflection.trans (𝕜 ∙ (a + b)).reflection

theorem turnTo_apply (a b w : W) : turnTo 𝕜 a b w =
    (2 : 𝕜) • (⟪a + b, (𝕜 ∙ a).reflection w⟫_𝕜 / ((‖a + b‖ ^ 2 : ℝ) : 𝕜)) • (a + b) -
      (𝕜 ∙ a).reflection w := by
  rw [turnTo, LinearIsometryEquiv.trans_apply, Submodule.reflection_singleton_apply, ofReal_pow,
    ← Nat.cast_smul_eq_nsmul 𝕜]
  norm_num

/-- **The isometry carries `a` to `b`.** -/
theorem turnTo_apply_self {a b : W} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : im ⟪a, b⟫_𝕜 = 0)
    (h0 : a + b ≠ 0) : turnTo 𝕜 a b a = b := by
  have h1 : (𝕜 ∙ a).reflection a = a :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a)
  have h2 : ⟪b, a⟫_𝕜 = (re ⟪a, b⟫_𝕜 : 𝕜) := by
    rw [← inner_conj_symm, ← re_add_im ⟪a, b⟫_𝕜, h]
    simp
  have h3 : ⟪a + b, a⟫_𝕜 = ((1 + re ⟪a, b⟫_𝕜 : ℝ) : 𝕜) := by
    rw [inner_add_left, inner_self_eq_norm_sq_to_K, ha, h2]
    simp
  have h4 : ‖a + b‖ ^ 2 = 2 * (1 + re ⟪a, b⟫_𝕜) := by
    rw [norm_add_sq (𝕜 := 𝕜), ha, hb]
    ring
  have h5 : 1 + re ⟪a, b⟫_𝕜 ≠ 0 := fun h5 => h0 (norm_eq_zero.1 (by
    rw [h5, mul_zero] at h4
    exact pow_eq_zero_iff two_ne_zero |>.1 h4))
  have h6 : (2 : 𝕜) * (((1 + re ⟪a, b⟫_𝕜 : ℝ) : 𝕜) / ((2 * (1 + re ⟪a, b⟫_𝕜) : ℝ) : 𝕜)) = 1 := by
    have h7 : ((1 + re ⟪a, b⟫_𝕜 : ℝ) : 𝕜) ≠ 0 := ofReal_ne_zero.2 h5
    rw [ofReal_mul, ofReal_ofNat]
    field_simp
  rw [turnTo_apply, h1, h3, h4, smul_smul, h6, one_smul, add_sub_cancel_left]

variable [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {f : M → W} {x : M} {a : W}

/-- **The isometry depends smoothly on `b`.** -/
theorem contMDiffAt_turnTo (hf : ContMDiffAt I 𝓘(ℝ, W) ∞ f x) (h0 : a + f x ≠ 0) (w : W) :
    ContMDiffAt I 𝓘(ℝ, W) ∞ (fun y => turnTo 𝕜 a (f y) w) x := by
  have h1 : ContDiffAt ℝ ∞ (fun b : W => turnTo 𝕜 a b w) (f x) := by
    have h2 (b : W) : turnTo 𝕜 a b w = (2 / ‖a + b‖ ^ 2) •
        ⟪a + b, (𝕜 ∙ a).reflection w⟫_𝕜 • (a + b) - (𝕜 ∙ a).reflection w := by
      rw [turnTo_apply, real_smul_eq_coe_smul (K := 𝕜), smul_smul, smul_smul, ofReal_div,
        ofReal_ofNat]
      congr 2
      ring
    simp only [h2]
    have h3 : ContDiffAt ℝ ∞ (fun b : W => a + b) (f x) := contDiffAt_const.add contDiffAt_id
    refine ((contDiffAt_const.div (h3.norm_sq 𝕜) ?_).smul
      ((h3.inner 𝕜 contDiffAt_const).smul h3)).sub contDiffAt_const
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  exact h1.comp_contMDiffAt hf

end FurtherProofs.InstantonKnot
