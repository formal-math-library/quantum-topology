import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The reflection `x ↦ 1 - x` of the real line

The reflection of the line in the point `½` is a smooth embedding of the line into itself, and its
derivative at every point is `v ↦ -v`.
-/

open scoped Manifold ContDiff

namespace LineReflection

/-- The reflection `x ↦ 1 - x` of the line, as a homeomorphism. -/
def homeomorph : ℝ ≃ₜ ℝ where
  toFun x := 1 - x
  invFun x := 1 - x
  left_inv x := sub_sub_cancel 1 x
  right_inv x := sub_sub_cancel 1 x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection `x ↦ 1 - x` is a smooth embedding of the line into itself. -/
theorem isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => 1 - x) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x => ?_,
    homeomorph.isEmbedding⟩
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => 1 - x) :=
    contMDiff_iff_contDiff.2 (contDiff_const.sub contDiff_id)
  have hφ : homeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ hsm.contMDiffOn hsm.contMDiffOn
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
    (.prodUnique ℝ ℝ _) (chartAt ℝ x) homeomorph.toOpenPartialHomeomorph
    (mem_chart_source ℝ x) (by simp) (IsManifold.chart_mem_maximalAtlas x) hφ
  intro y _
  simp [homeomorph, chartAt_self_eq]

/-- The derivative of the reflection `x ↦ 1 - x` at every point is `v ↦ -v`. -/
theorem mfderiv_apply (x v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => 1 - x) x v = -v := by
  rw [mfderiv_eq_fderiv, fderiv_const_sub, fderiv_fun_id]
  rfl

end LineReflection
