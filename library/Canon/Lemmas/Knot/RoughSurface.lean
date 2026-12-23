/-
A surface in space of class `C¹` that no smooth chart flattens.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Knot.FiniteClass

/-!
# The graph of `x |x|` as a surface in space

The surface `y₀ = y₁ |y₁|` of `ℝ³` is laid flat by the shear `y ↦ (y₀ - y₁ |y₁|, y₁, y₂)`, which
is once continuously differentiable with an inverse of the same class.  No smooth chart at the
origin lays it flat.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

namespace RoughSurface

/-- The surface `y₀ = y₁ |y₁|` of `ℝ³`. -/
def roughGraph : Set (EuclideanSpace ℝ (Fin 3)) := {y | y 0 = y 1 * |y 1|}

/-- The shear `y ↦ (y₀ - y₁ |y₁|, y₁, y₂)` of space. -/
def shear : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun y := !₂[y 0 - y 1 * |y 1|, y 1, y 2]
  invFun y := !₂[y 0 + y 1 * |y 1|, y 1, y 2]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear lays the rough graph flat in the plane `y₀ = 0`. -/
theorem shear_image_roughGraph :
    shear '' roughGraph = {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x 0 - x 1 * |x 1| = 0
    exact sub_eq_zero.2 hx
  · intro hy
    refine ⟨shear.symm y, ?_, shear.apply_symm_apply y⟩
    change y 0 + y 1 * |y 1| = y 1 * |y 1|
    rw [show y 0 = 0 from hy, zero_add]

/-- The shear is a chart of class `C¹` of space. -/
theorem shear_mem_maximalAtlas :
    shear.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 3) 1 (EuclideanSpace ℝ (Fin 3)) := by
  have hm : ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin 3) => y 1 * |y 1| :=
    Real.contDiff_one_mul_abs.comp (EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hc : ∀ i, ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 1 shear := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (hc 0).sub hm
    · exact hc 1
    · exact hc 2
  have h2 : ContDiff ℝ 1 shear.symm := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (hc 0).add hm
    · exact hc 1
    · exact hc 2
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨h1.contMDiff.contMDiffOn, h2.contMDiff.contMDiffOn⟩

/-- No smooth chart at the origin lays the rough graph flat. -/
theorem not_exists_flattening :
    ¬ ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)),
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∧
      φ '' (φ.source ∩ roughGraph) =
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  rintro ⟨φ, hφ, h0, hF⟩
  exact FiniteClass.not_flattens_abs 0 hφ h0 fun y hy hy0 =>
    (hF.subset (Set.mem_image_of_mem φ ⟨hy, by simpa [roughGraph] using hy0⟩)).2

end RoughSurface

end Knot
