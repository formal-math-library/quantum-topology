/-
Connections on the half-space with smooth coefficients.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Gauge.VectorSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Connections on the half-space

* `FurtherTheory.BoundaryValues.halfSpaceConnection Λ`: the connection `∑ Λᵢ(x) dxᵢ` on the
  half-space.
* `FurtherTheory.BoundaryValues.mem_boundary_halfSpace_iff`: the boundary of the half-space.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.BoundaryValues

variable {m : ℕ} [NeZero m] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The connection on the half-space whose value at `x` on the vector `v` is `Λ x v`, for the group
of all elements of the algebra. -/
def halfSpaceConnection (Λ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] 𝔸)
    (hΛ : ContDiff ℝ ∞ Λ) :
    Gauge.Connection (𝓡∂ m) (EuclideanHalfSpace m) (⊤ : Submonoid 𝔸) where
  toFun x := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin m)) _ (0 : Fin 1)
    (Λ x.1)
  smooth' := (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ m) _).2 <|
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := 𝔸) (0 : Fin 1)).contDiff.comp hΛ).contDiffOn).congr fun _ hz =>
        congrArg (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ
          (EuclideanSpace ℝ (Fin m)) 𝔸 (0 : Fin 1) (Λ y)) ((𝓡∂ m).right_inv hz)
  mem_lieAlgebra' _ _ := Gauge.mem_lieAlgebra_top _

/-- The boundary of the half-space is the hyperplane where the coordinate `0` vanishes. -/
theorem mem_boundary_halfSpace_iff (x : EuclideanHalfSpace m) :
    x ∈ (𝓡∂ m).boundary (EuclideanHalfSpace m) ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

end FurtherTheory.BoundaryValues
