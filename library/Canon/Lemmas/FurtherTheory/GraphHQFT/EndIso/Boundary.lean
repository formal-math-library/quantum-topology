/-
Surfaces that are ends of coloured G-graphs lie in the boundary.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Forget
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation

/-!
# Ends as parts of the boundary

A surface that is an end of a coloured `G`-graph is smoothly embedded in the boundary, as an
outgoing surface with its orientation and as an incoming one with the opposite orientation.

## Main statements

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.orientation_pos`
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

theorem contMDiff_endIncl (W : HQFT.Cobordism.{0} 2) (o : Bool) :
    ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ (endIncl W o) := by
  cases o
  exacts [W.contMDiff₀, W.contMDiff₁]

theorem endIncl_mem (W : HQFT.Cobordism.{0} 2) (o : Bool) (m) :
    endIncl W o m ∈ (𝓡∂ (2 + 1)).boundary W.W := by
  cases o
  exacts [W.range_union ▸ .inl ⟨m, rfl⟩, W.range_union ▸ .inr ⟨m, rfl⟩]

theorem injective_endIncl (W : HQFT.Cobordism.{0} 2) (o : Bool) :
    Function.Injective (endIncl W o) := by
  cases o
  exacts [W.isClosedEmbedding₀.injective, W.isClosedEmbedding₁.injective]

theorem sign_endIncl (W : HQFT.Cobordism.{0} 2) (o : Bool) (m : (endSurface W o).M) :
    0 < cond o 1 (-1) *
      ((((W.orientation.sign (endIncl W o m) * (endSurface W o).orientation.sign m : ℤˣ) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (endIncl W o) m)) := by
  cases o
  · exact (neg_pos.2 (W.orientation₀ m)).trans_eq (neg_one_mul _).symm
  · exact (W.orientation₁ m).trans_eq (one_mul _).symm

namespace ColouredSurface.EndIso

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

theorem contMDiff : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ r.toFun :=
  (contMDiff_endIncl P.space o).comp r.toDiffeomorph.contMDiff

theorem injective : Function.Injective r.toFun :=
  (injective_endIncl P.space o).comp r.toDiffeomorph.injective

theorem mem_boundary (m : M.M) : r.toFun m ∈ (𝓡∂ (2 + 1)).boundary P.space.W :=
  endIncl_mem P.space o _

theorem orientation_pos (m : M.M) : 0 < cond o 1 (-1) *
    ((((P.space.orientation.sign (r.toFun m) * M.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun m)) := by
  have hi := (contMDiff_endIncl P.space o (r.toDiffeomorph m)).mdifferentiableAt (by simp)
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (endIncl P.space o) (r.toDiffeomorph m)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) r.toDiffeomorph m
  have h : boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun m) =
      D.det * boundaryOrientationDet J :=
    (congrArg boundaryOrientationDet
      (mfderiv_comp m hi (r.toDiffeomorph.mdifferentiable (by simp) m))).trans
      (boundaryOrientationDet_comp_right (fun v =>
        Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hi (endIncl_mem ..) v) D)
  have h₀ := ManifoldOrientation.coe_sign_mul_self
    ((endSurface P.space o).orientation.sign (r.toDiffeomorph m))
  refine lt_of_lt_of_eq (mul_pos (r.isPreserving m) (sign_endIncl P.space o (r.toDiffeomorph m))) ?_
  rw [h]
  change ((_ : ℤˣ) : ℤ) * D.det *
    (_ * (((P.space.orientation.sign (r.toFun m) * _ : ℤˣ) : ℤ) * boundaryOrientationDet J)) = _
  push_cast
  linear_combination (cond o 1 (-1) * (P.space.orientation.sign (r.toFun m) : ℤ) *
    (M.orientation.sign m : ℤ) * D.det * boundaryOrientationDet J) * h₀

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
