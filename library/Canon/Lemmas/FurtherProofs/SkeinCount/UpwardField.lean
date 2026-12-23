/-
The vertical vector field on open subsets of space, with two sheets over them, as brane data.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.FurtherProofs.SkeinCount.ImmersedThreefold
import Canon.Lemmas.FurtherProofs.SkeinCount.Wall

/-!
# The vertical vector field

## Main definitions and results

* `SkeinCount.exists_spinStructure_thickening`: connected thickened surfaces are spin.
* `SkeinCount.upward U`: the field `∂/∂x₃` on the open subset `U` of `ℝ³`.
* `SkeinCount.FourChain.ofSheets`, `SkeinCount.Brane.ofChain`: brane data with this field.
-/

open Manifold Module Set SkeinsOnBranes.Flat TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- A connected thickened surface is spin. -/
theorem exists_spinStructure_thickening (F : Set ℂ) [ConnectedSpace (thickening F)] :
    ∃ p₀ : OrientedFrameBundle (thickeningOrientation F), Nonempty (SpinStructureB _ p₀) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (thickening F))
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  exact ⟨⟨(x, fun k => ⟨x, b k⟩), ⟨b, orientation_basisFun_reindex 3 x.1, fun _ => rfl⟩⟩,
    nonempty_spinStructure_restrictOpens _ _⟩

/-- The vector field `∂/∂x₃` on the open subset `U` of `ℝ³`. -/
def upward (U : Opens (EuclideanSpace ℝ (Fin 3))) (m : U) : TangentSpace (𝓡 3) m :=
  field

/-- The field `∂/∂x₃` is smooth. -/
theorem contMDiff_upward (U : Opens (EuclideanSpace ℝ (Fin 3))) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m => (⟨m, upward U m⟩ : TangentBundle (𝓡 3) U) :=
  Manifold.contMDiff_opens_vectorField (S := U)
    (Manifold.contMDiff_modelSpace_constField (𝓡 3) field)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {U : Opens (EuclideanSpace ℝ (Fin 3))} {i : U → X} {f g : wall U → X}

/-- The four-chain of two sheets that leave the threefold along `J ∂/∂x₃` and `-J ∂/∂x₃`. -/
def FourChain.ofSheets
    (h : IsFourChain J i ((Manifold.Orientation.euclidean 3).restrictOpens U) (upward U)
      ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U)))
      (Sum.elim f g) (Sum.map (wallEdge U) (wallEdge U))) :
    FourChain J i ((Manifold.Orientation.euclidean 3).restrictOpens U) (upward U) where
  __ := h
  carrier := wall U ⊕ wall U
  orientation :=
    (halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U))
  toFun := Sum.elim f g
  edge := Sum.map (wallEdge U) (wallEdge U)

/-- Brane data with the field `∂/∂x₃`. -/
def Brane.ofChain [ConnectedSpace U]
    {p₀ : Manifold.OrientedFrameBundle ((Manifold.Orientation.euclidean 3).restrictOpens U)}
    (𝔰 : Manifold.SpinStructureB _ p₀)
    (C : FourChain J i ((Manifold.Orientation.euclidean 3).restrictOpens U) (upward U)) :
    Brane J i 𝔰 where
  field := upward U
  chain := C

end SkeinCount
