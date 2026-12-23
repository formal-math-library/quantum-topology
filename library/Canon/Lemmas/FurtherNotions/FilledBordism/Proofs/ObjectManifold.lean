/-
The manifold of an object of the category of filled cobordisms.
-/
import Canon.Lemmas.FurtherNotions.FilledBordism.Witnesses.EveryObject

/-!
# The manifold of an object is a compact oriented 3-manifold

An object of the category of filled cobordisms is a bordism with coloured boundary in one interval.
Its slice in the middle of the interval is a compact oriented 3-manifold, and the positive frames of
the object are those of this manifold.

## Main results

* `FurtherNotions.exists_isFace_positiveFrames`: the manifold of an object.
-/

open Bundle BordismB Set

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)

/-- **The manifold of an object.**  The points of the slice of an object in the middle of its
interval, with their positive frames, are those of a compact oriented 3-manifold, which fills its
boundary. -/
theorem exists_isFace_positiveFrames (C : ((filledBord E).obj (1 : ℕ)).Obj) :
    ∃ (S : ClosedOrientedManifold 2) (H : BordismB (ClosedOrientedManifold.empty 2) S) (r : ℕ)
      (j : H.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)),
      IsFace (positiveFrames hφ C (1 / 2) (1 / 2)) univ (fun v => v.2 3) H.orientation j := by
  obtain ⟨N, rfl⟩ := exists_filledSurface_cell_eq hφ C
  exact ⟨N.surface, N.filling, N.dim, N.embedding, N.isFace⟩

end FurtherNotions
