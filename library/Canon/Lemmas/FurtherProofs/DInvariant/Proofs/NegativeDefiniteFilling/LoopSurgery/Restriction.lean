import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Basic

/-!
# The boundary through a surgery on a loop

An exchange of a loop for a sphere is a diffeomorphism near the boundary.  So it carries boundary
pieces to boundary pieces, and when it intertwines two almost complex structures at the boundary
points, a positive normal of the complex tangencies of one is one of the other: the two structures
restrict to the same class.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.isBoundaryPiece`: boundary
  pieces.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.restrictsTo`: restrictions.
  -/

open Set Function Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oX' : Manifold.Orientation (𝓡∂ 4) X'}
  {T : LoopModel → X} {F : BeltModel → X'} {h : X → X'} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {j : Y → X}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- At a boundary piece an exchange is a local diffeomorphism. -/
theorem IsLoopExchange.isLocalDiffeomorphAt_piece (e : IsLoopExchange oX oX' T F h)
    (hj : IsBoundaryPiece j) (y : Y) : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h (j y) :=
  e.isLocalDiffeomorphAt _ (e.loopTube.notMem_core_of_boundary (hj.2.2.2 y))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of a boundary piece moved by an exchange. -/
theorem IsLoopExchange.mfderiv_comp_piece (e : IsLoopExchange oX oX' T F h)
    (hj : IsBoundaryPiece j) (y : Y) (v : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) (𝓡∂ 4) (h ∘ j) y v =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) h (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) := by
  rw [mfderiv_comp y ((e.isLocalDiffeomorphAt_piece hj y).mdifferentiableAt (by simp))
    (hj.1.mdifferentiableAt (by simp))]
  rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- An exchange carries boundary pieces to boundary pieces. -/
theorem IsLoopExchange.isBoundaryPiece [CompactSpace X] [T2Space X']
    (e : IsLoopExchange oX oX' T F h) (hj : IsBoundaryPiece j) : IsBoundaryPiece (h ∘ j) := by
  have hy : ∀ y, j y ∉ loopCore T := fun y => e.loopTube.notMem_core_of_boundary (hj.2.2.2 y)
  have hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (h ∘ j) := fun y =>
    (e.isLocalDiffeomorphAt_piece hj y).contMDiffAt.comp y (hj.1 y)
  have := hj.2.1.compactSpace
  refine ⟨hs, hs.continuous.isClosedEmbedding fun y y' hyy =>
    hj.2.1.injective (e.injOn (hy y) (hy y') hyy), fun y => ?_, fun y => ?_⟩
  · rw [show ⇑(mfderiv (𝓡 3) (𝓡∂ 4) (h ∘ j) y) = mfderiv (𝓡∂ 4) (𝓡∂ 4) h (j y) ∘
      mfderiv (𝓡 3) (𝓡∂ 4) j y from funext (e.mfderiv_comp_piece hj y)]
    exact ((e.isLocalDiffeomorphAt_piece hj y).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp (hj.2.2.1 y)
  · rw [← e.image_boundary]
    exact mem_image_of_mem h (hj.2.2.2 y)

/-- An exchange which intertwines two structures at the boundary points carries positive normals
of the one to positive normals of the other. -/
theorem IsLoopExchange.isPositiveNormal (e : IsLoopExchange oX oX' T F h) (hj : IsBoundaryPiece j)
    {o : Manifold.Orientation (𝓡 3) Y}
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {J' : ∀ x : X', TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ x ∈ (𝓡∂ 4).boundary X, ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) h x (J x v) =
      J' (h x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v))
    {v : ∀ y : Y, TangentSpace (𝓡 3) y} (hv : IsPositiveNormal o j J v) :
    IsPositiveNormal o (h ∘ j) J' v := fun y => by
  have hinj := ((e.isLocalDiffeomorphAt_piece hj y).mfderivToContinuousLinearEquiv
    (by simp)).injective
  obtain ⟨htr, hpos⟩ := hv y
  simp only [e.mfderiv_comp_piece hj, comp_apply]
  refine ⟨fun w hw => htr w (hinj ?_), fun b hb0 hb => hpos b hb0 (hinj ?_)⟩
  · exact (hJ _ (hj.2.2.2 y) _).trans hw
  · exact (hJ _ (hj.2.2.2 y) _).trans hb

/-- **Restrictions survive a surgery on a loop**: if an exchange intertwines `S` and `S'` at the
boundary points, the class of a positive normal of `S` is the restriction of `S'`. -/
theorem IsLoopExchange.restrictsTo [CompactSpace X] [T2Space X']
    (e : IsLoopExchange oX oX' T F h) (hj : IsBoundaryPiece j) {o : Manifold.Orientation (𝓡 3) Y}
    {S : AlmostComplexPair oX} {S' : AlmostComplexPair oX'}
    (hJ : ∀ x ∈ (𝓡∂ 4).boundary X, ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) h x (S.J x v) =
      S'.J (h x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v))
    {v : ∀ y : Y, TangentSpace (𝓡 3) y}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hn : IsPositiveNormal o j S.J v) :
    RestrictsTo o (h ∘ j) S'.spinC (Manifold.VectorFieldClass.mk v hv) :=
  ⟨e.isBoundaryPiece hj, S', rfl, v, hv, e.isPositiveNormal hj hJ hn, rfl⟩

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
