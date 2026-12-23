/-
Unit-framed boundary links: the form of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.BoundaryLink.Filtration
import Canon.Published2.IntegralHomologySphere.UnitFramedBoundaryLink

/-!
# Unit-framed boundary links in the two forms

The boundary link filtration is spanned by the alternating sums of surgeries on boundary links whose
framings are `1` and `-1`.  In the proofs, `Canon.IsUnitFramedBoundaryLink`, such a link is a family
of solid tori.  In the official form it is a link with a tube around it.

## Main results

* `Published2.Links.HomologySphere.isUnitFramedBoundaryLink_circleTube_iff`: for a given tube.
* `Published2.Links.HomologySphere.isUnitFramedBoundaryLink_iff_exists`: for a family of solid tori.
-/

open scoped Manifold ContDiff

namespace Published2.Links.HomologySphere

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ}

/-- **Unit-framed boundary links agree**, for a link in an oriented Hausdorff 3-manifold with an
orientation preserving tube `T` around it: the solid tori of `T` are a unit-framed boundary link in
the sense of the proofs exactly when `T` frames the link as an official one. -/
theorem isUnitFramedBoundaryLink_circleTube_iff {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) :
    Canon.IsUnitFramedBoundaryLink o.toOther T.circleTube ↔
      IntegralHomologySphere.IsUnitFramedBoundaryLink T :=
  BoundaryLink.isUnitFramedBoundaryLink_circleTube_iff T hT

/-- A family of solid tori in an oriented Hausdorff 3-manifold is a unit-framed boundary link in the
sense of the proofs exactly when it is the family of solid tori of an orientation preserving tube
around a link, and this tube frames the link as an official unit-framed boundary link. -/
theorem isUnitFramedBoundaryLink_iff_exists (o : Manifold.Orientation (𝓡 3) M)
    (τ : Fin n → Circle × ℂ → M) :
    Canon.IsUnitFramedBoundaryLink o.toOther τ ↔
      ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L), T.PreservesOrientation o ∧
        T.circleTube = τ ∧ IntegralHomologySphere.IsUnitFramedBoundaryLink T := by
  constructor
  · intro h
    obtain ⟨L, T, hT, -, rfl⟩ := Canon.IsFramedLinkTubes.exists_tube (o := o) h.1
    exact ⟨L, T, hT, rfl, (isUnitFramedBoundaryLink_circleTube_iff T hT).1 h⟩
  · rintro ⟨L, T, hT, rfl, h⟩
    exact (isUnitFramedBoundaryLink_circleTube_iff T hT).2 h

end Published2.Links.HomologySphere
