/-
Marked surfaces whose marked points cut out a punctured bordered surface, and the official
punctured surfaces.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Manifold.PuncturedSurface
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# Punctured bordered surfaces

The proofs speak of a marked surface that is punctured bordered
(`Canon.MarkedSurface.IsPuncturedBordered`): it has a marked point and every component of its
boundary contains one.  The official notion is the structure `Manifold.PuncturedSurface`, in which
the set of punctures of a closed surface may be empty.  The two agree as soon as there is a marked
point: the marked surfaces that are punctured bordered are the official punctured surfaces with at
least one puncture, with the same orientation and the same marked points.

## Main results

* `Published2.Links.MarkedSurface.isPuncturedBordered_iff`: a marked surface is punctured bordered
  exactly when it has a marked point and is an official punctured surface.
* `Published2.Links.MarkedSurface.puncturedSurfaceEquiv`: on a compact smooth surface the official
  punctured surfaces with a puncture correspond to the punctured bordered marked surfaces.
-/

open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

/-- A marked surface is punctured bordered in the sense of the proofs exactly when it has a marked
point and its orientation and its marked points are those of an official punctured surface, which
is then unique. -/
theorem isPuncturedBordered_iff (S : Canon.MarkedSurface) :
    S.IsPuncturedBordered ↔ S.marked.Nonempty ∧
      ∃! P : Manifold.PuncturedSurface (𝓡∂ 2) S.carrier,
        Manifold.Orientation.otherEquiv P.orientation = S.orientation ∧ P.punctures = S.marked := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ⟨finrank_euclideanSpace_fin, Manifold.Orientation.otherEquiv.symm S.orientation,
      S.marked, h⟩, ⟨Equiv.apply_symm_apply _ _, rfl⟩, ?_⟩
    rintro ⟨_, o, P, _⟩ ⟨ho, hP⟩
    obtain rfl : P = S.marked := hP
    obtain rfl : o = Manifold.Orientation.otherEquiv.symm S.orientation :=
      (Equiv.eq_symm_apply _).2 ho
    rfl
  · rintro ⟨hne, ⟨_, _, P, h⟩, ⟨-, rfl⟩, -⟩
    exact ⟨hne, h⟩

/-- On a compact smooth surface `F` the official punctured surfaces with at least one puncture
correspond one to one to the orientations and finite sets of marked points of `F` for which the
marked surface of the proofs is punctured bordered; the orientation and the marked points are
kept. -/
noncomputable def puncturedSurfaceEquiv (F : Type) [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] :
    {P : Manifold.PuncturedSurface (𝓡∂ 2) F // P.punctures.Nonempty} ≃
      {p : Canon.ManifoldOrientation (𝓡∂ 2) F × Finset F //
        (Canon.MarkedSurface.mk F p.1 p.2).IsPuncturedBordered} where
  toFun P := ⟨(Manifold.Orientation.otherEquiv P.1.orientation, P.1.punctures), P.2,
    P.1.exists_mem_connectedComponentIn⟩
  invFun p := ⟨⟨finrank_euclideanSpace_fin, Manifold.Orientation.otherEquiv.symm p.1.1, p.1.2,
    p.2.2⟩, p.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.MarkedSurface
