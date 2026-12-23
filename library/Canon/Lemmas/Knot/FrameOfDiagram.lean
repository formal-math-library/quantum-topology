/-
The links that the frames of a movie show.
-/
import Canon.Knot.Movie

/-!
# Frames and link diagrams

A frame of a movie that shows an oriented code is a link above its plane diagram.  The links with
such a frame are, up to isotopy, the links of which the code is a diagram.

## Main results

* `Knot.isDiagramOf_iff_exists_frame`: a code is a diagram of a link exactly when some frame shows
  the code and a link isotopic to it.
-/

open scoped Manifold

namespace Knot

/-- The oriented code `(P, o)` is a diagram of the link `L` exactly when it is shown by a frame of
a link that is isotopic to `L`, with the same numbering of the components. -/
theorem isDiagramOf_iff_exists_frame {P : Diagram.PD} {o : P.Orientation} {k : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} :
    P.IsDiagramOf o L ↔ ∃ (F : Frame ⟨P, o⟩) (h : F.n = k), L.IsotopicB (h ▸ F.link) := by
  constructor
  · rintro ⟨D, ⟨comp, par, hm⟩, L', hL, hD⟩
    exact ⟨⟨k, L', D, hD, comp, par, hm, (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩, rfl,
      hL⟩
  · rintro ⟨F, rfl, hL⟩
    exact ⟨F.diagram, ⟨F.comp, F.par, F.isMarking⟩, F.link, hL, F.isProjectionOf⟩

end Knot
