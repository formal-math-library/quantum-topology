/-
Isotopic cobordisms between tangles as parts of isotopic link cobordisms.
-/
import Canon.Lemmas.FurtherTheory.CobordismIsotopy
import Canon.Lemmas.FurtherNotions.SurfaceMovie
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Over

/-!
# Isotopic cobordisms between tangles inside link diagrams

An isotopy over one disc is an isotopy of the whole link cobordisms.  So movies that present isotopic
cobordisms between tangles become, placed into any link diagram, movies that present isotopic link
cobordisms.

## Main result

* `FurtherNotions.AreIsotopicOver.areIsotopic`: movies of link cobordisms that are isotopic over one disc.
-/

open BarNatan

namespace FurtherNotions

/-- Movies of two link cobordisms that are isotopic over one disc present isotopic link cobordisms. -/
theorem AreIsotopicOver.areIsotopic {X Y : OrientedTangleDiagram []} {P : Set (Fin X.numCrossings)}
    {Q : Set (Fin Y.numCrossings)} {m m' : TangleMovie X Y} (h : AreIsotopicOver P Q m m') :
    m.AreIsotopic m' := by
  obtain ⟨M, M', D, F₀, F₁, S, S', J, J', rfl, rfl, -, -, hX, hY, hM, hJ, hM', hJ', hS⟩ := h
  exact .mk (represents_iff_isMovieOf.2 ⟨S, FurtherTheory.isotopicB_self S, hM⟩)
    (represents_iff_isMovieOf.2 ⟨S', FurtherTheory.isotopicB_self S', hM'⟩) hS.isotopicB hX hY hJ hJ'

end FurtherNotions
