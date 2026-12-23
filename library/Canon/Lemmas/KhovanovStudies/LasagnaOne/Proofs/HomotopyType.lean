/-
The homotopy type of the foam complex depends only on the link.
-/
import Canon.Lemmas.FoamCategories.Lasagna.RozanskyComparison
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.HomotopyOne

/-!
# The homotopy type of the foam complex

The complex of an uncoloured diagram is, up to homotopy equivalences that keep the degrees, an
invariant of the link: by the Reidemeister moves for two and more pigments, and for one pigment
because the complex is the same for all links.

* `GlFoam.gradedHomotopyEquivalent_of_one_le`: the invariance.
-/

open scoped Manifold ContDiff

namespace GlFoam

-- With these imports `EuclideanSpace` would otherwise find another chart than the links do.
attribute [local instance 2000] chartedSpaceSelf

/-- **The homotopy type of the complex of an uncoloured diagram depends only on the link.** -/
theorem gradedHomotopyEquivalent_of_one_le {N n : ℕ} (hN : 1 ≤ N)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation)
    (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o)
    (hP' : D'.IsCodedBy P' o') (hL : P.IsDiagramOf o L) (hL' : P'.IsDiagramOf o' L) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  obtain rfl | hN := hN.eq_or_lt
  · exact gradedHomotopyEquivalent_one hD hD'
  · exact Supplements.gradedHomotopyEquivalent_of_isDiagramOf hN L D D' P P' o o' hD hD' hP hP'
      hL hL'

end GlFoam
