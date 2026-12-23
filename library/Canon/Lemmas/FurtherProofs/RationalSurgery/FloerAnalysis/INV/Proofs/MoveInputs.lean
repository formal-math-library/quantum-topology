/-
Invariance under all moves from isotopies and handleslides.
-/
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.FromHandleslide

/-!
# The moves from isotopies and handleslides

Handleslides give stabilisations, and changes of complex structure give diffeomorphisms, so
isotopy and handleslide invariance of the hat complex give invariance under every move.

## Main results

* `FloerAnalysis.INV.moveInputs_of_isotopy_of_handleslide`: all the moves keep the hat complex.
-/

open scoped Manifold ContDiff TensorProduct DirectSum
open HeegaardFloer

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open _root_.FloerAnalysis _root_.FloerAnalysis.INV

/-- Invariance of the hat complex under isotopies and under handleslides gives it under every
move. -/
theorem moveInputs_of_isotopy_of_handleslide
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i)) → D.IsAdmissible →
      D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hslide : Stab.HasHandleslideInvariance) : BP.MoveInputs where
  isotopy D D' z z' hz hD hD' h := hiso D D' z z' hz hD hD' h
  handleslide D D' z z' hz hD hD' h := hslide D D' z z' hz hD hD' h
  stabilisation D D' z z' hz hD h :=
    (Stab.stabilisation_invariance_of_handleslide hslide D D' z z' hz hD h).2
  diffeomorphism D D' e z he hD hz A A' :=
    areEquivalentForGenericPaths_of_offCurves D D' e he hD A A' z hz
  nonempty_data := Diag.nonempty_analyticData
  meet _ A _ _ h₁ h₂ := exists_and A.toNearlySymmetricData h₁ h₂

end FurtherProofs.RationalSurgery.FloerAnalysis.INV
