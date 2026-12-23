/-
Invariance under stabilisation from invariance under handleslides.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.Invariance

/-!
# Invariance under stabilisation from invariance under handleslides

The independence of the complex structure and of the generic path gives both the invariance under
diffeomorphisms and the equivalence of two regular paths of one diagram, so invariance under
stabilisation rests on invariance under handleslides alone.

## Main results

* `FloerAnalysis.Stab.stabilisation_invariance_of_handleslide`: the theorem from handleslides.
-/

open scoped Manifold ENNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis

/-- Diffeomorphic admissible pointed diagrams have equivalent hat complexes. -/
theorem hasDiffeomorphismInvariance : HasDiffeomorphismInvariance :=
  areEquivalentForGenericPaths_of_offCurves

/-- **Invariance under stabilisation** from invariance under handleslides. -/
theorem stabilisation_invariance_of_handleslide (hslide : HasHandleslideInvariance)
    (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i))
    (hD : D.IsAdmissible)
    (hStab : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    D'.IsAdmissible ∧
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z' :=
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  stabilisation_invariance_of_hatRegular (p := 3) (by norm_num) (by norm_num)
    hasDiffeomorphismInvariance hslide
    (fun _ hE B w _ _ hJ hJ' hr hr' =>
      B.areEquivalent_of_two_isHatRegular (by norm_num) (by norm_num) hE hJ hJ' hr hr' w)
    D D' z z' hz hD hStab

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
