import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedBalance

/-!
# The weighted complex of the capping of a balanced diagram

Let the sign of each counted disc of a balanced diagram be a weight of the class of its image on
the capped diagram times the sign of the image.  The orbits of counted discs correspond to the
orbits of index one that avoid the basepoint, so the homology over the integers of the balanced
diagram is that of the weighted signed complex of the capped one.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.finite_hatOrbit`: finitely many orbits at a regular
  path.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Metric HeegaardFloer FloerAnalysis SymmetricProductSpace

open FarFloer.Based

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer _root_.FarFloer.Signs

open FurtherProofs.DInvariant

/-- Finitely many orbits of index one avoid the basepoints at a regular path of an admissible
diagram. -/
theorem finite_hatOrbit {B : BasedDiagram} (A : Based.AnalyticData B) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hB : B.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hJ : A.IsPath J) (hr : B.IsHatRegular p J) (x y : B.Generator) : Finite (HatOrbit J x y) :=
  finite_sigma_of_classes ((A.finite_classes_of_isPath hJ hB x y 1).subset
      fun _ hφ => ⟨hφ.1.1, hφ.1.2, hφ.2⟩)
    fun _ hφ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hr hφ.1 hφ.2

end FurtherProofs.DInvariant.FarFloer.Signs
