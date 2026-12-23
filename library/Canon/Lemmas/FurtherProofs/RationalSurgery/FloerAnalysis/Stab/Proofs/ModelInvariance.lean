/-
The invariance for models that the assembly uses, from the facts on one diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.Assembly

/-!
# The model hypothesis of the assembly

Invariance for models with the point of the connected sum in the region of a basepoint follows
from the equivalence of the hat complexes of two regular paths of one diagram, as regular paths
are generic and their counts are finite.

## Main results

* `FloerAnalysis.Stab.hasModelInvariance_of_hatRegular`: invariance for models.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis

/-- **Invariance for models**, from the equivalence of the hat complexes of two regular paths of
one diagram. -/
theorem hasModelInvariance_of_hatRegular {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfix : ∀ E : PointedDiagram, E.IsAdmissible → ∀ (B : AnalyticData E) (w : Finset E.Surface)
      (J J' : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)),
      B.IsPath J → B.IsPath J' → E.IsHatRegular p J → E.IsHatRegular p J' →
        AreHatEquivalent E J w E J' w) :
    HasModelInvariance :=
  fun _ _ hz hD _ _ _ hzc hreg _ hz₁ data data₁ =>
    areEquivalentForGenericPaths_modelDiagram hp hp' hD hreg hzc hz₁ hz
      (fun _ _ B => B.holdsForGenericPath_isHatRegular hp hp') hfix
      (fun B _ hJ hJr => ⟨fun x y => B.finite_classes_of_isPath hJ hD x y 1,
        fun _ _ _ hfree hμ => B.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hJr hfree hμ⟩)
      data data₁

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
