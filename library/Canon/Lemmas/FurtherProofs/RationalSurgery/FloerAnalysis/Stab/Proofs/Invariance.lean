/-
Invariance under stabilisation from the theorems on one diagram and on handleslides.
-/
import Canon.Lemmas.FloerAnalysis.Stab.MovePoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.ModelInvariance

/-!
# Invariance under stabilisation

With the model in the regions of the basepoints and the moving of the point of the connected sum
across an upper circle, invariance under stabilisation needs only invariance under
diffeomorphisms and handleslides and the equivalence of two regular paths of one diagram
(Ozsváth and Szabó, Theorem 10.1).

## Main results

* `FloerAnalysis.Stab.hasMovingPoint`: the point moves across upper circles.
* `FloerAnalysis.Stab.stabilisation_invariance_of_hatRegular`: the theorem from these.
-/

open Set SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab

/-- The point of the connected sum moves across upper circles by two handleslides. -/
theorem hasMovingPoint : HasMovingPoint := fun D z hz hD q hq hql => by
  obtain ⟨a, a', D₀, D₁, D₂, z₀, z₁, z₂, h₀, h₂, hD₁, -, hz₁, h₀₁, h₁₂, hnear⟩ :=
    exists_movePoint D z hz hD hq hql
  exact ⟨a, a', D₀, D₁, D₂, z₀, z₁, z₂, h₀, h₂, hD₁, hz₁, h₀₁, h₁₂, hnear⟩

/-- **Invariance under stabilisation** from invariance under diffeomorphisms and handleslides and
the equivalence of the hat complexes of two regular paths of one diagram. -/
theorem stabilisation_invariance_of_hatRegular {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hdiffeo : HasDiffeomorphismInvariance) (hslide : HasHandleslideInvariance)
    (hfix : ∀ E : PointedDiagram, E.IsAdmissible → ∀ (B : AnalyticData E) (w : Finset E.Surface)
      (J J' : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)),
      B.IsPath J → B.IsPath J' → E.IsHatRegular p J → E.IsHatRegular p J' →
        AreHatEquivalent E J w E J' w)
    (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    (hStab : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    D'.IsAdmissible ∧
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z' :=
  stabilisation_invariance_of_pieces hdiffeo hslide (hasModelInvariance_of_hatRegular hp hp' hfix)
    hasMovingPoint D D' z z' hz hD hStab

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
