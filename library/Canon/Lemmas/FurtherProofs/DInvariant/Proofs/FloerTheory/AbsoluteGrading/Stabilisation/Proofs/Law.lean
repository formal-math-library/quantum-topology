import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Twist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.GapModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Spread
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Step

/-!
# The law of stabilisations

A degree that diffeomorphisms carry, that changes its sign when the two systems are interchanged
and that has the law of two-handles is kept by the stabilisations next to the basepoint.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.sub_eq_of_stabilisation`: the law of
  stabilisations. -/

open Set FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **The law of stabilisations.** -/
theorem sub_eq_of_stabilisation {δ : PointedDegree}
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hdual : ∀ (E : PointedDiagram), E.k = 1 → ∀ x : (Duality.dual E).Generator,
      IsTorsionAt E (Duality.dualGenerator E x) →
        δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x))
    (htwo : HasTwoHandleLaw δ) :
    ∀ (E E' : PointedDiagram) (p : E.Surface)
      (f : OpenPartialHomeomorph E.Surface E'.Surface), E.k = 1 →
      PointedDiagram.IsStabilisationMap E E' p f → f '' range E.w = range E'.w →
      (∃ m, p ∈ connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m)) →
      ∀ (x : E.Generator) (y : E'.Generator),
        (∀ a ∈ SymmetricProductSpace.points x.1, f a ∈ SymmetricProductSpace.points y.1) →
        IsTorsionAt E x → δ E' y = δ E x := by
  intro E E' p f hk hf hw hp x y hxy ht
  have h0 : HasStabilisationGap δ E x 0 :=
    hasStabilisationGap_zero hdiffeo (fun E x => exists_hasStabilisationGap (x := x) hdiffeo)
      (fun E x g g' hk h h' => h.unique hk h')
      (fun E x g hk ht h => h.dual hdual hk ht)
      (fun E {c} hc hx m x y => torsion_and_gap_of_dual_step hdiffeo htwo
        (fun E x => exists_hasStabilisationGap (x := x) hdiffeo) isHandleTriple_twist
        (fun D C hC => exists_handleTwist C hC) E hc hx m x y) E x hk ht
  linarith [h0 E' p f hf hw hp y hxy]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
