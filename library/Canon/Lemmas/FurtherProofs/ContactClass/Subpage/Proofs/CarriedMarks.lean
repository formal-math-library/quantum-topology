/-
Moves carry the classes on the generators through marked points.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.MarkedRelation
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.MovedPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.OneSurface

/-!
# Classes on the generators through marked points

Carrying the classes on the generators through marked points of the manifold follows the marks.

## Main results

* `FurtherProofs.ContactClass.followsMarks_carriesClasses`
-/

open FloerAnalysis HeegaardFloer StatementNotions

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*} [Nonempty κ]

/-- **Carrying the classes on the generators through marked points follows the marks.** -/
theorem followsMarks_carriesClasses :
    FollowsMarks fun (n : FloerVertex X Flavour.hat s) (p : κ → X.carrier) n' p' =>
      CarriesClasses n (middles n.diagram fun k _ => p k) n' (middles n'.diagram fun k _ => p' k) ∧
        CarriesClasses n' (middles n'.diagram fun k _ => p' k) n
          (middles n.diagram fun k _ => p k) where
  symm := And.symm
  trans h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  followsPage := followsPage
  push n p d hs hd := by
    have h₁ : IsStepMap n (n.push d hs) (n.pushEquiv hs).toLinearMap :=
      .diffeomorphism d hd _ (n.isTautologicalMap_pushEquiv hs)
    have h₂ (x : n.floerGroup) : IsVertexClassOn n (middles n.diagram fun k _ => p k) x ↔
        IsVertexClassOn (n.push d hs)
          (middles (n.push d hs).diagram fun k _ => d.toDiffeomorph (p k)) (n.pushEquiv hs x) :=
      (isVertexClassOn_pushEquiv_iff hs _ x).symm.trans <| by
        rw [← middles_carried (d := d) n.diagram]
        rfl
    exact ⟨.of_isStepMap h₁ fun x => (h₂ x).1, .of_isStepMap (.symm _ h₁) fun x hx =>
      (h₂ _).2 <| by rwa [LinearEquiv.apply_symm_apply]⟩

end FurtherProofs.ContactClass
