/-
The reverse of a gluing: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Comp
import Canon.Lemmas.Links2.Proofs.Bordism.Reverse
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Reverse
import Canon.Published2.Bordism.ReverseGluing

/-!
# The reverse of a gluing

Reversing a gluing of two bordisms exchanges the pieces. The diffeomorphism that does so for the
bordisms of the proofs, `Canon.Bordism.reverseGluing`, is the official one,
`Published2.Bordism.reverseGlue`, along the diffeomorphisms from the composites of the proofs to the
official gluings.

## Main results

* `Published2.Links.Bordism.gluingDiffeomorph`: the composite is the official gluing.
* `Published2.Links.Bordism.reverseGlue_gluingDiffeomorph`: the exchanges of the pieces agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y Z : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y)
  (W' : Canon.Bordism Y Z)

/-- The map from the composite of two bordisms of the proofs to the official gluing that is the
identity on each of the two pieces. -/
def gluingMap : (W.gluing W').Space → ((official W).glue (official W')).carrier :=
  (W.gluing W').desc (BordismB.glueInl (official W) (official W') ∘ officialPoint W)
    (BordismB.glueInr (official W) (official W') ∘ officialPoint W') fun y =>
      (BordismB.glueInl_eq_glueInr_iff _ _ _ _).2 ⟨y, by
        rw [BordismB.halfLineMk_zero]; exact ⟨rfl, rfl⟩⟩

/-- **The composite of two bordisms of the proofs is the official gluing, as a manifold**: the map
that is the identity on the two pieces is a diffeomorphism. -/
def gluingDiffeomorph : (W.gluing W').Space ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯
    ((official W).glue (official W')).carrier :=
  (officialDiffeomorph (W.comp W')).trans <|
    ((isGluing_official_comp W W').isLocalDiffeomorph_comparison (BordismB.isGluing_glue _ _)
      (ψ := gluingMap W W' ∘ (officialPoint (W.comp W')).symm) (fun _ => rfl)
        fun _ => rfl).diffeomorphOfBijective
      ((isGluing_official_comp W W').bijective_comparison (BordismB.isGluing_glue _ _)
        (fun _ => rfl) fun _ => rfl)

/-- **The exchange of the pieces of a reversed gluing is the official one**, for all pairs of
bordisms that can be composed: the diffeomorphisms onto the official gluings carry one to the
other. -/
theorem reverseGlue_gluingDiffeomorph (x : (W.gluing W').Space) :
    Published2.Bordism.reverseGlue (official W) (official W') (gluingDiffeomorph W W' x) =
      gluingDiffeomorph W'.reverse W.reverse (W.reverseGluing W' x) := by
  rcases (W.gluing W').exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

end Published2.Links.Bordism

end
