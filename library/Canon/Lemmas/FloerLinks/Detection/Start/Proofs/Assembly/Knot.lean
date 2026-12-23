/-
Lemmas only: sampled starts of thick surfaces of knots.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Layered
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.Start
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.KnotSuture

/-!
# The start for knots

The piece of a thick surface of a knot is carried to its cut by the identity and its suture is a
knot of the class that turns in one sense, so a taut piece with the same edge and sutures has a
sampled start.

## Main results

* `FloerLinks.Detection.hasKnotStarts`
-/

noncomputable section

open Set Canon.Sutured
open Canon (SphereThree toSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- **Thick surfaces of knots give sampled starts.** -/
theorem hasKnotStarts : HasKnotStarts := by
  intro k height sign h
  obtain ⟨L, σ, hσ, hiso, hrange, hturn⟩ := h.exists_turned_suture
  obtain ⟨P, ht, hE, hne, hf, hheight, hpole, hsign⟩ := h.exists_piece
  have hP : IsCarried P (Diffeomorph.refl (𝓡 3) SphereThree ∞) height sign :=
    ⟨fun x => by simp [hheight x], hpole, hsign⟩
  have hedge : P.HasEdgeSutures := fun x hx => by
    rw [hE.isPreconnected.connectedComponentIn hx]
    exact hne.mono fun z hz => ⟨hz.1, hz⟩
  obtain ⟨P', ht', hh, hs, hf', hstart⟩ := exists_hasSampledStart h.contDiff_height
    h.contDiff_sign h.isCompact h.regular h.transverse hiso.toSphere hσ hrange hturn hP ht hf
    hedge hne h.exists_part
  exact ⟨P', ht', by simpa [Piece.edge, hh] using hE, hs ▸ hne, hf', hstart⟩

end FloerLinks.Detection

end
