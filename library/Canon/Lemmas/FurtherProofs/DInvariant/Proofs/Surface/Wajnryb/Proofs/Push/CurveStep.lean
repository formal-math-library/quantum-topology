import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.Pushes
import Canon.Surface.Wajnryb.Proofs.Push.CurveInjective
import Canon.Surface.Wajnryb.Proofs.Push.Normalise

/-!
# The step in a marking

A marking of a homomorphism separates the words keeping the first curve from the turn and gives
their classes on the surface of genus one less, those of the cut family being the twists of its
configuration. So completeness of that configuration makes the group of the first curve act
faithfully: the pushes act freely beside the first twist and, beside turned pushes, as on the
closed surface, whose relator a conjugate of the push relator fixed by the turn represents.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking.eq_one_of_curveGroup`
-/

namespace FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking

open _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {G : Type} [Group G] {M : Type*} [Group M] {h : ℕ} {x : ℕ → G} {φ : G →* M}

/-- **The step in a marking.** If the configuration of genus `h` is complete, then a word fixing
the first curve that the marked homomorphism kills is trivial. -/
theorem eq_one_of_curveGroup (Mk : TwistMarking (h + 1) x φ) (R : Relations (h + 1) x)
    (hD : (x 1 * x 2) ^ 6 ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1))
    (hsq : h + 1 = 3 → hyperWord (h + 1) x ^ 2 = 1) (hlow : Surface.Wajnryb.IsComplete h
        (outerTwist h))
    {c : G} (hc : c ∈ pushGroup (h + 1) x)
    (hflip : Commute (flipWord x) (c * pushRelator x h * c⁻¹))
    {u : G} (hu : u ∈ curveGroup (h + 1) x) (h1 : φ u = 1) : u = 1 := by
  have hh : 2 ≤ h := by have := R.three_le; omega
  obtain ⟨b, hb, hge, hle, hbR⟩ := exists_pushHom x h
  obtain ⟨w, rfl⟩ : c ∈ b.range := hge hc
  obtain ⟨θ, hθ, hcut, h1', hf, hp, -⟩ := Mk.exists_cutClass hh
  have hxb : ∀ v, Commute (x 1) (b v) := fun v =>
    R.commute_one_curveGroup (keepGroup_le_curveGroup (pushGroup_le_keepGroup (hle ⟨v, rfl⟩)))
  refine R.eq_one_of_separation
    (fun u hu n hn => R.conj_mem_pushGroup_sup hD hu (Subgroup.mem_sup_left hn)) hD hsq φ
    (fun v hv => Mk.map_mul_flipWord_ne_one hh hv) θ hθ
    (a := outerTwist h) hlow (fun i hi => ?_) ?_ b (le_antisymm hle hge)
    (r := w * puncturedRelator h * w⁻¹) (by simpa [hbR] using hflip)
    (fun v k => Mk.eq_one_of_push hb hh) (fun v v' k h2 => ?_) hu h1
  · rw [cutMember, dif_pos hi]
    exact hcut i _ hi
  · rintro ⟨v, hv⟩ (rfl | rfl | rfl)
    exacts [h1' hv, hf hv, hp hv]
  · have hv := ker_closeHom_le_normalClosure
      (Mk.closeHom_eq_one_of_push hb hh R.flipWord_one.1 hxb h2)
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_) hv
    have := Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton (w * puncturedRelator h * w⁻¹))) w⁻¹
    simpa [mul_assoc] using this

end FurtherProofs.DInvariant.Surface.Wajnryb.TwistMarking
