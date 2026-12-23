/-
Twin pieces along a fine sweep between its contacts.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Chain.Proofs.Events
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepFamily
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepTwins

/-!
# Twin pieces along a sweep

Between the contacts a fine sweep and the opposite sweep are twins off the finitely many
passages, so twin pieces round the passages give one twin piece over every interval there.

## Main results

* `KhovanovStudies.LasagnaBraid.isTwinPiece_sweep`: **one twin piece between the contacts.**
-/

noncomputable section

open Set Filter FoamCat Knot Lasagna.CableBraid FurtherProofs.LasagnaBraid
open scoped Manifold Topology

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {m n : ℕ} {W : Winding m} {X : Exchange W n}
  {S : X.Sweep} {η σ γ d : ℝ}

/-- **One twin piece between the contacts**: from twin pieces over short intervals round the
passages, a twin piece over an interval without contacts and with no passage at its ends. -/
theorem isTwinPiece_sweep (hN : 2 ≤ N) (h : S.IsFine η σ γ d)
    (h' : S.opposite.IsFine η σ γ d) {s t : ℝ} (hst : s ≤ t)
    (hlevel : ∀ u ∈ Icc s t, |S.profile.level u| < 1)
    (hs : ∀ j υ, ¬ S.IsPassage η s j υ) (ht : ∀ j υ, ¬ S.IsPassage η t j υ)
    (hpassage : ∀ e ∈ Ioo s t, ∀ j υ, S.IsPassage η e j υ →
      ∃ δ > 0, ∀ a b, e - δ < a → a < e → e < b → b < e + δ →
        IsTwinPiece N k
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
            (rfl : sweepLink h a = sweepLink h a) (rfl : sweepLink h b = sweepLink h b))
          (Link.Isotopy.alongTo (isLinkFamily_sweepLink h')
            (rfl : sweepLink h' a = sweepLink h' a) (rfl : sweepLink h' b = sweepLink h' b))
          (fun i => (X.fst, pairEnd S i a)) fun i => (X.fst, pairEnd S i b)) :
    IsTwinPiece N k
      (Link.Isotopy.alongTo (isLinkFamily_sweepLink h)
        (rfl : sweepLink h s = sweepLink h s) (rfl : sweepLink h t = sweepLink h t))
      (Link.Isotopy.alongTo (isLinkFamily_sweepLink h')
        (rfl : sweepLink h' s = sweepLink h' s) (rfl : sweepLink h' t = sweepLink h' t))
      (fun i => (X.fst, pairEnd S i s)) fun i => (X.fst, pairEnd S i t) := by
  classical
  let E := (eventTimes h).filter (· ∈ Ioo s t)
  have hpass : ∀ u ∈ Icc s t, u ∈ eventTimes h → ∃ j υ, S.IsPassage η u j υ := fun u hu hu' =>
    (mem_eventTimes.1 hu').resolve_right (hlevel u hu).ne
  have hoff : ∀ u ∈ Icc s t, u ∉ E → u ∉ eventTimes h := fun u hu hn hu' => by
    obtain ⟨j, υ, hp⟩ := hpass u hu hu'
    rcases hu.1.eq_or_lt with rfl | hsu
    · exact hs j υ hp
    rcases hu.2.eq_or_lt with rfl | hut
    · exact ht j υ hp
    exact hn (Finset.mem_filter.2 ⟨hu', hsu, hut⟩)
  refine isTwinPiece_of_events (E := E) (A := fun _ => X.fst) (μ := fun i u => pairEnd S i u) hN
    (isLinkFamily_sweepLink h) (isLinkFamily_sweepLink h') hst
    (fun u hu => (Finset.mem_filter.1 hu).2) (fun i => (continuous_pairEnd S i).continuousOn)
    (fun u hu hn => exists_isProjectionOf_sweepLink h (hoff u hu hn))
    (fun u hu hn => isTwinAt_winding h h' (hlevel u hu) fun j υ hp =>
      hoff u hu hn (mem_eventTimes.2 (.inl ⟨j, υ, hp⟩))) fun e he => ?_
  obtain ⟨he', hI⟩ := Finset.mem_filter.1 he
  obtain ⟨j, υ, hp⟩ := hpass e (Ioo_subset_Icc_self hI) he'
  obtain ⟨δ, hδ, hpiece⟩ := hpassage e hI j υ hp
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self e hδ)] with a ha
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right e hδ)] with b hb
  exact hpiece a b ha.1 ha.2 hb.1 hb.2

end KhovanovStudies.LasagnaBraid

end
