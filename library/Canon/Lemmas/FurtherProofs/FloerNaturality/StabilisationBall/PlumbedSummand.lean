/-
The summand of a connected sum, without an open disc, as a closed part of the sum.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation

/-!
# The closed summand of a connected sum

In a connected sum with neck parameter `ε` the second surface without the open disc of radius `ε` is
the complement of the first surface without the closed unit disc: the circle of radius `ε` about the
one centre is the unit circle about the other.

## Main results

* `FurtherProofs.StabilisationBall.exists_closedSummand`.
-/

noncomputable section

open Set Metric Filter Function Topology FloerAnalysis

namespace FurtherProofs.StabilisationBall

variable {S T S' : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace S']
  [ChartedSpace ℂ S] [ChartedSpace ℂ T] [ChartedSpace ℂ S']

/-- The second summand without the open disc of radius `ε` is the complement in the connected sum of
the first summand without the closed unit disc. -/
theorem exists_closedSummand {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}
    {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph T S'}
    (h : IsPlumbing z w ε e₁ e₂) (hz : closedBall 0 1 ⊆ z.target) (hw : closedBall 0 1 ⊆ w.target)
    (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ ν : T → S', ContinuousOn ν (w.symm '' ball 0 ε)ᶜ ∧ InjOn ν (w.symm '' ball 0 ε)ᶜ ∧
      ν '' (w.symm '' ball 0 ε)ᶜ = (e₁ '' (z.symm '' closedBall 0 1)ᶜ)ᶜ ∧
      ∀ ζ : ℂ, ‖ζ‖ = ε → ν (w.symm ζ) = e₁ (z.symm (ε / ζ)) := by
  classical
  obtain ⟨hs₁, hs₂, -, -, hcov, hrel⟩ := h
  have hsub : closedBall (0 : ℂ) ε ⊆ closedBall 0 1 := closedBall_subset_closedBall h1.le
  -- points of the two discs
  have hmem₁ : ∀ v ∈ closedBall (0 : ℂ) 1, ε < ‖v‖ → z.symm v ∈ e₁.source := fun v hv hε => by
    rw [hs₁]
    rintro ⟨u, hu, huv⟩
    rw [z.symm.injOn (hz (hsub hu)) (hz hv) huv] at hu
    exact (mem_closedBall_zero_iff.1 hu).not_gt hε
  have hmem₂ : ∀ v ∈ closedBall (0 : ℂ) 1, (w.symm v ∈ e₂.source ↔ ε < ‖v‖) := fun v hv => by
    rw [hs₂, ← not_le, ← mem_closedBall_zero_iff, mem_compl_iff, not_iff_not]
    refine ⟨?_, fun hv' => ⟨v, hv', rfl⟩⟩
    rintro ⟨u, hu, huv⟩
    rwa [w.symm.injOn (hw (hsub hu)) (hw hv) huv] at hu
  have hnorm : ∀ ζ : ℂ, ζ ≠ 0 → ‖(ε : ℂ) / ζ‖ = ε / ‖ζ‖ := fun ζ _ => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  -- the neck
  have hneck : ∀ ζ : ℂ, ε < ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖ζ‖ < 1 → e₂ (w.symm ζ) = e₁ (z.symm (ε / ζ)) := by
    intro ζ hζ hζ1 hζ1'
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (h0.trans hζ)
    have hn : ‖(ε : ℂ) / ζ‖ < 1 := by
      rw [hnorm ζ hζ0, div_lt_one (h0.trans hζ)]
      exact hζ
    have hn' : ε < ‖(ε : ℂ) / ζ‖ := by
      rw [hnorm ζ hζ0, lt_div_iff₀ (h0.trans hζ)]
      nlinarith
    have hb : (ε : ℂ) / ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    have hb' : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ1
    refine ((hrel _ (hmem₁ _ hb hn') _ ((hmem₂ _ hb').2 hζ)).2 ⟨z.map_target (hz hb),
      w.map_target (hw hb'), ?_, ?_⟩).symm
    · rwa [z.right_inv (hz hb)]
    · rw [z.right_inv (hz hb), w.right_inv (hw hb'), div_mul_cancel₀ _ hζ0]
  let ν : T → S' := fun t => if t ∈ e₂.source then e₂ t else e₁ (z.symm (ε / w t))
  have hν₂ : ∀ t ∈ e₂.source, ν t = e₂ t := fun t ht => if_pos ht
  have hνc : ∀ ζ : ℂ, ‖ζ‖ = ε → ν (w.symm ζ) = e₁ (z.symm (ε / ζ)) := fun ζ hζ => by
    have hb : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hζ.le.trans h1.le)
    have : w.symm ζ ∉ e₂.source := fun h' => ((hmem₂ ζ hb).1 h').ne' hζ
    simp only [ν, if_neg this, w.right_inv (hw hb)]
  -- points off the open disc
  have hA : ∀ t, t ∉ w.symm '' ball 0 ε → t ∈ e₂.source ∨ ∃ ζ : ℂ, ‖ζ‖ = ε ∧ w.symm ζ = t := by
    intro t ht
    by_cases hts : t ∈ e₂.source
    · exact .inl hts
    · rw [hs₂, mem_compl_iff, not_not] at hts
      obtain ⟨ζ, hζ, rfl⟩ := hts
      refine .inr ⟨ζ, (mem_closedBall_zero_iff.1 hζ).antisymm ?_, rfl⟩
      exact not_lt.1 fun hlt => ht ⟨ζ, mem_ball_zero_iff.2 hlt, rfl⟩
  have hunit : ∀ ζ : ℂ, ‖ζ‖ = ε → ‖(ε : ℂ) / ζ‖ = 1 := fun ζ hζ => by
    rw [hnorm ζ (norm_pos_iff.1 (hζ ▸ h0)), hζ, div_self h0.ne']
  refine ⟨ν, ?_, ?_, ?_, hνc⟩
  · intro t ht
    rcases hA t ht with hts | ⟨ζ, hζ, rfl⟩
    · refine ((e₂.continuousAt hts).congr ?_).continuousWithinAt
      filter_upwards [e₂.open_source.mem_nhds hts] with s hs
      exact (hν₂ s hs).symm
    · have hb : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hζ.le.trans h1.le)
      have hts : w.symm ζ ∈ w.source := w.map_target (hw hb)
      have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ h0)
      have hwc : ContinuousAt w (w.symm ζ) := w.continuousAt hts
      have hub : (ε : ℂ) / ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hunit ζ hζ).le
      have hc : ContinuousAt (fun t => e₁ (z.symm (ε / w t))) (w.symm ζ) := by
        have h2 : ContinuousAt (fun t => (ε : ℂ) / w t) (w.symm ζ) :=
          continuousAt_const.div hwc (by rwa [w.right_inv (hw hb)])
        have h3 : ContinuousAt z.symm ((ε : ℂ) / w (w.symm ζ)) := by
          rw [w.right_inv (hw hb)]
          exact z.symm.continuousAt (hz hub)
        have h4 : ContinuousAt e₁ (z.symm ((ε : ℂ) / w (w.symm ζ))) := by
          rw [w.right_inv (hw hb)]
          exact e₁.continuousAt (hmem₁ _ hub (by rw [hunit ζ hζ]; exact h1))
        exact ContinuousAt.comp (f := fun t => z.symm ((ε : ℂ) / w t)) h4
          (ContinuousAt.comp (f := fun t => (ε : ℂ) / w t) h3 h2)
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (by
        rw [hνc ζ hζ, w.right_inv (hw hb)])
      have hlt : ∀ᶠ s in 𝓝 (w.symm ζ), ‖w s‖ < 1 := by
        refine hwc.norm.eventually_lt continuousAt_const ?_
        rw [w.right_inv (hw hb), hζ]
        exact h1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (w.open_source.mem_nhds hts),
        mem_nhdsWithin_of_mem_nhds hlt, self_mem_nhdsWithin] with s hs hs1 hsA
      by_cases hse : s ∈ e₂.source
      · rw [hν₂ s hse]
        have hb' : w s ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (le_of_lt hs1)
        have h5 := hneck (w s) ((hmem₂ _ hb').1 (by rwa [w.left_inv hs])) (le_of_lt hs1) hs1
        rwa [w.left_inv hs] at h5
      · exact if_neg hse
  · -- a point of the interior and one of the circle are different
    have hmix : ∀ t ∈ e₂.source, ∀ ζ : ℂ, ‖ζ‖ = ε → ν t ≠ ν (w.symm ζ) := fun t ht ζ hζ heq => by
      have hub : (ε : ℂ) / ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hunit ζ hζ).le
      rw [hν₂ t ht, hνc ζ hζ] at heq
      have h2 := ((hrel _ (hmem₁ _ hub (by rw [hunit ζ hζ]; exact h1)) t ht).1 heq.symm).2.2.1
      rw [z.right_inv (hz hub), hunit ζ hζ] at h2
      exact lt_irrefl _ h2
    intro t ht t' ht' heq
    rcases hA t ht with hts | ⟨ζ, hζ, rfl⟩
    · rcases hA t' ht' with hts' | ⟨ζ', hζ', rfl⟩
      · rw [hν₂ t hts, hν₂ t' hts'] at heq
        exact e₂.injOn hts hts' heq
      · exact absurd heq (hmix t hts ζ' hζ')
    · rcases hA t' ht' with hts' | ⟨ζ', hζ', rfl⟩
      · exact absurd heq.symm (hmix t' hts' ζ hζ)
      · have hub : ∀ ζ : ℂ, ‖ζ‖ = ε → (ε : ℂ) / ζ ∈ closedBall (0 : ℂ) 1 := fun ζ hζ =>
          mem_closedBall_zero_iff.2 (hunit ζ hζ).le
        rw [hνc ζ hζ, hνc ζ' hζ'] at heq
        have h2 := e₁.injOn (hmem₁ _ (hub ζ hζ) (by rw [hunit ζ hζ]; exact h1))
          (hmem₁ _ (hub ζ' hζ') (by rw [hunit ζ' hζ']; exact h1)) heq
        have h3 := z.symm.injOn (hz (hub ζ hζ)) (hz (hub ζ' hζ')) h2
        rw [← div_div_cancel₀ (b := ζ) hε0, h3, div_div_cancel₀ hε0]
  · have hdisc : ∀ x, x ∉ z.symm '' closedBall 0 1 → x ∈ e₁.source := fun x hx => by
      rw [hs₁]
      exact fun h' => hx (image_mono hsub h')
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩ ⟨x, hx, hxt⟩
      rcases hA t ht with hts | ⟨ζ, hζ, rfl⟩
      · rw [hν₂ t hts] at hxt
        obtain ⟨hxz, -, hx1, -⟩ := (hrel x (hdisc x hx) t hts).1 hxt
        exact hx ⟨z x, mem_closedBall_zero_iff.2 hx1.le, z.left_inv hxz⟩
      · have hub : (ε : ℂ) / ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hunit ζ hζ).le
        rw [hνc ζ hζ] at hxt
        exact hx (e₁.injOn (hdisc x hx) (hmem₁ _ hub (by rw [hunit ζ hζ]; exact h1)) hxt ▸
          mem_image_of_mem _ hub)
    · intro hs
      have hin : ∀ t ∈ e₂.source, t ∈ (w.symm '' ball 0 ε)ᶜ := fun t ht h' => by
        rw [hs₂] at ht
        exact ht (image_mono ball_subset_closedBall h')
      rcases (hcov ▸ mem_univ s : s ∈ e₁.target ∪ e₂.target) with hs' | hs'
      · have hx := e₁.map_target hs'
        by_cases hxd : e₁.symm s ∈ z.symm '' closedBall 0 1
        · obtain ⟨v, hv, hvs⟩ := hxd
          have hvs' : e₁ (z.symm v) = s := by rw [hvs, e₁.right_inv hs']
          have hvε : ε < ‖v‖ := not_le.1 fun hle => by
            rw [hs₁, ← hvs] at hx
            exact hx ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩
          have hv0 : v ≠ 0 := norm_pos_iff.1 (h0.trans hvε)
          have hinv : (ε : ℂ) / (ε / v) = v := by field_simp
          have hn : ε ≤ ‖(ε : ℂ) / v‖ := by
            rw [hnorm v hv0, le_div_iff₀ (h0.trans hvε)]
            have := mem_closedBall_zero_iff.1 hv
            nlinarith
          have hn1 : ‖(ε : ℂ) / v‖ < 1 := by
            rw [hnorm v hv0, div_lt_one (h0.trans hvε)]
            exact hvε
          have hb : (ε : ℂ) / v ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn1.le
          refine ⟨w.symm (ε / v), ?_, ?_⟩
          · rintro ⟨u, hu, huv⟩
            rw [w.symm.injOn (hw (hsub (ball_subset_closedBall hu))) (hw hb) huv] at hu
            exact (mem_ball_zero_iff.1 hu).not_ge hn
          · rcases hn.eq_or_lt with heq | hlt
            · rw [hνc _ heq.symm, hinv, hvs']
            · rw [hν₂ _ ((hmem₂ _ hb).2 hlt), hneck _ hlt hn1.le hn1, hinv, hvs']
        · exact absurd ⟨_, hxd, e₁.right_inv hs'⟩ hs
      · exact ⟨e₂.symm s, hin _ (e₂.map_target hs'), by
          rw [hν₂ _ (e₂.map_target hs'), e₂.right_inv hs']⟩

end FurtherProofs.StabilisationBall

end
