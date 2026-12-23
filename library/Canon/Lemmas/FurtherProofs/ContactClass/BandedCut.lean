/-
The compact disc with bands as a closed disc with identified sides.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FurtherProofs.ContactClass.BandedPlane
import Mathlib.Topology.ExtendFrom

/-!
# The cut of a disc with bands

The chart of the disc extends to the closed disc of radius `√5`, and runs along the middles of the
bands there.  So the compact part of a disc with bands is a closed disc with the two sides of each
band identified.

## Main results

* `ContactClass.BandedPlane.exists_cut`: the closed disc and its sides.
-/

open Set Function Filter Metric Complex Topology FarFloer.Contact FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Real

noncomputable section

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (B : BandedPlane e Y)

/-- The end coordinates are open at each point. -/
theorem map_nhds_endMap (d j : ℕ) {z : ℂ} (hz : z.im < 5) :
    map (endMap d j) (𝓝 z) = 𝓝 (endMap d j z) := by
  refine ((contDiffAt_endMap hz).hasStrictFDerivAt' (hasFDerivAt_endMap hz)
    (by simp)).map_nhds_eq_of_surj ?_
  exact LinearMap.range_eq_top.2 (LinearMap.equivOfDetNeZero _
    (det_endMap_deriv_pos d j hz).ne').surjective

/-- The chart of the disc in the coordinates of an end. -/
theorem BandedPlane.disc_endMap (p : Fin d × Bool) {z : ℂ} (hz : z ∈ band d) (h0 : 0 < z.im) :
    B.disc (endMap d (e p) z) = B.strip p.1 ((sideSign p.2 : ℂ) * z) := by
  have h5 : normSq (endMap d (e p) z) < 5 := by
    rw [normSq_endMap (by linarith [(abs_lt.1 hz.2).2])]
    linarith
  obtain ⟨i, b⟩ := p
  cases b
  · exact (B.disc_eq_strip_iff _ h5 i _ (by simpa [sideSign] using neg_mem_band hz)).2
      ⟨by simp [sideSign, h0.ne'], by simp [sideSign, gluePoint, h0.le.not_gt]⟩
  · exact (B.disc_eq_strip_iff _ h5 i _ (by simpa [sideSign] using hz)).2
      ⟨by simp [sideSign, h0.ne'], by simp [sideSign, gluePoint, h0]⟩

/-- The chart of the disc runs along the middles of the bands at the circle of radius `√5`. -/
theorem BandedPlane.tendsto_disc (p : Fin d × Bool) {z : ℂ} (hre : |z.re| < π / (2 * d))
    (h0 : z.im = 0) : Tendsto B.disc (𝓝[{ζ | normSq ζ < 5}] (endMap d (e p) z))
      (𝓝 (B.strip p.1 ((sideSign p.2 : ℂ) * z))) := by
  have hz : z ∈ band d := ⟨hre, by simp [h0]⟩
  have hm : (sideSign p.2 : ℂ) * z ∈ band d := by
    cases p.2
    exacts [by simpa [sideSign] using neg_mem_band hz, by simpa [sideSign] using hz]
  have hc : Tendsto (fun w => B.strip p.1 ((sideSign p.2 : ℂ) * w)) (𝓝 z) (𝓝 (B.strip p.1 _)) :=
    (B.isLocalDiffeomorphAt_strip _ _ hm).contMDiffAt.continuousAt.tendsto.comp
      ((continuous_const.mul continuous_id).tendsto z)
  intro U hU
  rw [mem_map, mem_nhdsWithin_iff_eventually, ← map_nhds_endMap d _ (by rw [h0]; norm_num),
    eventually_map]
  filter_upwards [hc hU, (isOpen_band d).mem_nhds hz] with w hw hwb h5
  rw [normSq_endMap (by linarith [(abs_lt.1 hwb.2).2])] at h5
  rwa [mem_preimage, B.disc_endMap p hwb (by linarith)]

/-- **The cut of a disc with bands**: its compact part is a closed disc with the two sides of each
band identified. -/
theorem BandedPlane.exists_cut [T2Space Y] (he : Injective e) :
    ∃ Q : ℂ → Y, ContinuousOn Q (closedBall 0 1) ∧
      Q '' closedBall 0 1 = {y | 0 ≤ B.height y} ∧
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, Q x = Q y ↔
        x = y ∨ ∃ i b, ∃ s ∈ Icc (-1 : ℝ) 1, x = side e (i, b) s ∧ y = side e (i, !b) s := by
  have hbij : Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp [mul_comm]⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) Y
  set D : Set ℂ := {ζ | normSq ζ < 5}
  have hD : ∀ {ζ}, normSq ζ ≤ 5 → ζ ∈ closure D := fun {ζ} h => by
    have hball : D = ball 0 √5 := by
      ext ζ
      rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), ← normSq_eq_norm_sq]
      rfl
    rw [hball, closure_ball 0 (by positivity), mem_closedBall_zero_iff,
      Real.le_sqrt (norm_nonneg _) (by norm_num), ← normSq_eq_norm_sq]
    exact h
  set Ψ := extendFrom D B.disc
  have hlt : ∀ ζ, normSq ζ < 5 → Tendsto B.disc (𝓝[D] ζ) (𝓝 (B.disc ζ)) := fun ζ h =>
    (B.isLocalDiffeomorphAt_disc ζ h).contMDiffAt.continuousAt.continuousWithinAt
  have hΨ : ∀ ζ, normSq ζ < 5 → Ψ ζ = B.disc ζ := fun ζ h => extendFrom_eq (hD h.le) (hlt ζ h)
  have hΨmid : ∀ (p : Fin d × Bool) (z : ℂ), |z.re| < π / (2 * d) → z.im = 0 →
      Ψ (endMap d (e p) z) = B.strip p.1 ((sideSign p.2 : ℂ) * z) := fun p z hre h0 =>
    extendFrom_eq (hD (by rw [normSq_endMap (by rw [h0]; norm_num), h0, sub_zero]))
      (B.tendsto_disc p hre h0)
  have hcut : ∀ ζ ∈ cutBody d, normSq ζ < 5 ∨
      ∃ p, ∃ s ∈ Icc (-1 : ℝ) 1, ζ = √5 • side e p s := fun ζ hζ => by
    refine hζ.1.lt_or_eq.imp_right fun h5 => ?_
    have hl : 0 ≤ lobes d ζ := by
      have h0 := hζ.2
      rw [profile, h5, sub_self, zero_pow two_ne_zero, zero_div, add_zero] at h0
      simpa using (le_div_iff₀ (pow_pos (denom_pos ζ) d)).1 h0
    refine exists_side_eq hbij (Nat.pos_of_ne_zero fun hd => ?_) h5 hl
    subst hd
    norm_num [lobes] at hl
  have hlim : ∀ ζ ∈ cutBody d, ∃ y, Tendsto B.disc (𝓝[D] ζ) (𝓝 y) := fun ζ hζ => by
    rcases hcut ζ hζ with h | ⟨p, s, hs, rfl⟩
    · exact ⟨_, hlt ζ h⟩
    · rw [sqrt_smul_side]
      exact ⟨_, B.tendsto_disc p (abs_sideSign_mul_lt p hs) (ofReal_im _)⟩
  have hheight : ∀ ζ ∈ cutBody d, B.height (Ψ ζ) = profile d ζ := fun ζ hζ => by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hD hζ.1)
    refine tendsto_nhds_unique ((B.contMDiff_height.continuous.tendsto _).comp
      (tendsto_extendFrom (hlim ζ hζ))) (Tendsto.congr' ?_
        (((contDiff_profile d).continuous.tendsto ζ).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with w hw using (B.height_disc w hw).symm
  -- the unit disc
  obtain ⟨Q, hQc, hQinj, hQim, -, hQside⟩ := exists_discMap d
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, Q w ∈ cutBody d := fun w hw =>
    hQim ▸ mem_image_of_mem Q hw
  have hball : ∀ p s, side e p s ∈ closedBall (0 : ℂ) 1 := fun p s =>
    mem_closedBall_zero_iff.2 (norm_side p s).le
  have hside : ∀ p, ∀ s ∈ Icc (-1 : ℝ) 1,
      Ψ (Q (side e p s)) = B.strip p.1 ((s * (π / (4 * d)) : ℝ) : ℂ) := fun p s hs => by
    rw [hQside _ (norm_side p s) (lobes_side_nonneg p hs), sqrt_smul_side,
      hΨmid p _ (abs_sideSign_mul_lt p hs) (ofReal_im _), ← ofReal_mul, mul_assoc (sideSign p.2),
      ← mul_assoc (sideSign p.2) (sideSign p.2), sideSign_mul_self, one_mul]
  have hcases : ∀ w ∈ closedBall (0 : ℂ) 1, normSq (Q w) < 5 ∨
      ∃ p, ∃ s ∈ Icc (-1 : ℝ) 1, w = side e p s := fun w hw =>
    (hcut _ (hmem w hw)).imp_right fun ⟨p, s, hs, h⟩ => ⟨p, s, hs, hQinj hw (hball p s)
      (h.trans (hQside _ (norm_side p s) (lobes_side_nonneg p hs)).symm)⟩
  refine ⟨Ψ ∘ Q, (continuousOn_extendFrom (fun ζ hζ => hD hζ.1) hlim).comp hQc hmem, ?_,
    fun x hx y hy => ⟨fun h => ?_, ?_⟩⟩
  · rw [image_comp, hQim]
    refine Subset.antisymm (image_subset_iff.2 fun ζ hζ => ?_) fun y hy => ?_
    · exact (hheight ζ hζ).ge.trans' hζ.2
    have hdisc : ∀ ζ, normSq ζ < 5 → B.disc ζ = y → y ∈ Ψ '' cutBody d := fun ζ h hζ =>
      ⟨ζ, ⟨h.le, by rw [← B.height_disc ζ h, hζ]; exact hy⟩, (hΨ ζ h).trans hζ⟩
    rcases B.exists_eq y with ⟨ζ, h, hζ⟩ | ⟨i, z, hz, rfl⟩
    · exact hdisc ζ h hζ
    by_cases h0 : z.im = 0
    · have h5 : z.im < 5 := by rw [h0]; norm_num
      refine ⟨endMap d (e (i, true)) z, ⟨by rw [normSq_endMap h5, h0, sub_zero], ?_⟩, ?_⟩
      · rw [profile_endMap (Fin.pos i) (by rw [h0]; norm_num), ← B.height_strip i z hz]
        exact hy
      · rw [hΨmid (i, true) z hz.1 h0]
        simp [sideSign]
    · have h5 := normSq_gluePoint_lt e i hz h0
      exact hdisc _ h5 ((B.disc_eq_strip_iff _ h5 i z hz).2 ⟨h0, rfl⟩)
  · have hband : ∀ (p : Fin d × Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
        ((s * (π / (4 * d)) : ℝ) : ℂ) ∈ band d := fun p s hs =>
      ⟨by rw [ofReal_re]; simpa [sideSign] using abs_sideSign_mul_lt (p.1, true) hs,
        by rw [ofReal_im]; norm_num⟩
    have hmix : ∀ {u v : ℂ}, normSq (Q u) < 5 → (∃ p, ∃ s ∈ Icc (-1 : ℝ) 1, v = side e p s) →
        Ψ (Q u) ≠ Ψ (Q v) := by
      rintro u _ hu ⟨p, s, hs, rfl⟩ h
      rw [hΨ _ hu, hside p s hs] at h
      exact ((B.disc_eq_strip_iff _ hu _ _ (hband p hs)).1 h).1 (ofReal_im _)
    rcases hcases x hx with hx5 | hx5 <;> rcases hcases y hy with hy5 | hy5
    · exact .inl (hQinj hx hy (B.injOn_disc hx5 hy5 (by rw [← hΨ _ hx5, ← hΨ _ hy5]; exact h)))
    · exact absurd h (hmix hx5 hy5)
    · exact absurd h.symm (hmix hy5 hx5)
    obtain ⟨⟨i, b⟩, s, hs, rfl⟩ := hx5
    obtain ⟨⟨j, c⟩, t, ht, rfl⟩ := hy5
    rw [comp_apply, comp_apply, hside _ s hs, hside _ t ht] at h
    obtain ⟨rfl, hst⟩ := B.eq_of_strip_eq i j _ (hband (i, b) hs) _ (hband (j, c) ht) h
    have hd : (0 : ℝ) < d := by exact_mod_cast Fin.pos i
    rw [ofReal_inj, mul_left_inj' (by positivity)] at hst
    subst hst
    rcases eq_or_ne c b with rfl | hne
    · exact .inl rfl
    · exact .inr ⟨i, b, s, hs, rfl, by rw [Bool.eq_not_of_ne hne]⟩
  · rintro (rfl | ⟨i, b, s, hs, rfl, rfl⟩)
    · rfl
    · rw [comp_apply, comp_apply, hside _ s hs, hside _ s hs]

end ContactClass
