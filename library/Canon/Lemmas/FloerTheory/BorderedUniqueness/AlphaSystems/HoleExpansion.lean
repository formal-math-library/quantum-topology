/-
The expansion of two punctures of a disc to two round holes.
-/
import Canon.Lemmas.FloerAnalysis.BP.PantsNormal
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Expanding punctures to holes

Two points of a round disc can be expanded radially to two round holes about them: the disc
without the two points goes bijectively to the disc without the two closed holes, and points at
some distance from the points stay.

## Main results

* `FloerAnalysis.BP.exists_holeExpansion`: the expansion of the plane.
* `FloerAnalysis.BP.exists_pantsExpansion`: the expansion into embedded pants.
-/

open Set Function Metric Filter Topology

noncomputable section

namespace FloerAnalysis.BP

variable {a : Fin 2 → ℂ} {ρ : Fin 2 → ℝ}

/-- The plane without two points expands onto the plane without two closed discs about them,
fixing what is at distance `ε` from the discs. -/
theorem exists_holeExpansion (hρ : ∀ k, 0 < ρ k) {ε : ℝ} (hε : 0 < ε)
    (hsep : ρ 0 + ρ 1 + 2 * ε < dist (a 0) (a 1)) :
    ∃ e : ℂ → ℂ, ContinuousOn e (range a)ᶜ ∧ InjOn e (range a)ᶜ ∧
      e '' (range a)ᶜ = {z | ∀ k, ρ k < dist z (a k)} ∧
      (∀ w, (∀ k, ρ k + ε ≤ dist w (a k)) → e w = w) ∧
      ∀ k w, w ≠ a k → dist w (a k) ≤ ρ k + ε →
        dist (e w) (a k) = ρ k + dist w (a k) * (ε / (ρ k + ε)) := by
  set T : Fin 2 → ℂ → ℂ := fun k w =>
    max 0 (ρ k * (1 - ‖w - a k‖ / (ρ k + ε))) • ((‖w - a k‖)⁻¹ • (w - a k)) with hT
  set e : ℂ → ℂ := fun w => w + (T 0 w + T 1 w) with he
  have hpos : ∀ k, 0 < ρ k + ε := fun k => add_pos (hρ k) hε
  have hsep' : ∀ k l, k ≠ l → ρ k + ρ l + 2 * ε < dist (a k) (a l) := fun k l hkl => by
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact hsep
    · simpa [dist_comm, add_comm (ρ 0)] using hsep
    · exact absurd rfl hkl
  -- the other disc is far
  have hfar : ∀ k l w, k ≠ l → dist w (a k) ≤ ρ k + ε → ρ l + ε ≤ dist w (a l) := by
    intro k l w hkl h
    have := dist_triangle_left (a k) (a l) w
    linarith [hsep' k l hkl]
  have hTzero : ∀ k w, ρ k + ε ≤ dist w (a k) → T k w = 0 := fun k w h => by
    rw [dist_eq_norm] at h
    simp only [hT]
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hρ k).le
      (sub_nonpos.2 ((one_le_div (hpos k)).2 h))), zero_smul]
  have hnear : ∀ k w, dist w (a k) ≤ ρ k + ε → e w = w + T k w := fun k w h => by
    fin_cases k
    · simp [he, hTzero 1 w (hfar 0 1 w (by decide) h)]
    · simp [he, hTzero 0 w (hfar 1 0 w (by decide) h)]
  -- the point at radius `η r` on the ray of `w`
  set η : Fin 2 → ℝ → ℝ := fun k r => ρ k + r * (ε / (ρ k + ε)) with hη
  have hray : ∀ k w, w ≠ a k → dist w (a k) ≤ ρ k + ε →
      e w = a k + η k ‖w - a k‖ • ((‖w - a k‖)⁻¹ • (w - a k)) := fun k w hw h => by
    have hr : ‖w - a k‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
    have hw' : w = a k + ‖w - a k‖ • ((‖w - a k‖)⁻¹ • (w - a k)) := by
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
    rw [hnear k w h]
    simp only [hT]
    rw [max_eq_right (mul_nonneg (hρ k).le
      (sub_nonneg.2 ((div_le_one (hpos k)).2 (by rwa [← dist_eq_norm]))))]
    nth_rw 1 [hw']
    rw [add_assoc, ← add_smul]
    congr 2
    simp only [hη]
    field_simp [(hpos k).ne']
    ring
  have hunit : ∀ k w, w ≠ a k → ‖(‖w - a k‖)⁻¹ • (w - a k)‖ = 1 := fun k w hw => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hw))]
  have hηpos : ∀ k r, 0 ≤ r → 0 < η k r := fun k r hr =>
    add_pos_of_pos_of_nonneg (hρ k) (mul_nonneg hr (div_nonneg hε.le (hpos k).le))
  have hdist : ∀ k w, w ≠ a k → dist w (a k) ≤ ρ k + ε →
      dist (e w) (a k) = η k ‖w - a k‖ := fun k w hw h => by
    rw [dist_eq_norm, hray k w hw h, add_sub_cancel_left, norm_smul, hunit k w hw, mul_one,
      Real.norm_of_nonneg (hηpos k _ (norm_nonneg _)).le]
  have hηiff : ∀ k r, η k r ≤ ρ k + ε ↔ r ≤ ρ k + ε := fun k r => by
    simp only [hη, add_le_add_iff_left, ← mul_div_assoc, div_le_iff₀ (hpos k)]
    rw [mul_comm ε, mul_le_mul_iff_left₀ hε]
  have hid : ∀ w, (∀ k, ρ k + ε ≤ dist w (a k)) → e w = w := fun w h => by
    simp [he, hTzero 0 w (h 0), hTzero 1 w (h 1)]
  have hcases : ∀ w, (∀ k, ρ k + ε ≤ dist w (a k)) ∨ ∃ k, dist w (a k) ≤ ρ k + ε := fun w => by
    by_cases h : ∃ k, dist w (a k) ≤ ρ k + ε
    · exact Or.inr h
    · push Not at h
      exact Or.inl fun k => (h k).le
  have hne : ∀ {w}, w ∈ (range a)ᶜ → ∀ k, w ≠ a k := fun {w} hw k h => hw ⟨k, h.symm⟩
  refine ⟨e, ?_, ?_, ?_, hid, fun k w hw h => by rw [hdist k w hw h, dist_eq_norm]⟩
  · intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    have hTc : ∀ k, ContinuousAt (T k) w := fun k => by
      have hr : ‖w - a k‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne hw k))
      simp only [hT]
      have h1 : Continuous fun w => max 0 (ρ k * (1 - ‖w - a k‖ / (ρ k + ε))) := by fun_prop
      have h2 : Continuous fun w : ℂ => w - a k := by fun_prop
      exact h1.continuousAt.smul ((h2.norm.continuousAt.inv₀ hr).smul h2.continuousAt)
    exact continuousAt_id.add ((hTc 0).add (hTc 1))
  · -- a point and its image are in the same disc
    have hkeep : ∀ k w, w ∈ (range a)ᶜ → dist (e w) (a k) ≤ ρ k + ε →
        dist w (a k) ≤ ρ k + ε := by
      intro k w hw h
      rcases hcases w with hall | ⟨l, hl⟩
      · rwa [hid w hall] at h
      by_cases hkl : l = k
      · exact hkl ▸ hl
      · have h' := hdist l w (hne hw l) hl
        have h'' : dist (e w) (a l) ≤ ρ l + ε := by rwa [h', hηiff, ← dist_eq_norm]
        have := dist_triangle_left (a l) (a k) (e w)
        linarith [hsep' l k hkl, hε]
    intro w hw w' hw' hee
    rcases hcases w with hall | ⟨k, hk⟩
    · rcases hcases w' with hall' | ⟨k, hk⟩
      · rwa [hid w hall, hid w' hall'] at hee
      · have h : dist (e w') (a k) ≤ ρ k + ε := by
          rwa [hdist k w' (hne hw' k) hk, hηiff, ← dist_eq_norm]
        have hk' := hkeep k w hw (hee ▸ h)
        rw [hray k w (hne hw k) hk', hray k w' (hne hw' k) hk] at hee
        have hn := congrArg norm (add_left_cancel hee)
        simp only [norm_smul, hunit k w (hne hw k), hunit k w' (hne hw' k), mul_one,
          Real.norm_of_nonneg (hηpos k _ (norm_nonneg _)).le] at hn
        have hr : ‖w - a k‖ = ‖w' - a k‖ := by
          simp only [hη, add_right_inj] at hn
          exact mul_right_cancel₀ (div_pos hε (hpos k)).ne' hn
        rw [hr] at hee
        have := smul_right_injective ℂ (hηpos k _ (norm_nonneg (w' - a k))).ne'
          (add_left_cancel hee)
        exact sub_left_inj.1 (smul_right_injective ℂ (inv_ne_zero
          (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne hw' k)))) this)
    · have h : dist (e w) (a k) ≤ ρ k + ε := by
        rwa [hdist k w (hne hw k) hk, hηiff, ← dist_eq_norm]
      have hk' := hkeep k w' hw' (hee ▸ h)
      rw [hray k w (hne hw k) hk, hray k w' (hne hw' k) hk'] at hee
      have hn := congrArg norm (add_left_cancel hee)
      simp only [norm_smul, hunit k w (hne hw k), hunit k w' (hne hw' k), mul_one,
        Real.norm_of_nonneg (hηpos k _ (norm_nonneg _)).le] at hn
      have hr : ‖w - a k‖ = ‖w' - a k‖ := by
        simp only [hη, add_right_inj] at hn
        exact mul_right_cancel₀ (div_pos hε (hpos k)).ne' hn
      rw [hr] at hee
      have := smul_right_injective ℂ (hηpos k _ (norm_nonneg (w' - a k))).ne'
        (add_left_cancel hee)
      exact sub_left_inj.1 (smul_right_injective ℂ (inv_ne_zero
        (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne hw' k)))) this)
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩ l
      rcases hcases w with hall | ⟨k, hk⟩
      · rw [hid w hall]
        linarith [hall l]
      have h := hdist k w (hne hw k) hk
      by_cases hkl : k = l
      · subst hkl
        rw [h]
        exact lt_add_of_pos_right _ (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne hw k)))
          (div_pos hε (hpos k)))
      · have h' : dist (e w) (a k) ≤ ρ k + ε := by rwa [h, hηiff, ← dist_eq_norm]
        linarith [hfar k l (e w) hkl h']
    · intro hz
      rcases hcases z with hall | ⟨k, hk⟩
      · exact ⟨z, fun ⟨l, hl⟩ => by linarith [hall l, dist_self z, hl ▸ hall l, hρ l], hid z hall⟩
      set s : ℝ := ‖z - a k‖
      have hs : ρ k < s := (hz k).trans_eq (dist_eq_norm _ _)
      set r : ℝ := (s - ρ k) * ((ρ k + ε) / ε) with hrd
      have hr : 0 < r := mul_pos (sub_pos.2 hs) (div_pos (hpos k) hε)
      have hηr : η k r = s := by
        simp only [hη, hrd]
        field_simp [(hpos k).ne', hε.ne']
        ring
      have hs0 : 0 < s := (hρ k).trans hs
      set w := a k + r • (s⁻¹ • (z - a k)) with hwd
      have hnorm : ‖w - a k‖ = r := by
        rw [hwd, add_sub_cancel_left, norm_smul, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hs0.ne', mul_one, Real.norm_of_nonneg hr.le]
      have hwk : dist w (a k) ≤ ρ k + ε := by
        rw [dist_eq_norm, hnorm, ← hηiff, hηr]
        exact (dist_eq_norm _ _).symm.trans_le hk
      have hwne : w ≠ a k := fun h => hr.ne' (by rw [← hnorm, h, sub_self, norm_zero])
      refine ⟨w, fun ⟨l, hl⟩ => ?_, ?_⟩
      · by_cases hkl : k = l
        · exact hwne (hkl ▸ hl.symm)
        · have := hfar k l w hkl hwk
          rw [← hl, dist_self] at this
          linarith [hρ l]
      · rw [hray k w hwne hwk, hnorm, hηr, hwd, add_sub_cancel_left, smul_smul r⁻¹,
          inv_mul_cancel₀ hr.ne', one_smul, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul,
          add_sub_cancel]

variable {S : Type*}

/-- **Pants as a twice punctured disc.**  A map of an open set about a disc with two holes is read
on a slightly larger disc without the centres of the holes; near such a centre it takes values
near the circle of that hole. -/
theorem exists_pantsExpansion {U : Set ℂ} (hU : IsOpen U) {R : ℝ} (hρ : ∀ k, 0 < ρ k)
    (hin : ∀ k, ‖a k‖ + ρ k < R) (hsep : ρ 0 + ρ 1 < dist (a 0) (a 1))
    (hQ : holedDisc a ρ R ⊆ U) :
    ∃ (R' : ℝ) (e : ℂ → ℂ), R < R' ∧ ContinuousOn e (range a)ᶜ ∧ InjOn e (range a)ᶜ ∧
      MapsTo e (ball 0 R' \ range a) U ∧ (∀ w ∈ sphere (0 : ℂ) R, e w = w) ∧
      e '' (closedBall 0 R \ range a) = {z | ‖z‖ ≤ R ∧ ∀ k, ρ k < dist z (a k)} ∧
      ∀ k, ∀ O, IsOpen O → sphere (a k) (ρ k) ⊆ O →
        ∀ᶠ w in 𝓝[≠] a k, e w ∈ O ∧ ρ k < dist (e w) (a k) := by
  obtain ⟨ε, hε, hεsep, hεin⟩ : ∃ ε : ℝ, 0 < ε ∧ ρ 0 + ρ 1 + 2 * ε < dist (a 0) (a 1) ∧
      ∀ k, ‖a k‖ + ρ k + ε < R := by
    set d := min ((dist (a 0) (a 1) - ρ 0 - ρ 1) / 2)
      (min (R - ‖a 0‖ - ρ 0) (R - ‖a 1‖ - ρ 1))
    have hd : 0 < d := lt_min (by linarith) (lt_min (by linarith [hin 0]) (by linarith [hin 1]))
    have h1 : d ≤ (dist (a 0) (a 1) - ρ 0 - ρ 1) / 2 := min_le_left _ _
    have h2 : d ≤ R - ‖a 0‖ - ρ 0 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : d ≤ R - ‖a 1‖ - ρ 1 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨d / 2, half_pos hd, by linarith, fun k => ?_⟩
    fin_cases k
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  obtain ⟨e, hec, hei, heim, heid, hed⟩ := exists_holeExpansion hρ hε hεsep
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_holedDisc (a := a) (ρ := ρ) R).exists_thickening_subset_open
    hU hQ
  have hR : 0 < R := (hρ 0).trans_le (by linarith [hin 0, norm_nonneg (a 0)])
  -- outside nothing moves
  have hout : ∀ w : ℂ, R ≤ ‖w‖ → ∀ k, ρ k + ε ≤ dist w (a k) := fun w hw k => by
    have := norm_sub_norm_le w (a k)
    rw [← dist_eq_norm] at this
    linarith [hεin k]
  have hinside : ∀ w ∈ (range a)ᶜ, ‖e w‖ ≤ R ↔ ‖w‖ ≤ R := by
    intro w hw
    by_cases h : ∀ k, ρ k + ε ≤ dist w (a k)
    · rw [heid w h]
    push Not at h
    obtain ⟨k, hk⟩ := h
    have hw' : w ≠ a k := fun e => hw ⟨k, e.symm⟩
    have hd := hed k w hw' hk.le
    have hle : dist w (a k) * (ε / (ρ k + ε)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (add_pos (hρ k) hε), mul_comm ε]
      exact mul_le_mul_of_nonneg_right hk.le hε.le
    have h1 := norm_sub_norm_le (e w) (a k)
    have h2 := norm_sub_norm_le w (a k)
    rw [← dist_eq_norm] at h1 h2
    exact iff_of_true (by linarith [hεin k]) (by linarith [hεin k])
  refine ⟨R + δ, e, lt_add_of_pos_right R hδ, hec, hei, fun w hw => ?_,
    fun w hw => heid w (hout w (mem_sphere_zero_iff_norm.1 hw).ge), ?_, fun k O hO hkO => ?_⟩
  · rcases le_or_gt ‖w‖ R with h | h
    · refine hQ ⟨(hinside w hw.2).2 h, fun k => (?_ : ρ k < dist (e w) (a k)).le⟩
      exact (heim.subset (mem_image_of_mem e hw.2)) k
    · rw [heid w (hout w h.le)]
      refine hδU (mem_thickening_iff.2 ⟨(R / ‖w‖) • w, ?_, ?_⟩)
      · have hn : ‖(R / ‖w‖) • w‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (hR.trans h).ne']
        exact ⟨hn.le, fun k => (lt_dist_hole (hin k) hn.ge).le⟩
      · rw [dist_eq_norm, show w - (R / ‖w‖) • w = (1 - R / ‖w‖) • w by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one (hR.trans h)).2 h.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ (hR.trans h).ne']
        linarith [mem_ball_zero_iff.1 hw.1]
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hinside w hw.2).2 (mem_closedBall_zero_iff.1 hw.1),
        heim.subset (mem_image_of_mem e hw.2)⟩
    · rintro ⟨hzR, hz⟩
      obtain ⟨w, hw, rfl⟩ := heim.symm.subset hz
      exact ⟨w, ⟨mem_closedBall_zero_iff.2 ((hinside w hw).1 hzR), hw⟩, rfl⟩
  · obtain ⟨η, hη, hηO⟩ := (isCompact_sphere (a k) (ρ k)).exists_thickening_subset_open hO hkO
    have hc : 0 < ε / (ρ k + ε) := div_pos hε (add_pos (hρ k) hε)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a k)
        (lt_min (add_pos (hρ k) hε) (div_pos hη hc)))] with w hw hwb
    obtain ⟨hw1, hw2⟩ := lt_min_iff.1 (mem_ball.1 hwb)
    have hd := hed k w hw hw1.le
    have hlt : ρ k < dist (e w) (a k) := by
      rw [hd]
      exact lt_add_of_pos_right _ (mul_pos (dist_pos.2 hw) hc)
    refine ⟨hηO (mem_thickening_iff.2 ⟨a k + (ρ k / dist (e w) (a k)) • (e w - a k), ?_, ?_⟩), hlt⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
        Real.norm_of_nonneg (div_nonneg (hρ k).le dist_nonneg),
        div_mul_cancel₀ _ ((hρ k).trans hlt).ne']
    · rw [dist_eq_norm, show e w - (a k + (ρ k / dist (e w) (a k)) • (e w - a k)) =
          (1 - ρ k / dist (e w) (a k)) • (e w - a k) by
        rw [sub_smul, one_smul]; abel, norm_smul, ← dist_eq_norm (e w) (a k),
        Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one ((hρ k).trans hlt)).2 hlt.le)), sub_mul,
        one_mul, div_mul_cancel₀ _ ((hρ k).trans hlt).ne', hd, add_sub_cancel_left]
      exact (lt_div_iff₀ hc).1 hw2

end FloerAnalysis.BP

end
