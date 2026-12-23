/-
The number of legs of the coupons at a row of feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandingFans
import Canon.Lemmas.FurtherNotions.KirbyStack.RowFrames
import Canon.Lemmas.FurtherNotions.KirbyStack.RowRays

/-!
# The number of legs at a row of feet

When the ribbons of a picture follow the legs of a row of feet, these are the legs of the coupons in
the feet.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.legCount_of_followsRow`
-/

open Set Function Metric Skein EuclideanSpace
open RibbonGraphB (outward)

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Every ray of a foot meets the unit sphere once. -/
theorem ncard_footRays (n : ℕ) (top : Bool) : {v | ‖v‖ = 1 ∧ v ∈ footRays n top}.ncard = n := by
  let f : ℕ → Space := fun j => !₂[8 / 3 * offset n j, 0, outward top]
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hf : ∀ j, 0 < ‖f j‖ := fun j => norm_pos_iff.2 fun h => by
    have h1 : outward top = 0 := congrArg (fun p : Space => p 2) h
    simp [h1] at ho
  have hi : Injective fun j => ‖f j‖⁻¹ • f j := fun j j' h => by
    have h2 : ‖f j‖⁻¹ * outward top = ‖f j'‖⁻¹ * outward top := congrArg (fun p : Space => p 2) h
    have h0 : ‖f j‖⁻¹ * (8 / 3 * offset n j) = ‖f j'‖⁻¹ * (8 / 3 * offset n j') :=
      congrArg (fun p : Space => p 0) h
    rw [mul_left_inj' (fun h => by simp [h] at ho)] at h2
    rw [h2] at h0
    exact offset_injective (mul_left_cancel₀ (by norm_num)
      (mul_left_cancel₀ (inv_pos.2 (hf j')).ne' h0))
  have hs : {v | ‖v‖ = 1 ∧ v ∈ footRays n top} = (fun j => ‖f j‖⁻¹ • f j) '' Iio n := by
    ext v
    constructor
    · rintro ⟨hv, h1, h2, j, hj, h3⟩
      have h4 : v = (outward top * v 2) • f j := by
        ext l
        fin_cases l
        · exact h3.trans (mul_comm _ _)
        · simpa [f] using h1
        · show v 2 = outward top * v 2 * outward top
          linear_combination -v 2 * ho
      refine ⟨j, hj, ?_⟩
      rw [h4, norm_smul, Real.norm_of_nonneg h2.le] at hv
      exact (h4.trans (by rw [← inv_eq_of_mul_eq_one_left hv])).symm
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, mul_zero _, ?_, j, hj, ?_⟩
      · show ‖‖f j‖⁻¹ • f j‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hf j).ne']
      · show 0 < outward top * (‖f j‖⁻¹ * outward top)
        rw [mul_left_comm, ho, mul_one]
        exact inv_pos.2 (hf j)
      · show ‖f j‖⁻¹ * (8 / 3 * offset n j) =
          8 / 3 * offset n j * (outward top * (‖f j‖⁻¹ * outward top))
        linear_combination -(8 / 3 * offset n j * ‖f j‖⁻¹) * ho
  rw [hs, ncard_image_of_injective _ hi, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]

/-- A unit vector which a foot carries to the axis of a foot is vertical. -/
theorem exists_eq_single_of_standardFoot_eq {i j : ℕ} {z z' : ℝ} {e c : Bool} {v : Space}
    (hv : ‖v‖ = 1) (h : standardFoot i z e v = standardFoot j z' c 0) :
    ∃ top, v = single 2 (outward top) ∧ z' = z + outward top / 8 := by
  have h0 := congrArg (fun p : Space => p 0) h
  have h1 := congrArg (fun p : Space => p 1) h
  have h2 := congrArg (fun p : Space => p 2) h
  obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero
    ((PiLp.norm_apply_le v 0).trans (hv.trans_le (by norm_num))) (by simp) h0
  have h3 : v = single 2 (v 2) := by
    ext l
    cases e <;> fin_cases l <;> simp [standardFoot] at h0 h1 ⊢ <;> assumption
  simp only [standardFoot_apply_two, PiLp.zero_apply, zero_div, add_zero] at h2
  rw [h3, PiLp.norm_single, Real.norm_eq_abs, abs_eq zero_le_one] at hv
  obtain hv | hv := hv
  · exact ⟨true, by simpa [outward, hv] using h3, by simp [outward, ← h2, hv]⟩
  · exact ⟨false, by simpa [outward, hv] using h3, by simp [outward, ← h2, hv]⟩

namespace OneHandlebody

variable {s t n r m i : ℕ} {k : ℕ → ℕ} {z : ℝ} {e : Bool} {v : Space} {V : OneHandlebody s t}
  {b : Fin n → ℝ × ℝ → V.region.Front}

/-- The ribbons of the picture meet the unit sphere of a foot in points of the cores, and in an end
of a leg to the bottom or to the top of the cube. -/
theorem exists_isPicturePoint_iff (hφ : standardFoot i z ∈ V.region.feet) (hv : ‖v‖ = 1) :
    (∃ τ ν, V.IsPicturePoint (cutRadius fun _ => 1) b (standardFoot i z e v) τ ν) ↔
      (∃ τ ν, V.region.IsFrame (standardFoot i z e) b v τ ν) ∨
        ∃ top, (standardFoot i z ∈ if top then standardFeet t V.height else standardFeet s 0) ∧
          v = single 2 (outward top) := by
  have hv2 : v ∈ closedBall (0 : Space) 2 := by
    rw [mem_closedBall_zero_iff, hv]
    exact one_le_two
  have h0 : ∀ {n : ℕ} {y : ℝ}, standardFoot i z ∈ standardFeet n y → z = y := fun ⟨_, _, h⟩ =>
    (standardFoot_inj h).2
  have hp : ∀ {z' : ℝ} {j : ℕ} {c : Bool}, standardFoot i z e v = standardFoot j z' c 0 →
      standardFoot i z e v 2 = z' := fun h => by rw [h, standardFoot_zero_two]
  simp only [isPicturePoint_one_iff]
  constructor
  · rintro ⟨τ, ν, ⟨⟨j, x, κ, hκ, hκb, hx, -, -⟩, -⟩ |
      ⟨⟨z', hz, j, -, c, h⟩ | ⟨z', hz, j, -, c, h⟩, -⟩⟩
    · obtain ⟨κ', h1, h2, h3⟩ := Region.exists_ball_lift hφ e hv2 hκ hx
      refine Or.inl ⟨_, _, j, x, κ', h1, ?_, h2, rfl, rfl⟩
      filter_upwards [h3, hκb] with q h4 h5
      rwa [h4]
    · obtain ⟨top, rfl, h1⟩ := exists_eq_single_of_standardFoot_eq hv h
      have h2 : standardFoot i z ∈ standardFeet s 0 := by
        by_contra h3
        linarith [hp h, apply_two_pos hφ h3 e hv2, hz.2]
      rw [h0 h2] at h1
      cases top
      · exact Or.inr ⟨false, h2, rfl⟩
      · simp [outward] at h1
        linarith [hz.2]
    · obtain ⟨top, rfl, h1⟩ := exists_eq_single_of_standardFoot_eq hv h
      have h2 : standardFoot i z ∈ standardFeet t V.height := by
        by_contra h3
        linarith [hp h, apply_two_lt hφ h3 e hv2, hz.1]
      rw [h0 h2] at h1
      cases top
      · simp [outward] at h1
        linarith [hz.1]
      · exact Or.inr ⟨true, h2, rfl⟩
  · rintro (⟨τ, ν, h⟩ | ⟨top, h, rfl⟩)
    · refine ⟨_, _, Or.inl ⟨Region.IsFrame.apply (a := id) (f := standardFoot i z e) h
        (contDiff_standardFoot i z e), ?_⟩⟩
      rintro ψ hψ c ⟨u, hu, hu'⟩
      rw [mem_ball_zero_iff] at hu
      obtain ⟨-, -, rfl⟩ := V.region.isFeet.injective ψ hψ _ hφ c e u
        (mem_closedBall_zero_iff.2 (by linarith)) v hv2 hu'
      exact hu.ne hv
    · have h1 : standardFoot i z e (single 2 (outward top)) =
          standardFoot i (z + outward top / 8) e 0 := by
        ext l
        cases e <;> fin_cases l <;> simp [standardFoot]
      refine ⟨_, _, Or.inr ⟨?_, rfl, rfl⟩⟩
      cases top
      · obtain ⟨j, hj, h2⟩ := id h
        obtain ⟨rfl, rfl⟩ := standardFoot_inj h2
        exact Or.inl ⟨_, by norm_num [outward], i, hj, e, h1⟩
      · obtain ⟨j, hj, h2⟩ := id h
        obtain ⟨rfl, rfl⟩ := standardFoot_inj h2
        exact Or.inr ⟨_, by norm_num [outward], i, hj, e, h1⟩

/-- The legs of a coupon are the points of the ribbons on one half of the sphere. -/
theorem legCount_eq_ncard (hφ : standardFoot i z ∈ V.region.feet) (top : Bool) :
    V.legCount (cutRadius fun _ => 1) b (standardFoot i z) e top =
      {v : Space | ‖v‖ = 1 ∧ 0 < outward top * v 2 ∧
        ∃ τ ν, V.IsPicturePoint (cutRadius fun _ => 1) b (standardFoot i z e v) τ ν}.ncard := by
  have h0 : ∀ v : Space, ‖v‖ = 1 → 0 < outward top * v 2 →
      ((∃ τ ν, V.IsPicturePoint (cutRadius fun _ => 1) b (standardFoot i z e v) τ ν) ↔
        (∃ τ ν, V.region.IsFrame (standardFoot i z e) b v τ ν) ∨
          (standardFoot i z ∈ if top then standardFeet t V.height else standardFeet s 0) ∧
            v = single 2 (outward top)) := by
    intro v hv hv'
    refine (exists_isPicturePoint_iff hφ hv).trans (or_congr_right ⟨?_, fun h => ⟨top, h⟩⟩)
    rintro ⟨top', h, rfl⟩
    obtain rfl := eq_of_outward_mul_pos (top' := top') hv' (by cases top' <;> simp [outward])
    exact ⟨h, rfl⟩
  rw [legCount, legs, cutRadius_one]
  by_cases hc : standardFoot i z ∈ if top then standardFeet t V.height else standardFeet s 0
  · have h1 : ∀ v : Space, 0 < outward top * v 2 →
        ¬∃ τ ν, V.region.IsFrame (standardFoot i z e) b v τ ν := fun v hv ⟨τ, ν, h⟩ => by
      have h2 := V.mem_region_carrier.1 (Region.IsFrame.apply (a := id) (f := standardFoot i z e) h
        (contDiff_standardFoot i z e)).mem_outside.1
      rw [standardFoot_apply_two] at h2
      cases top <;> obtain ⟨_, -, h3⟩ := hc <;> have h4 := (standardFoot_inj h3).2 <;>
        simp [outward] at hv <;> linarith
    have h2 : ‖(single 2 (outward top) : Space)‖ = 1 ∧
        0 < outward top * (single 2 (outward top) : Space) 2 := by
      cases top <;> simp [outward]
    rw [if_pos hc, (eq_empty_of_forall_notMem fun v hv => h1 v hv.2.1 hv.2.2 :
      {v : Space | ‖v‖ = 1 ∧ 0 < outward top * v 2 ∧
        ∃ τ ν, V.region.IsFrame (standardFoot i z e) b v τ ν} = ∅), ncard_empty, eq_comm,
      ncard_eq_one]
    refine ⟨single 2 (outward top), Subset.antisymm (fun v ⟨hv, hv', h⟩ =>
      (((h0 v hv hv').1 h).resolve_left (h1 v hv')).2) ?_⟩
    rintro _ rfl
    exact ⟨h2.1, h2.2, (h0 _ h2.1 h2.2).2 (Or.inr ⟨hc, rfl⟩)⟩
  · rw [if_neg hc, add_zero]
    congr 1
    ext v
    exact and_congr_right fun hv => and_congr_right fun hv' =>
      (or_iff_left fun h => hc h.1).symm.trans (h0 v hv hv').symm

/-- The coupons in the feet of a row have the legs of the row. -/
theorem legCount_rowHandle (h : FollowsRow (V.IsPicturePoint (cutRadius fun _ => 1) b) r m k z)
    (hz : rowFeet r m z ⊆ V.region.feet) (hi : i < r + m) (e top : Bool) :
    V.legCount (cutRadius fun _ => 1) b (rowHandle r z i) e top = legNumber r k i top := by
  have hφ : rowHandle r z i ∈ rowFeet r m z := mem_rowFeet_iff.2 ⟨i, hi, rfl⟩
  rw [rowHandle, legCount_eq_ncard (hz hφ), ← ncard_footRays (legNumber r k i top) top]
  congr 1
  ext v
  refine and_congr_right fun hv => ⟨fun ⟨h1, τ, ν, h2⟩ => ?_, fun h1 => ⟨h1.2.1, ?_⟩⟩
  · obtain ⟨top', h3⟩ := (rowHandle_mem_rowLegs_iff hi (hv.trans_le one_le_two)).1
      (h.of_point _ τ ν h2 (abs_rowHandle_sub_le (hv.trans_le one_le_two))).1
    rwa [eq_of_outward_mul_pos h1 h3.2.1]
  · refine h.exists_point _ ((rowHandle_mem_rowLegs_iff hi (hv.trans_le one_le_two)).2 ⟨_, h1⟩) ?_
    rintro ψ hψ c ⟨u, hu, hu'⟩
    rw [mem_ball_zero_iff] at hu
    obtain ⟨-, -, rfl⟩ := V.region.isFeet.injective ψ (hz hψ) _ (hz hφ) c e u
      (mem_closedBall_zero_iff.2 (by linarith)) v (mem_closedBall_zero_iff.2 (by linarith)) hu'
    exact hu.ne hv

/-- **The number of legs at the feet of a row.** -/
theorem legCount_of_followsRow
    (h : FollowsRow (V.IsPicturePoint (cutRadius fun _ => 1) b) r m k z)
    (hz : rowFeet r m z ⊆ V.region.feet) (e : Bool) :
    (∀ i < r, ∀ top, V.legCount (cutRadius fun _ => 1) b (standardFoot i z) e top = 1) ∧
    ∀ i < m, V.legCount (cutRadius fun _ => 1) b (standardFoot (r + i) (z + 1 / 2)) e false = 0 ∧
      V.legCount (cutRadius fun _ => 1) b (standardFoot (r + i) (z + 1 / 2)) e true = k i := by
  refine ⟨fun i hi top => ?_, fun i hi => ?_⟩
  · have h1 := legCount_rowHandle h hz (by omega : i < r + m) e top
    rwa [rowHandle, rowLift, if_pos hi, add_zero, legNumber, if_pos hi] at h1
  · have h1 := legCount_rowHandle h hz (by omega : r + i < r + m) e
    simp only [rowHandle, rowLift, legNumber, add_lt_iff_neg_left, not_lt_zero, if_false] at h1
    exact ⟨by simpa using h1 false, by simpa using h1 true⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
