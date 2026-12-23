/-
The model of Seifert's surface near a crossing exists.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.BandImmersion
import Canon.Lemmas.Knot.SeifertAlgorithm.ParamSurface
import Canon.Lemmas.Knot.SeifertAlgorithm.RectangleDisc

/-!
# Existence of the band model

The half-twisted band at a crossing is the image of the rectangle `[-3/4, 3/4] × [-1, 1]` under
the map `(u, t) ↦ (u ρ(t u) / ρ u, t u, Z u + t g u)`: for `t = 1` and `t = -1` it runs through
the over and the under strand, for `u = ∓ 3/4` through the two arcs of the smoothing, and for
`u = 0` through the vertical segment over the crossing point.  This file contains auxiliary
definitions and lemmas only.

## Main statements

* `Knot.SeifertAlgorithm.mem_band_iff_of_le`: near the plane the band consists of the vertical
  walls over the two arcs.
* `Knot.SeifertAlgorithm.isMarked_band`: the band is a disc, with its four sides as chain.
* `Knot.SeifertAlgorithm.bandModel`: the band model.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

/-- The height of the over strand of the band model is smooth. -/
theorem contDiff_bandOver : ContDiff ℝ ∞ bandOver := contDiff_bandHeight.add contDiff_bandBump

/-- The height of the under strand of the band model is smooth. -/
theorem contDiff_bandUnder : ContDiff ℝ ∞ bandUnder := contDiff_bandHeight.sub contDiff_bandBump

/-- The side `t = 1` of the rectangle of parameters goes to the over strand. -/
theorem bandMap_one (u : ℝ) : bandMap (u, 1) = !₂[u, u, bandOver u] := by
  refine eq_of_apply ?_ ?_ ?_
  · simp [(bandRho_pos u).ne']
  · simp
  · simp [bandOver]

/-- The side `t = -1` of the rectangle of parameters goes to the under strand. -/
theorem bandMap_neg_one (u : ℝ) : bandMap (-u, -1) = !₂[-u, u, bandUnder u] := by
  refine eq_of_apply ?_ ?_ ?_
  · have h := (bandRho_pos u).ne'
    simp only [bandMap_apply_zero, neg_mul_neg, one_mul, bandRho_neg]
    simp only [Matrix.cons_val_zero]
    field_simp
  · simp
  · simp [bandUnder, bandHeight_neg, bandBump_neg]
    ring

/-- The over strand of the band model is at height `0` for `3/4 ≤ |y|`. -/
theorem bandOver_eq_zero {y : ℝ} (hy : 3 / 4 ≤ |y|) : bandOver y = 0 := by
  rw [bandOver, bandHeight_eq_zero hy, bandBump_eq_zero (by linarith), add_zero]

/-- The under strand of the band model is at height `0` for `3/4 ≤ |y|`. -/
theorem bandUnder_eq_zero {y : ℝ} (hy : 3 / 4 ≤ |y|) : bandUnder y = 0 := by
  rw [bandUnder, bandHeight_eq_zero hy, bandBump_eq_zero (by linarith), sub_zero]

/-- The under strand of the band model is nowhere higher than the over strand. -/
theorem bandUnder_le_bandOver (y : ℝ) : bandUnder y ≤ bandOver y := by
  have := bandBump_nonneg y
  unfold bandUnder bandOver
  linarith

/-- The under strand of the band model is at least at half of the mean height. -/
theorem half_bandHeight_le_bandUnder (y : ℝ) : bandHeight y / 2 ≤ bandUnder y := by
  have := bandBump_le_bandHeight y
  unfold bandUnder
  linarith

/-- The under strand of the band model is above the plane for `|y| < 3/4`. -/
theorem bandUnder_pos {y : ℝ} (hy : |y| < 3 / 4) : 0 < bandUnder y := by
  have := half_bandHeight_le_bandUnder y
  have := bandHeight_pos hy
  linarith

/-- The over strand of the band model is at most at height `1`. -/
theorem bandOver_le_one (y : ℝ) : bandOver y ≤ 1 := by
  have := bandHeight_le y
  have := bandBump_le y
  unfold bandOver
  linarith

/-- The height `bandLow` is positive. -/
theorem bandLow_pos : 0 < bandLow :=
  half_pos (bandHeight_pos (by rw [abs_of_pos (by norm_num)]; norm_num))

/-- For `|y| < 1/2` the under strand of the band model is above the height `bandLow`. -/
theorem bandLow_lt_bandUnder {y : ℝ} (hy : |y| < 1 / 2) : bandLow < bandUnder y := by
  have h1 := half_bandHeight_le_bandUnder y
  have h2 : bandHeight (5 / 8) < bandHeight y :=
    bandHeight_lt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]; linarith)
      (by rw [abs_of_pos (by norm_num)]; norm_num)
  unfold bandLow
  linarith

/-- The image of a point `(u, t)` of the rectangle of parameters is at least as high as the under
strand at `u`. -/
theorem bandUnder_le_bandMap_apply_two {w : ℝ × ℝ} (hw : w ∈ bandRect) :
    bandUnder w.1 ≤ bandMap w 2 := by
  have h1 := bandBump_nonneg w.1
  have h2 : -1 ≤ w.2 := hw.2.1
  rw [bandMap_apply_two, bandUnder]
  nlinarith

/-- The image of a point `(u, t)` of the rectangle of parameters is at most as high as the over
strand at `u`. -/
theorem bandMap_apply_two_le_bandOver {w : ℝ × ℝ} (hw : w ∈ bandRect) :
    bandMap w 2 ≤ bandOver w.1 := by
  have h1 := bandBump_nonneg w.1
  have h2 : w.2 ≤ 1 := hw.2.2
  rw [bandMap_apply_two, bandOver]
  nlinarith

/-- For a point `(u, t)` of the rectangle of parameters, `|t u| ≤ |u|`. -/
theorem abs_mul_le_of_mem_bandRect {w : ℝ × ℝ} (hw : w ∈ bandRect) : |w.2 * w.1| ≤ |w.1| := by
  rw [abs_mul]
  have h1 : |w.2| ≤ 1 := abs_le.2 hw.2
  have := abs_nonneg w.1
  nlinarith

/-- For a point `(u, t)` of the rectangle of parameters, `|u| ≤ 3/4`. -/
theorem abs_le_of_mem_bandRect {w : ℝ × ℝ} (hw : w ∈ bandRect) : |w.1| ≤ 3 / 4 := abs_le.2 hw.1

/-- The image of a point of parameters lies between the two arcs of the smoothing. -/
theorem abs_bandMap_apply_zero_le (w : ℝ × ℝ) : |bandMap w 0| ≤ bandRho (w.2 * w.1) := by
  have h1 := bandRho_pos w.1
  have h2 := bandRho_pos (w.2 * w.1)
  have h3 := abs_le_bandRho w.1
  rw [bandMap_apply_zero, abs_div, abs_mul, abs_of_pos h1, abs_of_pos h2, div_le_iff₀ h1]
  nlinarith

/-- The band of the model lies over the region between the two arcs, between the heights `0` and
`1`. -/
theorem subset_band {q : E3} (hq : q ∈ band) :
    |q 1| ≤ 3 / 4 ∧ |q 0| ≤ bandRho (q 1) ∧ 0 ≤ q 2 ∧ q 2 ≤ 1 := by
  obtain ⟨w, hw, rfl⟩ := hq
  refine ⟨?_, abs_bandMap_apply_zero_le w, ?_, ?_⟩
  · exact (abs_mul_le_of_mem_bandRect hw).trans (abs_le_of_mem_bandRect hw)
  · have h1 := bandUnder_le_bandMap_apply_two hw
    have h2 := half_bandHeight_le_bandUnder w.1
    have h3 := bandHeight_nonneg w.1
    linarith
  · exact (bandMap_apply_two_le_bandOver hw).trans (bandOver_le_one _)

/-- The two long sides lie in the rectangle of parameters. -/
theorem bandSides_subset : bandSides ⊆ bandRect := fun _ h => h.1

/-- The two long sides of the rectangle of parameters go onto the two strands of the model. -/
theorem image_bandSides : bandMap '' bandSides = strands bandOver bandUnder := by
  ext q
  constructor
  · rintro ⟨⟨u, t⟩, ⟨hw, ht⟩, rfl⟩
    have hu : |u| ≤ 3 / 4 := abs_le_of_mem_bandRect hw
    rcases ht with ht | ht
    · have ht' : t = 1 := ht
      subst ht'
      exact ⟨u, hu, Or.inl (bandMap_one u)⟩
    · have ht' : t = -1 := ht
      subst ht'
      refine ⟨-u, by rwa [abs_neg], Or.inr ?_⟩
      simpa using bandMap_neg_one (-u)
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact ⟨(y, 1), ⟨⟨abs_le.1 hy, by norm_num⟩, Or.inl rfl⟩, bandMap_one y⟩
    · refine ⟨(-y, -1), ⟨⟨abs_le.1 (by rwa [abs_neg]), by norm_num⟩, Or.inr rfl⟩, ?_⟩
      exact bandMap_neg_one y

/-- The two strands of the model lie in its band. -/
theorem strands_subset_band : strands bandOver bandUnder ⊆ band := by
  rw [← image_bandSides]
  exact image_mono bandSides_subset

/-- A point of the rectangle of parameters whose image is at most at the height `bandLow` lies
outside the middle part. -/
theorem half_le_abs_of_bandMap_le {w : ℝ × ℝ} (hw : w ∈ bandRect) (h : bandMap w 2 ≤ bandLow) :
    1 / 2 ≤ |w.1| := by
  by_contra hc
  have h1 := bandLow_lt_bandUnder (not_le.1 hc)
  have h2 := bandUnder_le_bandMap_apply_two hw
  linarith

/-- Outside the middle part the parametrisation runs through the vertical walls over the two
arcs. -/
theorem bandMap_of_half_le {w : ℝ × ℝ} (hw : 1 / 2 ≤ |w.1|) :
    |bandMap w 0| = bandRho (w.2 * w.1) ∧ bandMap w 2 = bandHeight w.1 := by
  have h1 : 0 < |w.1| := by linarith
  have h2 := bandRho_pos (w.2 * w.1)
  constructor
  · rw [bandMap_apply_zero, bandRho_eq hw, abs_div, abs_mul, abs_abs, abs_of_pos h2]
    field_simp
  · rw [bandMap_apply_two, bandBump_eq_zero hw, mul_zero, add_zero]

/-- Below the height `bandLow` the band consists of the vertical walls over the two arcs, up to
the strands. -/
theorem mem_band_iff_of_le {q : E3} (hq : q 2 ≤ bandLow) :
    q ∈ band ↔ |q 1| ≤ 3 / 4 ∧ |q 0| = bandRho (q 1) ∧ 0 ≤ q 2 ∧ q 2 ≤ bandOver (q 1) := by
  constructor
  · intro hqX
    have hs := subset_band hqX
    obtain ⟨w, hw, rfl⟩ := hqX
    have h1 := half_le_abs_of_bandMap_le hw hq
    have h2 := bandMap_of_half_le h1
    refine ⟨hs.1, h2.1, hs.2.2.1, ?_⟩
    rw [h2.2, bandMap_apply_one, bandOver]
    have := bandHeight_anti (abs_mul_le_of_mem_bandRect hw)
    have := bandBump_nonneg (w.2 * w.1)
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    -- the foot of the wall
    set m : ℝ := max |q 1| (1 / 2) with hm
    have hm1 : |q 1| ≤ m := le_max_left _ _
    have hm2 : 1 / 2 ≤ m := le_max_right _ _
    have hm3 : m ≤ 3 / 4 := max_le h1 (by norm_num)
    have hZ : q 2 ≤ bandHeight m := by
      rcases le_or_gt |q 1| (1 / 2) with h5 | h5
      · rw [hm, max_eq_right h5]
        have h6 : bandHeight (5 / 8) ≤ bandHeight (1 / 2) :=
          bandHeight_anti (by rw [abs_of_pos, abs_of_pos] <;> norm_num)
        have h7 := bandHeight_nonneg (5 / 8)
        unfold bandLow at hq
        linarith
      · rw [hm, max_eq_left h5.le]
        have h6 : bandHeight |q 1| = bandHeight (q 1) := by
          rcases abs_choice (q 1) with h7 | h7 <;> rw [h7]
          exact bandHeight_neg _
        rw [h6]
        rw [bandOver, bandBump_eq_zero h5.le, add_zero] at h4
        exact h4
    have hcont : ContinuousOn bandHeight (Icc m (3 / 4)) :=
      contDiff_bandHeight.continuous.continuousOn
    have hZ0 : bandHeight (3 / 4) = 0 := bandHeight_eq_zero (by rw [abs_of_pos (by norm_num)])
    obtain ⟨u₀, hu₀, hu₀z⟩ := intermediate_value_Icc' hm3 hcont
      (show q 2 ∈ Icc (bandHeight (3 / 4)) (bandHeight m) from ⟨by rw [hZ0]; exact h3, hZ⟩)
    have hu₀pos : 0 < u₀ := by linarith [hu₀.1]
    have hu₀le : u₀ ≤ 3 / 4 := hu₀.2
    have hρ := bandRho_pos (q 1)
    have hq1 : |q 1| ≤ u₀ := hm1.trans hu₀.1
    have hb : bandBump u₀ = 0 := bandBump_eq_zero (by rw [abs_of_pos hu₀pos]; linarith [hu₀.1])
    have hr : bandRho u₀ = u₀ := by
      rw [bandRho_eq (by rw [abs_of_pos hu₀pos]; linarith [hu₀.1]), abs_of_pos hu₀pos]
    rcases lt_or_gt_of_ne (show q 0 ≠ 0 by intro h0; rw [h0, abs_zero] at h2; linarith) with h0 | h0
    · refine ⟨(-u₀, -(q 1 / u₀)), ⟨⟨neg_le_neg hu₀le, by linarith⟩, ?_⟩, ?_⟩
      · have : |q 1 / u₀| ≤ 1 := by
          rw [abs_div, abs_of_pos hu₀pos, div_le_one hu₀pos]
          exact hq1
        exact ⟨by linarith [(abs_le.1 this).2], by linarith [(abs_le.1 this).1]⟩
      · have h5 : -(q 1 / u₀) * -u₀ = q 1 := by field_simp
        refine eq_of_apply ?_ ?_ ?_
        · rw [bandMap_apply_zero]
          simp only []
          rw [h5, bandRho_neg, hr, ← h2, abs_of_neg h0]
          field_simp
        · rw [bandMap_apply_one]
          exact h5
        · rw [bandMap_apply_two]
          simp only []
          rw [bandHeight_neg, bandBump_neg, hb, mul_zero, add_zero, hu₀z]
    · refine ⟨(u₀, q 1 / u₀), ⟨⟨by linarith, hu₀le⟩, ?_⟩, ?_⟩
      · have : |q 1 / u₀| ≤ 1 := by
          rw [abs_div, abs_of_pos hu₀pos, div_le_one hu₀pos]
          exact hq1
        exact abs_le.1 this
      · have h5 : q 1 / u₀ * u₀ = q 1 := by field_simp
        refine eq_of_apply ?_ ?_ ?_
        · rw [bandMap_apply_zero]
          simp only []
          rw [h5, hr, ← h2, abs_of_pos h0]
          field_simp
        · rw [bandMap_apply_one]
          exact h5
        · rw [bandMap_apply_two]
          simp only []
          rw [hb, mul_zero, add_zero, hu₀z]

/-- The short side `u = -3/4` of the rectangle of parameters goes to the left arc, at height `0`. -/
theorem bandMap_left (t : ℝ) :
    bandMap (-(3 / 4), t) = !₂[-bandRho (t * (3 / 4)), -(t * (3 / 4)), 0] := by
  have h0 : (1 : ℝ) / 2 ≤ |3 / 4| := by rw [abs_of_pos (by norm_num)]; norm_num
  have h1 : bandRho (3 / 4) = 3 / 4 := by rw [bandRho_eq h0, abs_of_pos (by norm_num)]
  have h2 : bandHeight (3 / 4) = 0 := bandHeight_eq_zero (by rw [abs_of_pos (by norm_num)])
  have h3 : bandBump (3 / 4) = 0 := bandBump_eq_zero h0
  refine eq_of_apply ?_ ?_ ?_
  · rw [bandMap_apply_zero]
    simp only []
    rw [bandRho_neg, h1, mul_neg, bandRho_neg]
    show -(3 / 4) * bandRho (t * (3 / 4)) / (3 / 4) = -bandRho (t * (3 / 4))
    field_simp
  · simp
  · rw [bandMap_apply_two]
    simp only []
    rw [bandHeight_neg, bandBump_neg, h2, h3]
    simp

/-- The short side `u = 3/4` of the rectangle of parameters goes to the right arc, at height `0`. -/
theorem bandMap_right (t : ℝ) :
    bandMap (3 / 4, t) = !₂[bandRho (t * (3 / 4)), t * (3 / 4), 0] := by
  have h0 : (1 : ℝ) / 2 ≤ |3 / 4| := by rw [abs_of_pos (by norm_num)]; norm_num
  have h1 : bandRho (3 / 4) = 3 / 4 := by rw [bandRho_eq h0, abs_of_pos (by norm_num)]
  have h2 : bandHeight (3 / 4) = 0 := bandHeight_eq_zero (by rw [abs_of_pos (by norm_num)])
  have h3 : bandBump (3 / 4) = 0 := bandBump_eq_zero h0
  refine eq_of_apply ?_ ?_ ?_
  · rw [bandMap_apply_zero]
    simp only []
    rw [h1]
    show 3 / 4 * bandRho (t * (3 / 4)) / (3 / 4) = bandRho (t * (3 / 4))
    field_simp
  · simp
  · rw [bandMap_apply_two]
    simp only []
    rw [h2, h3]
    simp

/-- The band of the model is a disc; its boundary circle runs down the left arc, along the over
strand, down the right arc and along the under strand. -/
theorem isMarked_band : Surface.IsMarked band
    [Surface.reverseArc (liftArc (leftArc bandRho contDiff_bandRho.continuous)),
      overArc bandOver contDiff_bandOver.continuous,
      Surface.reverseArc (liftArc (rightArc bandRho contDiff_bandRho.continuous)),
      underArc bandUnder contDiff_bandUnder.continuous] 0 0 := by
  refine Surface.isMarked_image_rectangle (a := -(3 / 4)) (b := 3 / 4) (c := -1) (d := 1)
    (by norm_num) (by norm_num) contDiff_bandMap.continuous.continuousOn injOn_bandMap
    _ _ _ _ ?_ ?_ ?_ ?_
  · intro s
    rw [Surface.reverseArc_apply, bandMap_left]
    have h1 : yParam (unitInterval.symm s) = -((-1 + (s : ℝ) * (1 - -1)) * (3 / 4)) := by
      rw [yParam, unitInterval.coe_symm_eq]
      ring
    show lift !₂[-bandRho (yParam (unitInterval.symm s)), yParam (unitInterval.symm s)] 0 = _
    rw [h1, bandRho_neg]
    rfl
  · intro s
    have h1 : yParam s = -(3 / 4) + (s : ℝ) * (3 / 4 - -(3 / 4)) := by
      rw [yParam]
      ring
    rw [← h1, bandMap_one]
    rfl
  · intro s
    rw [Surface.reverseArc_apply, bandMap_right]
    have h1 : yParam (unitInterval.symm s) = (1 - (s : ℝ) * (1 - -1)) * (3 / 4) := by
      rw [yParam, unitInterval.coe_symm_eq]
      ring
    show lift !₂[bandRho (yParam (unitInterval.symm s)), yParam (unitInterval.symm s)] 0 = _
    rw [h1]
    rfl
  · intro s
    have h1 : (3 / 4 : ℝ) - (s : ℝ) * (3 / 4 - -(3 / 4)) = -yParam s := by
      rw [yParam]
      ring
    rw [h1, bandMap_neg_one]
    rfl

/-- A point of the rectangle of parameters whose image lies above the plane is not on one of
the two short sides. -/
theorem abs_lt_of_bandMap_pos {w : ℝ × ℝ} (hz : 0 < bandMap w 2) : |w.1| < 3 / 4 := by
  by_contra hc
  have h2 : 3 / 4 ≤ |w.1| := not_lt.1 hc
  rw [bandMap_apply_two, bandHeight_eq_zero h2, bandBump_eq_zero (by linarith), mul_zero,
    add_zero] at hz
  exact lt_irrefl _ hz

/-- Above the plane and off the strands the band of the model is a smooth surface. -/
theorem isSurfaceAt_band {q : E3} (hq : q ∈ band) (hz : 0 < q 2)
    (hs : q ∉ strands bandOver bandUnder) : Knot.IsSurfaceAt band q := by
  obtain ⟨w, hw, rfl⟩ := hq
  have h1 := abs_lt_of_bandMap_pos hz
  have h3 : w.2 ≠ 1 ∧ w.2 ≠ -1 := by
    rw [← image_bandSides] at hs
    exact ⟨fun h4 => hs ⟨w, ⟨hw, Or.inl h4⟩, rfl⟩, fun h4 => hs ⟨w, ⟨hw, Or.inr h4⟩, rfl⟩⟩
  refine Knot.isSurfaceAt_image_of_injOn contDiff_bandMap (isCompact_Icc.prod isCompact_Icc)
    injOn_bandMap ?_ (injective_fderiv_bandMap h1)
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  exact ⟨⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩,
    ⟨lt_of_le_of_ne hw.2.1 (Ne.symm h3.2), lt_of_le_of_ne hw.2.2 h3.1⟩⟩

/-- Above the plane the strands are the edge of the band of the model. -/
theorem isSurfaceWithEdgeAt_band {q : E3} (hq : q ∈ strands bandOver bandUnder) (hz : 0 < q 2) :
    Knot.IsSurfaceWithEdgeAt band (strands bandOver bandUnder) q := by
  rw [← image_bandSides] at hq ⊢
  obtain ⟨w, ⟨hw, ht⟩, rfl⟩ := hq
  have h1 := abs_lt_of_bandMap_pos hz
  have hK : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  rcases ht with ht | ht
  · refine Knot.isSurfaceWithEdgeAt_image_of_injOn contDiff_bandMap hK injOn_bandMap
      bandSides_subset (V := {v | |v.1| < 3 / 4 ∧ 0 < v.2}) ?_ ⟨h1, by rw [ht]; norm_num⟩
      (h := fun v => 1 - v.2) (contDiff_const.sub contDiff_snd).contDiffOn (by simp [ht]) ?_ ?_ ?_
      (injective_fderiv_bandMap h1)
    · exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)
    · have h2 : HasFDerivAt (fun v : ℝ × ℝ => 1 - v.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
        hasFDerivAt_snd.const_sub 1
      rw [h2.fderiv]
      intro h3
      have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h3
      simp at h4
    · ext v
      constructor
      · rintro ⟨hv, hvV⟩
        exact ⟨by have := hv.2.2; show (0 : ℝ) ≤ 1 - v.2; linarith, hvV⟩
      · rintro ⟨hv, hvV⟩
        have hv' : (0 : ℝ) ≤ 1 - v.2 := hv
        exact ⟨⟨⟨(abs_lt.1 hvV.1).1.le, (abs_lt.1 hvV.1).2.le⟩, ⟨by linarith [hvV.2], by linarith⟩⟩,
          hvV⟩
    · ext v
      constructor
      · rintro ⟨⟨hv, hv1 | hv1⟩, hvV⟩
        · exact ⟨by show (1 : ℝ) - v.2 = 0; rw [hv1]; ring, hvV⟩
        · have := hvV.2
          rw [hv1] at this
          norm_num at this
      · rintro ⟨hv, hvV⟩
        have hv' : (1 : ℝ) - v.2 = 0 := hv
        have hv1 : v.2 = 1 := by linarith
        exact ⟨⟨⟨⟨(abs_lt.1 hvV.1).1.le, (abs_lt.1 hvV.1).2.le⟩, ⟨by linarith, by linarith⟩⟩,
          Or.inl hv1⟩, hvV⟩
  · refine Knot.isSurfaceWithEdgeAt_image_of_injOn contDiff_bandMap hK injOn_bandMap
      bandSides_subset (V := {v | |v.1| < 3 / 4 ∧ v.2 < 0}) ?_ ⟨h1, by rw [ht]; norm_num⟩
      (h := fun v => 1 + v.2) (contDiff_const.add contDiff_snd).contDiffOn (by simp [ht]) ?_ ?_ ?_
      (injective_fderiv_bandMap h1)
    · exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_snd continuous_const)
    · have h2 : HasFDerivAt (fun v : ℝ × ℝ => 1 + v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
        hasFDerivAt_snd.const_add 1
      rw [h2.fderiv]
      intro h3
      have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h3
      simp at h4
    · ext v
      constructor
      · rintro ⟨hv, hvV⟩
        exact ⟨by have := hv.2.1; show (0 : ℝ) ≤ 1 + v.2; linarith, hvV⟩
      · rintro ⟨hv, hvV⟩
        have hv' : (0 : ℝ) ≤ 1 + v.2 := hv
        exact ⟨⟨⟨(abs_lt.1 hvV.1).1.le, (abs_lt.1 hvV.1).2.le⟩, ⟨by linarith, by linarith [hvV.2]⟩⟩,
          hvV⟩
    · ext v
      constructor
      · rintro ⟨⟨hv, hv1 | hv1⟩, hvV⟩
        · have := hvV.2
          rw [hv1] at this
          norm_num at this
        · exact ⟨by show (1 : ℝ) + v.2 = 0; rw [hv1]; ring, hvV⟩
      · rintro ⟨hv, hvV⟩
        have hv' : (1 : ℝ) + v.2 = 0 := hv
        have hv1 : v.2 = -1 := by linarith
        exact ⟨⟨⟨⟨(abs_lt.1 hvV.1).1.le, (abs_lt.1 hvV.1).2.le⟩, ⟨by linarith, by linarith⟩⟩,
          Or.inr hv1⟩, hvV⟩

/-- **The band model** given by the half-twisted band `Knot.SeifertAlgorithm.band`. -/
def bandModel : BandModel where
  ρ := bandRho
  ζo := bandOver
  ζu := bandUnder
  ε₀ := bandLow
  X := band
  contDiff_ρ := contDiff_bandRho
  ρ_eq _ := bandRho_eq
  ρ_pos := bandRho_pos
  ρ_le _ := bandRho_le
  contDiff_ζo := contDiff_bandOver
  contDiff_ζu := contDiff_bandUnder
  ζo_eq_zero _ := bandOver_eq_zero
  ζu_eq_zero _ := bandUnder_eq_zero
  ζo_pos y hy := (bandUnder_pos hy).trans_le (bandUnder_le_bandOver y)
  ζu_pos _ := bandUnder_pos
  ζu_lt_ζo := by
    have := bandBump_pos (show |(0 : ℝ)| < 1 / 2 by norm_num)
    unfold bandUnder bandOver
    linarith
  ζo_eq_ζu y hy := by rw [bandOver, bandUnder, bandBump_eq_zero hy, add_zero, sub_zero]
  ε₀_pos := bandLow_pos
  subset _ := subset_band
  low _ := mem_band_iff_of_le
  strands_subset := strands_subset_band
  isSurfaceAt _ := isSurfaceAt_band
  isSurfaceWithEdgeAt _ := isSurfaceWithEdgeAt_band
  isMarked := isMarked_band

end Knot.SeifertAlgorithm
