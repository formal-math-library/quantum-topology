/-
A rotation of the first component by whole turns between the origin and the upper end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ShiftedGauge

/-!
# Whole turns between the origin and the upper end

The angle is `1 - s` above the height `1/20` and near the origin one minus the abscissa of the
coordinate there, blended below.  It is zero on the right edge and below the origin and one above
it on the left edge, so the rotation of the first component by `-n` times the angle is the identity
on the edges.  It does not see the moves of the height, which fix the points below `1/20`.  Deep in
the end at the origin and in the upper end it is the rotation by `n` turns of the abscissa there,
and it tends to the identity in the other two ends.

## Main definitions

* `FloerTheory.RectangleSigns.cornerAngle`: the angle.
* `FloerTheory.RectangleSigns.cornerRotation`: the field.

## Main results

* `FloerTheory.RectangleSigns.cornerRotation_movePoint`: it does not see moves.
* `FloerTheory.RectangleSigns.tendsto_cornerRotation_end`: the field in the ends.
* `FloerTheory.RectangleSigns.isInvertibleGauge_cornerRotation`: an invertible gauge at all heights.
-/

open Complex (equivRealProdCLM)
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The weight of the coordinate at the origin: one within `1/40` of it, zero from `1/21` on. -/
def originWeight (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((1 / 21) ^ 2 - (p.1 ^ 2 + p.2 ^ 2)) / ((1 / 21) ^ 2 - (1 / 40) ^ 2))

/-- The angle between the origin and the upper end. -/
def cornerAngle (p : ℝ × ℝ) : ℝ :=
  originWeight p * (1 - (cornerCoord p).1) +
    (1 - originWeight p) * ((1 - p.1) * Real.smoothTransition (20 * p.2 + 1 / 2))

/-- The first component rotated by `-n` turns of the angle. -/
def cornerRotation (d : ℕ) (n : ℤ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  zeroRotation d (-n) (cornerAngle p)

variable {d : ℕ} {h H : ℝ} {g : ℝ → ℝ} {p : ℝ × ℝ}

/-- The weight is one near the origin and zero away from it. -/
theorem originWeight_spec (p : ℝ × ℝ) :
    (p.1 ^ 2 + p.2 ^ 2 ≤ (1 / 40) ^ 2 → originWeight p = 1) ∧
      ((1 / 21) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → originWeight p = 0) := by
  refine ⟨fun h => Real.smoothTransition.one_of_one_le ?_,
    fun h => Real.smoothTransition.zero_of_nonpos ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

/-- Above `1/20` the angle is that of the abscissa; below `-1/20` it is zero. -/
theorem cornerAngle_far (p : ℝ × ℝ) :
    (1 / 20 ≤ p.2 → cornerAngle p = 1 - p.1) ∧ (p.2 ≤ -(1 / 20) → cornerAngle p = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [cornerAngle, (originWeight_spec p).2 (by nlinarith [sq_nonneg p.1])]
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

/-- Near the origin the angle is one minus the abscissa of the coordinate there. -/
theorem cornerAngle_near (hp : p.1 ^ 2 + p.2 ^ 2 ≤ (1 / 40) ^ 2) :
    cornerAngle p = 1 - (cornerCoord p).1 := by
  rw [cornerAngle, (originWeight_spec p).1 hp]
  ring

/-- The angle is smooth on the strip without the origin. -/
theorem contDiffOn_cornerAngle : ContDiffOn ℝ ∞ cornerAngle triangleStrip := by
  have hw : ContDiff ℝ ∞ originWeight :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div_const _)
  exact (hw.contDiffOn.mul (contDiffOn_const.sub
    (contDiff_fst.comp_contDiffOn contDiffOn_cornerCoord))).add
      ((contDiffOn_const.sub hw.contDiffOn).mul (((contDiff_const.sub contDiff_fst).mul
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_snd).add contDiff_const))).contDiffOn))

/-- The rotation is smooth there. -/
theorem contDiffOn_cornerRotation (n : ℤ) :
    ContDiffOn ℝ ∞ (cornerRotation d n) triangleStrip :=
  (TR.contDiff_endRotation _).comp_contDiffOn contDiffOn_cornerAngle

/-- On the edges the angle is zero or one. -/
theorem cornerAngle_edge (hp : p ∈ triangleStrip) (he : p.1 = 0 ∨ p.1 = 1) :
    cornerAngle p = 0 ∨ cornerAngle p = 1 := by
  obtain ⟨s, t⟩ := p
  rcases he with he | he <;> dsimp only at he <;> subst he
  · have ht : t ≠ 0 := fun e => hp.2 (by rw [e]; rfl)
    rcases le_or_gt (|t|) (1 / 40) with h | h
    · rw [cornerAngle_near (by simpa using sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h))]
      rcases lt_or_gt_of_ne ht with h' | h'
      · simp [cornerCoord_fst_lower h']
      · simp [cornerCoord_fst_upper h']
    rcases lt_or_gt_of_ne ht with h' | h'
    · rw [abs_of_neg h'] at h
      rw [cornerAngle, Real.smoothTransition.zero_of_nonpos (by dsimp only; linarith)]
      simp [cornerCoord_fst_lower h']
    · rw [abs_of_pos h'] at h
      rw [cornerAngle, Real.smoothTransition.one_of_one_le (by dsimp only; linarith)]
      simp [cornerCoord_fst_upper h']
  · refine Or.inl ?_
    rw [cornerAngle, (originWeight_spec ((1 : ℝ), t)).2
      (by dsimp only; nlinarith [sq_nonneg t])]
    ring

/-- On the edges the rotation is the identity. -/
theorem cornerRotation_edge (n : ℤ) (hp : p ∈ triangleStrip) (he : p.1 = 0 ∨ p.1 = 1) :
    cornerRotation d n p = 1 :=
  zeroRotation_edge _ (cornerAngle_edge hp he)

/-- **The rotation does not see moves of the height.** -/
theorem cornerRotation_movePoint (n : ℤ) (hg : IsHeightMove h H g) (p : ℝ × ℝ) :
    cornerRotation d n (movePoint g p) = cornerRotation d n p := by
  rcases le_or_gt p.2 (1 / 20) with ht | ht
  · rw [movePoint, hg.low _ ht]
  · have hm : StrictMono g := strictMono_of_deriv_pos fun t => hg.deriv_pos t
    have hgt : (1 : ℝ) / 20 ≤ g p.2 := ((hg.low _ le_rfl).symm.trans_lt (hm ht)).le
    rw [cornerRotation, cornerRotation, (cornerAngle_far _).1 ht.le,
      (cornerAngle_far (movePoint g p)).1 hgt]
    rfl

/-- Rotating by the complementary abscissa is rotating back. -/
theorem zeroRotation_one_sub (n : ℤ) (s : ℝ) :
    zeroRotation d (-n) (1 - s) = zeroRotation d n s := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp only [zeroRotation_apply]
  split
  · congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast
    ring
  · rfl

/-- Deep in the ends where the rotation is not that of the abscissa of the strip. -/
theorem exists_cornerRotation_eq (n : ℤ) :
    ∃ T : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Icc (0 : ℝ) 1 → w.2 < T →
      cornerRotation d n (holoMap (cornerInv 0) w) = zeroRotation d n w.1 := by
  obtain ⟨R, hR, hsmall⟩ := exists_corner_small (ε := (1 / 80 : ℝ)) (by norm_num)
  refine ⟨-(R + 1), fun w hw ht => ?_⟩
  have ht0 : w.2 < 0 := by linarith
  obtain ⟨hm, he, -⟩ := cornerInv_point hw ht0
  set P := holoMap (cornerInv 0) w
  have hs := hsmall P hm (by rw [he]; linarith)
  have h1 : |P.1| < 1 / 80 := (norm_fst_le P).trans_lt hs
  have h2 : |P.2| < 1 / 80 := (norm_snd_le P).trans_lt hs
  rw [cornerRotation, cornerAngle_near, he, zeroRotation_one_sub]
  nlinarith [abs_lt.1 h1, abs_lt.1 h2]

/-- **The rotation in the ends**: there it tends with its derivative to the rotation by the turns
`![0, n, 0, n] j`. -/
theorem tendsto_cornerRotation_end (hh : 1 / 5 ≤ h) (n : ℤ) (j : Fin 4) :
    ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ
        (fun w => cornerRotation d n (rectangleEndLine h j w)) strip w) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto (fun w => cornerRotation d n (rectangleEndLine h j w)) (rectangleEndNhds j s)
          (𝓝 (zeroRotation d (![0, n, 0, n] j) s)) ∧
        Tendsto (fderivWithin ℝ (fun w => cornerRotation d n (rectangleEndLine h j w)) strip)
          (rectangleEndNhds j s) (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (deriv (zeroRotation d (![0, n, 0, n] j)) s))) := by
  -- fields that agree deep in the end
  have hcongr : ∀ {U : Set ℝ} {Z : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : ℤ}, IsOpen U →
      U ∈ rectangleEndFilter j →
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, cornerRotation d n (rectangleEndLine h j w) = Z w) →
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ Z strip w) →
      (∀ s ∈ Icc (0 : ℝ) 1, Tendsto Z (rectangleEndNhds j s) (𝓝 (zeroRotation d c s)) ∧
        Tendsto (fderivWithin ℝ Z strip) (rectangleEndNhds j s)
          (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (zeroRotation d c) s)))) →
      c = ![0, n, 0, n] j →
      ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter j ∧
        (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ
          (fun w => cornerRotation d n (rectangleEndLine h j w)) strip w) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          Tendsto (fun w => cornerRotation d n (rectangleEndLine h j w)) (rectangleEndNhds j s)
            (𝓝 (zeroRotation d (![0, n, 0, n] j) s)) ∧
          Tendsto (fderivWithin ℝ (fun w => cornerRotation d n (rectangleEndLine h j w)) strip)
            (rectangleEndNhds j s) (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
              (deriv (zeroRotation d (![0, n, 0, n] j)) s))) :=
    fun {U Z c} hUo hU hZ hd ht hc => by
    subst hc
    have hn : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
        (fun w => cornerRotation d n (rectangleEndLine h j w)) =ᶠ[𝓝[strip] w] Z := fun w hw =>
      mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        ((hUo.preimage continuous_snd).mem_nhds hw.2))) fun u hu => hZ u ⟨hu.1.1, hu.2⟩
    refine ⟨U, hUo, hU, fun w hw => (hd w hw).congr_of_eventuallyEq (hn w hw) (hZ w hw),
      fun s hs => ?_⟩
    have hm : Icc (0 : ℝ) 1 ×ˢ U ∈ rectangleEndNhds j s := prod_mem_prod self_mem_nhdsWithin hU
    exact ⟨(ht s hs).1.congr' (eventually_of_mem hm fun w hw => (hZ w hw).symm),
      (ht s hs).2.congr' (eventually_of_mem hm fun w hw =>
        ((hn w hw).fderivWithin_eq (hZ w hw)).symm)⟩
  -- the rotation of the abscissa
  have hline : ∀ (c : ℤ) (w : ℝ × ℝ), DifferentiableWithinAt ℝ (rotationField d c) strip w :=
    fun c w => ((contDiff_rotationField d c).differentiable (by simp) w).differentiableWithinAt
  have hlim : ∀ (c : ℤ) (s : ℝ) (l : Filter ℝ), s ∈ Icc (0 : ℝ) 1 →
      Tendsto (rotationField d c) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (zeroRotation d c s)) ∧
        Tendsto (fderivWithin ℝ (rotationField d c) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l)
          (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (zeroRotation d c) s))) :=
    fun c s l hs => by
      have h1 : Tendsto (fun w : ℝ × ℝ => w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 s) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have hz := TR.contDiff_endRotation (shiftEnd (-c) (0 : Fin d → ℝ)) (n := (⊤ : ℕ∞))
      refine ⟨(hz.continuous.tendsto _).comp h1, ?_⟩
      refine (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (RealLinearMaps d)
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.tendsto _).comp
          (((hz.continuous_deriv (by simp)).tendsto _).comp h1)).congr' ?_
      filter_upwards [(prod_mem_prod self_mem_nhdsWithin univ_mem :
        Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l)] with w hw
      refine (((hz.differentiable (by simp) w.1).hasDerivAt.hasFDerivAt.comp w
        hasFDerivAt_fst).hasFDerivWithinAt.congr_fderiv ?_).fderivWithin
          (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩) |>.symm
      ext u <;> simp
  fin_cases j
  · refine hcongr (U := Iio (-(1 / 20))) (Z := rotationField d 0) isOpen_Iio
      (Iio_mem_atBot _) (fun w hw => ?_) (fun w _ => hline 0 w)
      (fun s hs => hlim 0 s _ hs) rfl
    show cornerRotation d n w = _
    rw [cornerRotation, (cornerAngle_far w).2 (mem_Iio.1 hw.2).le, rotationField]
    simp [zeroRotation_zero, zeroRotation_edge]
    rfl
  · obtain ⟨T, hT⟩ := exists_cornerRotation_eq (d := d) n
    exact hcongr (U := Iio T) (Z := rotationField d n) isOpen_Iio (Iio_mem_atBot _)
      (fun w hw => hT w hw.1 hw.2) (fun w _ => hline n w) (fun s hs => hlim n s _ hs) rfl
  · obtain ⟨U, hUo, hU, hd, ht⟩ := tendsto_rotationField_end (d := d) hh n 2
    obtain ⟨T, -, hT⟩ := exists_cornerInv_rectangle (h := h) (pos_of_fifth_le hh)
    obtain ⟨R, -, hR⟩ := exists_end_separation (h := h) (pos_of_fifth_le hh)
      (ε := (1 / 20 : ℝ)) (by norm_num)
    refine hcongr (U := U ∩ Iio (-max T R)) (hUo.inter isOpen_Iio)
      (inter_mem hU (Iio_mem_atBot _)) (fun w hw => ?_) (fun w hw => hd w ⟨hw.1, hw.2.1⟩) ht rfl
    have hw2 : w.2 < -max T R := hw.2.2
    obtain ⟨hm, he, -⟩ := (hT w.1 hw.1 w.2 (by linarith [le_max_left T R])).2
    have h20 := ((hR _ hm).2 (by rw [he]; linarith [le_max_right T R])).1
    have h2 := abs_lt.1 ((norm_snd_le _).trans_lt h20)
    show cornerRotation d n (holoMap (cornerInv h) w) = rotationField d n _
    rw [cornerRotation, (cornerAngle_far _).1 (by
      simp only [Prod.snd_add] at h2
      linarith), zeroRotation_one_sub]
    rfl
  · refine hcongr (U := Ioi (1 / 20)) (Z := rotationField d n) isOpen_Ioi
      (Ioi_mem_atTop _) (fun w hw => ?_) (fun w _ => hline n w)
      (fun s hs => hlim n s _ hs) rfl
    show cornerRotation d n w = _
    rw [cornerRotation, (cornerAngle_far w).1 (mem_Ioi.1 hw.2).le, zeroRotation_one_sub]
    rfl

/-- **The rotation is an invertible gauge** at every height. -/
theorem isInvertibleGauge_cornerRotation (hh : 1 / 5 ≤ h) (d : ℕ) (n : ℤ) :
    IsInvertibleGauge h (cornerRotation d n) := by
  have hsub : Punctured.puncturedStrip ({0, h} : Finset ℝ) ⊆ triangleStrip := fun x hx =>
    (mem_triangleStrip_of_rectangleStrip (rectangleStrip_eq h ▸ hx)).1
  have hframe : ∀ j, Punctured.HasFrameLimits (rectangleEndFilter j)
      (fun w => cornerRotation d n (rectangleEndLine h j w)) := fun j => by
    obtain ⟨U, -, hU, hd, ht⟩ := tendsto_cornerRotation_end (d := d) hh n j
    exact ⟨fun s _ => eventually_of_mem (prod_mem_prod self_mem_nhdsWithin hU)
        fun w hw => ⟨⟨hw.1, trivial⟩, hd w hw⟩,
      fun s hs => ⟨_, isUnit_zeroRotation _ _, (ht s hs).1⟩, fun s hs => ⟨_, (ht s hs).2⟩⟩
  obtain ⟨h1, h2⟩ := Punctured.isScaledGauge_of_frameLimits
    ((contDiffOn_cornerRotation n).mono hsub) (fun x _ => isUnit_zeroRotation _ _)
    (fun x hx he v => by simp [cornerRotation_edge n (hsub hx) he]) (hframe 3) (hframe 0)
    fun c hc => by
      rcases Finset.mem_insert.1 hc with rfl | hc'
      · exact hframe 1
      · obtain rfl := Finset.mem_singleton.1 hc'
        exact hframe 2
  exact ⟨h1, h2, fun x _ => isUnit_zeroRotation _ _⟩

end FloerTheory.RectangleSigns

end
