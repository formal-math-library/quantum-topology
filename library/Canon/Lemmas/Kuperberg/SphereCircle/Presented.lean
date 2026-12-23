/-
A presented framing of genus one of the product of the 2-sphere and the circle.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.SphereCircle.Chart
import Canon.Lemmas.Kuperberg.SphereCircle.FanBase

/-!
# A presented framing of the product of the 2-sphere and the circle

The frame `Kuperberg.SphereCircle.frame` is presented by the diagram of genus one with the
circles `Kuperberg.SphereCircle.lowerCircle` and `Kuperberg.SphereCircle.upperCircle`.

## Main results

* `Kuperberg.SphereCircle.isPresented`: the presentation.
* `Kuperberg.SphereCircle.eq_of_isCombingZero`: the zeros of the projection of the combing to
  the surface.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module
open Kuperberg.IsPresentedFraming (modelCombing fanInversion)
open Kuperberg.Integrals.IsFramedValue (IsPresented)

namespace Kuperberg.SphereCircle

/-- The quarter turn about the third axis, times `2 q`. -/
noncomputable def indexLin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2
    !![0, -(2 * fanQ), 0; 2 * fanQ, 0, 0; 0, 0, 2 * fanQ])

/-- The coordinates of the image. -/
theorem indexLin_apply (w : EuclideanSpace ℝ (Fin 3)) :
    indexLin w = !₂[-(2 * fanQ) * w 1, 2 * fanQ * w 0, 2 * fanQ * w 2] := by
  ext i
  fin_cases i <;>
    simp [indexLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The chart around the centres of the two fans. -/
noncomputable def indexChart : EuclideanSpace ℝ (Fin 3) → Space :=
  boxChart !₂[0, fanH, 0] indexLin

/-- The length of the image. -/
theorem norm_indexLin (w : EuclideanSpace ℝ (Fin 3)) : ‖indexLin w‖ = 2 * fanQ * ‖w‖ := by
  have hk : 0 ≤ 2 * fanQ := by norm_num [fanQ]
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [indexLin_apply, mul_pow, sq_abs]
  ring

/-- The radii of the chart lie in the band of the model combing. -/
theorem indexLin_band {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ^ 2 ≤ 3) :
    1 / 5 < ‖!₂[0, fanH, 0] + indexLin x‖ ∧ ‖!₂[0, fanH, 0] + indexLin x‖ < 5 ∧
      (‖x‖ ≤ 1 → 1 / 2 < ‖!₂[0, fanH, 0] + indexLin x‖ ∧ ‖!₂[0, fanH, 0] + indexLin x‖ < 2) := by
  have hc : ‖(!₂[0, fanH, 0] : EuclideanSpace ℝ (Fin 3))‖ = fanH := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs, fanH]
    norm_num
  have h1 := norm_add_le (!₂[0, fanH, 0] : EuclideanSpace ℝ (Fin 3)) (indexLin x)
  have h2 := norm_sub_le_norm_add (!₂[0, fanH, 0] : EuclideanSpace ℝ (Fin 3)) (indexLin x)
  rw [hc, norm_indexLin] at h1 h2
  have hx' : ‖x‖ ≤ 1733 / 1000 := by nlinarith [norm_nonneg x]
  refine ⟨?_, ?_, fun h => ⟨?_, ?_⟩⟩ <;> norm_num [fanH, fanQ] at h1 h2 ⊢ <;> linarith

/-- The conditions on the chart around the centres. -/
theorem isBox_indexLin : IsBox !₂[0, fanH, 0] indexLin (1 / 6) (2 * fanQ) := by
  refine ⟨?_, by norm_num [fanQ], rfl, fun x => by simp [indexLin_apply], fun x hx => ?_⟩
  · show 0 < LinearMap.det (Matrix.toLpLin 2 2
      !![0, -(2 * fanQ), 0; 2 * fanQ, 0, 0; 0, 0, 2 * fanQ])
    rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
    simp [Matrix.det_fin_three]
    norm_num [fanQ]
  · obtain ⟨h1, h2, -⟩ := indexLin_band hx
    exact ⟨by linarith, by linarith, by norm_num⟩

/-- In the chart the combing is the model field. -/
theorem combing_indexLin {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ^ 2 ≤ 3) :
    combing (proj (!₂[0, fanH, 0] + indexLin x)) =
      ‖indexLin (modelCombing x)‖⁻¹ • indexLin (modelCombing x) := by
  obtain ⟨h1, h2, -⟩ := indexLin_band hx
  set u := (!₂[0, fanH, 0] : EuclideanSpace ℝ (Fin 3)) + indexLin x with hu
  set R := ‖u‖ with hR
  have hR0 : 0 < R := by linarith
  set s := R⁻¹ • u with hs
  have hs1 : ‖s‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hR0)
  have hus : R • s = u := by rw [hs, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  have hc : ∀ i, R * s i = u i := fun i => by rw [← hus]; rfl
  have u0 := hc 0
  have u1 := hc 1
  have u2 := hc 2
  simp [hu, indexLin_apply] at u0 u1 u2
  have hR2 : R ^ 2 = (2 * fanQ * x 1) ^ 2 + (fanH + 2 * fanQ * x 0) ^ 2 + (2 * fanQ * x 2) ^ 2 := by
    rw [hR, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hu, indexLin_apply, mul_pow, sq_abs]
  have hφ : profilePhi R (s 0) (s 1) = -2 * x 0 := by
    have h : profilePhi R (s 0) (s 1) = modelPhi R (s 1) := by
      rw [profilePhi, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_pos h2.le]
    rw [h, modelPhi, u1]
    norm_num [fanQ]
    ring
  have hG : profileG R (s 1) = modelG R := by
    rw [profileG, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_pos h2.le]
  have hG' := modelG_eq h1.le
  have hcv : R • combVec R s = indexLin (modelCombing x) := by
    ext i
    fin_cases i <;> simp [combVec, indexLin_apply, modelCombing, hφ, hG]
    · linear_combination (-2 * x 0) * u0 + u2
    · norm_num [fanQ, fanH] at u1 hR2 hG' ⊢
      linear_combination (-2 * x 0) * u1 + (41 / 18) * hG' + (41 / 18) * hR2
    · linear_combination (-2 * x 0) * u2 - u0
  rw [← hus, combing_proj ⟨by linarith, by linarith⟩ hs1, ← hcv, norm_smul, Real.norm_eq_abs,
    abs_of_pos hR0, smul_smul]
  congr 1
  field_simp

/-- The first frame vector on the closed unit ball of the chart. -/
theorem frame_indexChart {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ frame (indexChart v) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) model indexChart v (modelCombing v) := by
  have hv2 : ‖v‖ ^ 2 ≤ 3 := by nlinarith [norm_nonneg v]
  obtain ⟨h1, -, -⟩ := indexLin_band hv2
  set u := (!₂[0, fanH, 0] : EuclideanSpace ℝ (Fin 3)) + indexLin v
  have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm : modelCombing v ≠ 0 := by
    intro h
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
    simp [modelCombing] at e0 e1 e2
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hl : 0 < ‖indexLin (modelCombing v)‖ := by
    rw [norm_indexLin]
    exact mul_pos (by norm_num [fanQ]) (norm_pos_iff.2 hm)
  refine ⟨‖u‖ * ‖indexLin (modelCombing v)‖⁻¹,
    mul_pos (norm_pos_iff.2 hu) (inv_pos.2 hl), ?_⟩
  have hχ : indexChart v = proj u := boxChart_eq hv
  have hd : (mfderiv (𝓡 3) model indexChart v (modelCombing v) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) model proj u (indexLin (modelCombing v)) := by
    refine (isBox_indexLin.mfderiv_boxChart v (modelCombing v)).trans ?_
    rw [fderiv_squash_eq hv, squash_eq_self (by nlinarith [norm_nonneg v])]
  rw [hχ]
  refine (frame_proj hu _).trans ?_
  rw [turn_single_zero, combing_indexLin hv2, smul_smul]
  exact (map_smul (mfderiv (𝓡 3) model proj u) _ (indexLin (modelCombing v))).trans
    (congrArg _ hd.symm)

/-- Far from the origin the fans leave the chart through the inversion. -/
theorem indexChart_fanInversion {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : 2 ≤ ‖v‖) :
    indexChart (!₂[0, σ / 2, 0] + fanInversion v) = proj (fanMap σ v) := by
  have hn : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    rcases hσ with rfl | rfl <;> simp
  have hT : ‖(!₂[-v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
  have hi : ‖fanInversion v‖ ≤ 1 / 2 := by
    rw [fanInversion, norm_smul, hT, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
    have : 0 < ‖v‖ := by linarith
    field_simp
    linarith
  rw [indexChart, boxChart_eq ((norm_add_le _ _).trans (by rw [hn]; linarith))]
  congr 1
  ext i
  fin_cases i <;>
    simp [indexLin_apply, fanMap, centre, flipInversion, swapNeg_apply, fanInversion]
  all_goals ring

/-- The chart avoids the circles. -/
theorem indexChart_ne_circle {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) (i : Fin 1)
    (z : Circle) : indexChart v ≠ lowerCircle i z ∧ indexChart v ≠ upperCircle i z := by
  obtain ⟨-, -, h⟩ := indexLin_band (x := v) (by nlinarith [norm_nonneg v])
  obtain ⟨h1, h2⟩ := h hv
  have key : ∀ R ρ : ℝ, 4 ≤ R → R ≤ 8 → ρ ^ 2 = 1 → indexChart v ≠ circleAt R ρ z := by
    intro R ρ hR hR8 hρ e
    rw [indexChart, boxChart_eq hv] at e
    have hn : ‖R • equator ρ z‖ = R := by
      rw [norm_smul, norm_equator hρ, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have e' := eq_of_proj_eq (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith)) e
      (by rw [hn]; linarith) (by rw [hn]; linarith)
    rw [e', hn] at h2
    linarith
  exact ⟨key 7 1 (by norm_num) (by norm_num) (by norm_num),
    key 8 (-1) (by norm_num) (by norm_num) (by norm_num)⟩

/-- The circle of radius `64 R` is the circle of radius `R`. -/
theorem circleAt_mul {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ^ 2 = 1) (z : Circle) :
    circleAt (64 * R) ρ z = circleAt R ρ z := by
  rw [circleAt, circleAt, mul_smul]
  have h0 : equator ρ z ≠ 0 := norm_pos_iff.1 (by rw [norm_equator hρ]; exact one_pos)
  simpa using proj_zpow_smul (smul_ne_zero hR.ne' h0) 1

/-- The upper circle, at the radius `1/8`. -/
theorem circleAt_eight (z : Circle) : circleAt 8 (-1) z = circleAt (1 / 8) (-1) z := by
  rw [← circleAt_mul (show (0 : ℝ) < 1 / 8 by norm_num) (by norm_num)]
  norm_num

/-- The lower circle, at the radius `7/64`. -/
theorem circleAt_seven (z : Circle) : circleAt 7 1 z = circleAt (7 / 64) 1 z := by
  rw [← circleAt_mul (show (0 : ℝ) < 7 / 64 by norm_num) (by norm_num)]
  norm_num

/-- The fan of the upper solid torus. -/
theorem isFan_upper :
    IsPresentedFraming.IsFan (I := model) frame upperBody lowerBody upperCircle 1
      (fun q => indexChart (!₂[0, 1 / 2, 0] + q)) (fan 1 (1 / 8)) := by
  have e : upperCircle = fun _ : Fin 1 => circleAt (1 / 8) (-1) := by
    funext i z
    exact circleAt_eight z
  have h := isFan_fan (σ := 1) (ρ := -1) (a := 1 / 8) (Or.inl rfl) (by norm_num)
    ⟨by norm_num, le_rfl⟩ (e := fun q => indexChart (!₂[0, 1 / 2, 0] + q))
    (fun v hv => indexChart_fanInversion (Or.inl rfl) hv) ?_
    (isFanNear_fan (Or.inl rfl) (by norm_num) ⟨by norm_num, le_rfl⟩
      fun _ => eventually_combing_ne_upper)
  · rw [e]
    simpa [upperBody, lowerBody] using h
  intro u h1 h2 h3 hc hz lam hlam
  have hR : 0 < ‖u‖ := by linarith
  have hus : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hs1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
  rw [one_smul, hus]
  refine combing_ne_upper ⟨h1, h2.trans (by norm_num)⟩ hs1
    ?_ (by rw [← hus]; exact hc) (fun hb => hz ?_) hlam
  · show 0 ≤ ‖u‖⁻¹ * u 2
    exact mul_nonneg (inv_nonneg.2 hR.le) (by linarith)
  · have he : equator (-1) 1 = (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by simp [equator]
    rw [hus, hb.2]
    rcases hb.1 with h | h <;> rw [h]
    · rw [circleAt, he]
    · rw [← circleAt_eight, circleAt, he]

/-- The fan of the lower solid torus. -/
theorem isFan_lower :
    IsPresentedFraming.IsFan (I := model) frame lowerBody upperBody lowerCircle (-1)
      (fun q => indexChart (!₂[0, -(1 / 2), 0] + q)) (fan (-1) (7 / 64)) := by
  have e : lowerCircle = fun _ : Fin 1 => circleAt (7 / 64) 1 := by
    funext i z
    exact circleAt_seven z
  have h := isFan_fan (σ := -1) (ρ := 1) (a := 7 / 64) (Or.inr rfl) (by norm_num)
    ⟨le_rfl, by norm_num⟩ (e := fun q => indexChart (!₂[0, -(1 / 2), 0] + q))
    (fun v hv => by
      rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
      exact indexChart_fanInversion (Or.inr rfl) hv) ?_
    (isFanNear_fan (Or.inr rfl) (by norm_num) ⟨le_rfl, by norm_num⟩
      fun _ => eventually_combing_ne_lower)
  · rw [e]
    simpa [upperBody, lowerBody] using h
  intro u h1 h2 h3 hc hz lam hlam
  have hR : 0 < ‖u‖ := by linarith
  have hus : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hs1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
  rw [neg_one_smul, hus]
  refine combing_ne_lower ⟨h1, h2.trans (by norm_num)⟩ hs1
    ?_ (by rw [← hus]; exact hc) (fun hb => hz ?_) hlam
  · show ‖u‖⁻¹ * u 2 ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hR.le) (by linarith)
  · have he : equator 1 1 = (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by simp [equator]
    rw [hus, hb.2]
    rcases hb.1 with h | h <;> rw [h]
    · rw [circleAt, he]
    · rw [← circleAt_seven, circleAt, he]

/-- The frame is presented by the diagram. -/
theorem isPresented :
    IsPresented orientation frame lowerBody upperBody lowerCircle upperCircle := by
  obtain ⟨hc, hi, hp, hs⟩ := isSurfaceChart_boxChart isBox_indexLin
  refine ⟨indexChart, hc, hi, hp, fun v => ?_,
    fun v hv i z => indexChart_ne_circle hv i z, fun v hv => frame_indexChart hv,
    ⟨_, isFan_upper⟩, ⟨_, isFan_lower⟩⟩
  constructor
  · show height (indexChart v) ≤ 0 ↔ v 2 ≤ 0
    rw [← sign_nonpos_iff, ← sign_nonpos_iff (a := v 2)]
    exact iff_of_eq (congrArg (· ≤ 0) (hs v))
  · show 0 ≤ height (indexChart v) ↔ 0 ≤ v 2
    rw [← sign_nonneg_iff, ← sign_nonneg_iff (a := v 2)]
    exact iff_of_eq (congrArg (0 ≤ ·) (hs v))

/-- The zeros of the projection of the combing to the surface are the two base points and the
two centres of the fans. -/
theorem eq_of_isCombingZero {p : Space} (hp : height p = 0) (hz : IsCombingZero frame height p) :
    p = lowerCircle 0 1 ∨ p = upperCircle 0 1 ∨ ∃ σ, (σ = 1 ∨ σ = -1) ∧ p = proj (centre σ) := by
  have hl : lift p 2 = 0 := by
    show radius p * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0
    rw [show (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hp, mul_zero]
  have g1 := frameGradient_height (lift_ne_zero p) hl 1
  have g2 := frameGradient_height (lift_ne_zero p) hl 2
  rw [proj_lift] at g1 g2
  rw [hz.1] at g1
  rw [hz.2] at g2
  set n := combing p with hn
  have hb : 0 < 1 - n 1 := by linarith [combing_one_lt p]
  have hsum := sum_sq_of_norm (norm_combing p)
  simp [turnMatrix, turnMatrixOf] at g1 g2
  have h2 : n 2 ^ 2 = 1 - n 1 := by
    field_simp at g2
    linarith
  have hn2 : n 2 ≠ 0 := fun h => by rw [h] at h2; linarith
  have h0 : n 0 = 0 := by
    field_simp at g1
    rcases mul_eq_zero.1 (show n 0 * n 2 = 0 by linarith) with h | h
    · exact h
    · exact absurd h hn2
  have h1 : n 1 = 0 := by
    rw [h0, h2] at hsum
    have : n 1 * (n 1 - 1) = 0 := by linear_combination hsum
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  set R := radius p
  set s := (p.1 : EuclideanSpace ℝ (Fin 3))
  have hs : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  have hR : R ∈ Icc (1 / 8 : ℝ) 8 := ⟨(radius_mem p).1.le, (radius_mem p).2⟩
  have hN : 0 < ‖combVec R s‖ := norm_pos_iff.2 (combVec_ne_zero hR hs)
  have hσ : n 2 = 1 ∨ n 2 = -1 := sq_eq_one_iff.1 (by rw [h2, h1, sub_zero])
  have hv : combVec R s = ‖combVec R s‖ • EuclideanSpace.single 2 (n 2) := by
    have e : n = EuclideanSpace.single 2 (n 2) := by
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [← e, hn, combing, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  have hpu : p = proj (R • s) := (proj_lift p).symm
  rcases combVec_plane hσ hR hs hp hN hv with ⟨hR1, hsc⟩ | ⟨-, hR8, hsb⟩ | ⟨-, hR7, hsb⟩
  · exact Or.inr (Or.inr ⟨n 2, hσ, by rw [hpu, hR1, one_smul, hsc]⟩)
  · refine Or.inr (Or.inl ?_)
    have he : equator (-1) 1 = (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by simp [equator]
    rw [hpu, hsb]
    rcases hR8 with h | h <;> rw [h]
    · show _ = circleAt 8 (-1) 1
      rw [circleAt_eight, circleAt, he]
    · show _ = circleAt 8 (-1) 1
      rw [circleAt, he]
  · refine Or.inl ?_
    rw [hpu, hR7, hsb]
    show _ = circleAt 7 1 1
    simp [circleAt, equator]

end Kuperberg.SphereCircle
