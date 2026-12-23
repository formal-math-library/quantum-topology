/-
The profile of a strand of a band sum in the plane.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Strands of a band sum

A strand leaves the horizontal line at height `0` at the abscissa `ε`, rises with an abscissa in
`(0, ε]` and joins the line at height `1 - η` at the same abscissa.  Before and after, it runs
along the two lines at unit speed in the abscissa, so it continues smoothly by them.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.strand`: the strand.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_strandWidth`: the strand is a graph over the height.
-/

open Set Function Filter
open scoped Topology ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- A function that rises with slope one near `0` and falls with slope one near `1`. -/
def strandTurn (t : ℝ) : ℝ :=
  t + (1 - 2 * t) * Real.smoothTransition (2 * t - 1 / 2)

/-- The strand of width `ε` up to the height `1 - η`. -/
def strand (ε η t : ℝ) : ℝ × ℝ :=
  (ε * (1 - strandTurn t), (1 - η) * Real.smoothTransition t)

variable {ε η t : ℝ}

/-- The smooth step grows on the unit interval. -/
theorem strictMonoOn_smoothStep : StrictMonoOn Real.smoothTransition (Icc 0 1) :=
  fun _ hx _ hy hxy => Real.smoothTransition_lt_of_lt hx.1 hy.2 hxy

/-- Strictly inside the unit interval the smooth step rises with positive slope. -/
theorem deriv_smoothTransition_pos (h0 : 0 < t) (h1 : t < 1) :
    0 < deriv Real.smoothTransition t := by
  have hg := (expNegInvGlue_hasDerivAt_of_pos (x := 1 - t) (by linarith)).comp t
    ((hasDerivAt_id' t).const_sub 1)
  have hd : HasDerivAt Real.smoothTransition _ t :=
    (expNegInvGlue_hasDerivAt_of_pos h0).div ((expNegInvGlue_hasDerivAt_of_pos h0).add hg)
      (Real.smoothTransition.pos_denom t).ne'
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos (Real.smoothTransition.pos_denom t) 2)
  have p0 := expNegInvGlue.pos_of_pos h0
  have p1 := expNegInvGlue.pos_of_pos (sub_pos.2 h1)
  have q0 : 0 < (t ^ 2)⁻¹ := inv_pos.2 (pow_pos h0 2)
  have q1 : 0 < ((1 - t) ^ 2)⁻¹ := inv_pos.2 (pow_pos (sub_pos.2 h1) 2)
  show 0 < _ * (expNegInvGlue t + expNegInvGlue (1 - t)) - expNegInvGlue t * (_ + _)
  nlinarith [mul_pos (mul_pos p0 p1) q0, mul_pos (mul_pos p0 p1) q1]

/-- The turn before a quarter. -/
theorem strandTurn_eq_self (h : t ≤ 1 / 4) : strandTurn t = t := by
  rw [strandTurn, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The turn after three quarters. -/
theorem strandTurn_eq_one_sub (h : 3 / 4 ≤ t) : strandTurn t = 1 - t := by
  rw [strandTurn, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Strictly between `0` and `1` the turn is in between. -/
theorem strandTurn_mem (h : t ∈ Ioo (0 : ℝ) 1) : strandTurn t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg (2 * t - 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * t - 1 / 2)
  rw [strandTurn]
  rcases le_total t (1 / 2) with ht | ht <;> constructor <;> nlinarith [h.1, h.2]

/-- The strand is smooth. -/
theorem contDiff_strand (ε η : ℝ) : ContDiff ℝ ∞ (strand ε η) := by
  have h : ContDiff ℝ ∞ strandTurn :=
    contDiff_id.add ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  exact (contDiff_const.mul (contDiff_const.sub h)).prodMk
    (contDiff_const.mul Real.smoothTransition.contDiff)

/-- Before its start the strand is on the lower line. -/
theorem strand_of_nonpos (h : t ≤ 0) : strand ε η t = (ε * (1 - t), 0) := by
  rw [strand, strandTurn_eq_self (by linarith), Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- After its end the strand is on the upper line. -/
theorem strand_of_one_le (h : 1 ≤ t) : strand ε η t = (ε * t, 1 - η) := by
  rw [strand, strandTurn_eq_one_sub (by linarith), Real.smoothTransition.one_of_one_le h,
    sub_sub_cancel, mul_one]

/-- On the strand the abscissa is in `(0, ε]`. -/
theorem strand_fst_mem (hε : 0 < ε) (h : t ∈ Icc (0 : ℝ) 1) :
    (strand ε η t).1 ∈ Ioc (0 : ℝ) ε := by
  rcases h.1.eq_or_lt with rfl | h0
  · simp [strand_of_nonpos le_rfl, hε]
  rcases h.2.eq_or_lt with rfl | h1
  · simp [strand_of_one_le le_rfl, hε]
  obtain ⟨ha, hb⟩ := strandTurn_mem ⟨h0, h1⟩
  constructor <;> simp only [strand] <;> nlinarith

/-- The height of the strand is in `[0, 1 - η]`. -/
theorem strand_snd_mem (hη : η < 1) (t : ℝ) : (strand ε η t).2 ∈ Icc (0 : ℝ) (1 - η) :=
  ⟨mul_nonneg (by linarith) (Real.smoothTransition.nonneg t),
    mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one t)⟩

/-- The height is positive after the start. -/
theorem strand_snd_pos (hη : η < 1) (h : 0 < t) : 0 < (strand ε η t).2 :=
  mul_pos (by linarith) (Real.smoothTransition.pos_of_pos h)

/-- The height is below the top before the end. -/
theorem strand_snd_lt (hη : η < 1) (h : t < 1) : (strand ε η t).2 < 1 - η :=
  mul_lt_of_lt_one_right (by linarith) (Real.smoothTransition.lt_one_of_lt_one h)

/-- Up to the upper end the strand is injective. -/
theorem injOn_strand (hε : 0 < ε) (hη : η < 1) : InjOn (strand ε η) (Iic 1) := by
  intro s hs t ht h
  have h2 : Real.smoothTransition s = Real.smoothTransition t :=
    mul_left_cancel₀ (by linarith : (1 - η) ≠ 0) (congrArg Prod.snd h)
  rcases le_or_gt s 0 with hs0 | hs0
  · have ht0 : t ≤ 0 := by
      rwa [Real.smoothTransition.zero_of_nonpos hs0, eq_comm,
        Real.smoothTransition.zero_iff_nonpos] at h2
    rw [strand_of_nonpos hs0, strand_of_nonpos ht0] at h
    nlinarith [mul_left_cancel₀ hε.ne' (congrArg Prod.fst h)]
  · have ht0 : 0 < t := by
      by_contra h0
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 h0)] at h2
      exact (Real.smoothTransition.pos_of_pos hs0).ne' h2
    exact strictMonoOn_smoothStep.injOn ⟨hs0.le, hs⟩ ⟨ht0.le, ht⟩ h2

/-- The strand has a velocity everywhere. -/
theorem exists_hasDerivAt_strand (hε : 0 < ε) (hη : η < 1) (t : ℝ) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ HasDerivAt (strand ε η) v t := by
  refine ⟨deriv (strand ε η) t, ?_, ((contDiff_strand ε η).differentiable (by simp) t).hasDerivAt⟩
  have hT : Differentiable ℝ fun s => (strand ε η s).1 :=
    ((contDiff_strand ε η).fst).differentiable (by simp)
  rcases le_or_gt t 0 with h0 | h0
  · have he : strand ε η =ᶠ[𝓝[≤] t] fun s => (ε * (1 - s), 0) :=
      eventually_nhdsWithin_of_forall fun s hs => strand_of_nonpos (hs.trans h0)
    have hd : HasDerivWithinAt (strand ε η) (-ε, 0) (Iic t) t := by
      refine HasDerivWithinAt.congr_of_eventuallyEq ?_ he (strand_of_nonpos h0)
      refine (((hasDerivAt_id t).const_sub 1).const_mul ε).hasDerivWithinAt.prodMk
        (hasDerivWithinAt_const t _ (0 : ℝ)) |>.congr_deriv ?_
      simp
    rw [(uniqueDiffOn_Iic t t self_mem_Iic).eq_deriv _ hd
      ((contDiff_strand ε η).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt |>.symm]
    simp [hε.ne']
  rcases le_or_gt 1 t with h1 | h1
  · have he : strand ε η =ᶠ[𝓝[≥] t] fun s => (ε * s, 1 - η) :=
      eventually_nhdsWithin_of_forall fun s hs => strand_of_one_le (h1.trans hs)
    have hd : HasDerivWithinAt (strand ε η) (ε, 0) (Ici t) t := by
      refine HasDerivWithinAt.congr_of_eventuallyEq ?_ he (strand_of_one_le h1)
      refine ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt.prodMk
        (hasDerivWithinAt_const t _ (1 - η : ℝ)) |>.congr_deriv ?_
      simp
    rw [(uniqueDiffOn_Ici t t self_mem_Ici).eq_deriv _ hd
      ((contDiff_strand ε η).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt |>.symm]
    simp [hε.ne']
  intro h
  have hd : HasDerivAt (strand ε η) (0, 0) t := by
    have := ((contDiff_strand ε η).differentiable (by simp) t).hasDerivAt
    rwa [h] at this
  have h2 := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
    |>.const_mul (1 - η)).unique
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t hd)
  rcases mul_eq_zero.1 h2 with h' | h'
  · linarith
  · exact (deriv_smoothTransition_pos h0 h1).ne' h'

/-- **The strand is a graph over the height.** -/
theorem exists_strandWidth (hε : 0 < ε) (hη : η < 1) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (1 - η)) ∧ g 0 = ε ∧ g (1 - η) = ε ∧
      (∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε) ∧
      (∀ y ∈ Ioo 0 (1 - η), DifferentiableAt ℝ g y) ∧
      ∀ X Y : ℝ, (Y ∈ Icc 0 (1 - η) ∧ X = g Y) ↔ ∃ t ∈ Icc (0 : ℝ) 1, strand ε η t = (X, Y) := by
  have hne : (1 - η) ≠ 0 := by linarith
  set f : ℝ → ℝ := fun t => (1 - η) * Real.smoothTransition t with hf
  have hfc : Continuous f := continuous_const.mul Real.smoothTransition.continuous
  have hf0 : f 0 = 0 := by simp [hf]
  have hf1 : f 1 = 1 - η := by simp [hf]
  have hinj : InjOn f (Icc 0 1) := fun a ha b hb h =>
    strictMonoOn_smoothStep.injOn ha hb (mul_left_cancel₀ hne h)
  have hsurj : SurjOn f (Icc 0 1) (Icc 0 (1 - η)) := fun y hy =>
    intermediate_value_Icc zero_le_one hfc.continuousOn (by rwa [hf0, hf1])
  set ι := invFunOn f (Icc 0 1) with hι
  have hιmem : ∀ y ∈ Icc 0 (1 - η), ι y ∈ Icc (0 : ℝ) 1 ∧ f (ι y) = y := fun y hy =>
    ⟨invFunOn_mem (hsurj hy), invFunOn_eq (hsurj hy)⟩
  have hιc : ContinuousOn ι (Icc 0 (1 - η)) := by
    refine continuousOn_iff_isClosed.2 fun A hA => ⟨f '' (A ∩ Icc 0 1),
      ((isCompact_Icc.inter_left hA).image hfc).isClosed, ?_⟩
    ext y
    refine ⟨fun h => ⟨⟨ι y, ⟨h.1, (hιmem y h.2).1⟩, (hιmem y h.2).2⟩, h.2⟩, ?_⟩
    rintro ⟨⟨t, ⟨htA, ht⟩, rfl⟩, hy⟩
    refine ⟨?_, hy⟩
    rwa [mem_preimage, hι, hinj.leftInvOn_invFunOn ht]
  refine ⟨fun y => (strand ε η (ι y)).1,
    (contDiff_strand ε η).fst.continuous.comp_continuousOn hιc, ?_, ?_,
    fun y hy => strand_fst_mem hε (hιmem y hy).1, fun y hy => ?_, fun X Y => ?_⟩
  · show (strand ε η (ι 0)).1 = ε
    rw [← hf0, hι, hinj.leftInvOn_invFunOn (left_mem_Icc.2 zero_le_one), strand_of_nonpos le_rfl]
    simp
  · show (strand ε η (ι (1 - η))).1 = ε
    rw [← hf1, hι, hinj.leftInvOn_invFunOn (right_mem_Icc.2 zero_le_one), strand_of_one_le le_rfl]
    simp
  · obtain ⟨⟨h0, h1⟩, hfy⟩ := hιmem y (Ioo_subset_Icc_self hy)
    have h0' : 0 < ι y := h0.lt_of_ne fun h => hy.1.ne (by rw [← hfy, ← h, hf0])
    have h1' : ι y < 1 := h1.lt_of_ne fun h => hy.2.ne (by rw [← hfy, h, hf1])
    have hd :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (ι y)).hasDerivAt
      |>.const_mul (1 - η))
    have hnhds : Icc 0 (1 - η) ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    have hιd : HasDerivAt ι _ y := HasDerivAt.of_local_left_inverse (hιc.continuousAt hnhds) hd
      (mul_ne_zero hne (deriv_smoothTransition_pos h0' h1').ne')
      (Filter.mem_of_superset hnhds fun z hz => (hιmem z hz).2)
    exact ((contDiff_strand ε η).fst.differentiable (by simp) _).comp y hιd.differentiableAt
  · constructor
    · rintro ⟨hY, rfl⟩
      exact ⟨ι Y, (hιmem Y hY).1, Prod.ext rfl (hιmem Y hY).2⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show ((strand ε η t).1, (strand ε η t).2) = (X, Y) from h)
      refine ⟨strand_snd_mem hη t, ?_⟩
      show _ = (strand ε η (invFunOn f (Icc 0 1) (f t))).1
      rw [hinj.leftInvOn_invFunOn ht]

end FloerTheory.BorderedUniqueness.Lower

end
