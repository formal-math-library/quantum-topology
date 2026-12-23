/-
Coordinates of the disc with bands in which the Liouville form is `v dy`.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.BandedCut
import Canon.Lemmas.FurtherProofs.ContactClass.BandedLiouville

/-!
# Directions and sizes

Off the middles of the bands and the centre of the disc, the disc with bands has coordinates `y`,
read modulo `2π`, and `v > 0` in which the Liouville form is `v dy`.  In the disc they are the angle
and the square of the radius.  The trajectories of the Liouville field are the lines of constant
`y`, on which `v` grows.

## Main definitions

* `FurtherProofs.ContactClass.HasDirection`: the coordinates of a point.

## Main results

* `FurtherProofs.ContactClass.HasDirection.unique`, `HasDirection.eq`: they are coordinates.
* `FurtherProofs.ContactClass.hasDerivAt_direction`: the Liouville form in these coordinates.
-/

open Set Function Filter Complex Topology FarFloer.Contact.BandedDisc ContactClass MeasureTheory
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The slope of the Liouville form across a band. -/
def spread (t : ℝ) : ℝ := 5 * saddleProfile t - t

/-- The slope is smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  (contDiff_const.mul contDiff_saddleProfile).sub contDiff_id

/-- The derivative of the slope. -/
theorem hasDerivAt_spread (t : ℝ) : HasDerivAt spread (5 * deriv saddleProfile t - 1) t :=
  (((contDiff_saddleProfile.differentiable (by simp) t).hasDerivAt).const_mul 5).sub
    (hasDerivAt_id t)

/-- Near the ends the slope is the square of the radius. -/
theorem spread_of_le {t : ℝ} (h : 1 / 2 ≤ t) : spread t = 5 - t := by
  rw [spread, saddleProfile_of_le h, mul_one]

/-- The slope is positive. -/
theorem spread_pos {t : ℝ} (h0 : 0 < t) (h5 : t < 5) : 0 < spread t := by
  rcases le_or_gt t 1 with h | h
  · have := le_saddleProfile h0.le h
    unfold spread
    linarith
  · rw [spread_of_le (by linarith)]
    linarith

/-- In the middle of a band the slope vanishes. -/
theorem spread_zero : spread 0 = 0 := by
  have := saddleProfile_neg 0
  rw [neg_zero] at this
  rw [spread, show saddleProfile 0 = 0 by linarith]
  norm_num

/-- The inverse of the slope is continuous. -/
theorem continuousOn_inv_spread : ContinuousOn (fun τ => (spread τ)⁻¹) (Ioo 0 5) :=
  contDiff_spread.continuous.continuousOn.inv₀ fun _ hτ => (spread_pos hτ.1 hτ.2).ne'

/-- The size of the Liouville form at the height `t` of a band: it grows along the Liouville field
and has the derivative `-exitSize t / spread t`. -/
def exitSize (t : ℝ) : ℝ := 9 / 2 * Real.exp (∫ τ in t..1 / 2, (spread τ)⁻¹)

/-- The size is positive. -/
theorem exitSize_pos (t : ℝ) : 0 < exitSize t := by unfold exitSize; positivity

/-- The derivative of the size. -/
theorem hasDerivAt_exitSize {t : ℝ} (h0 : 0 < t) (h5 : t < 5) :
    HasDerivAt exitSize (-exitSize t / spread t) t := by
  have hI : IntervalIntegrable (fun τ => (spread τ)⁻¹) volume t (1 / 2) :=
    (continuousOn_inv_spread.mono fun τ hτ => ⟨(lt_min h0 (by norm_num)).trans_le hτ.1,
      hτ.2.trans_lt (max_lt h5 (by norm_num))⟩).intervalIntegrable
  have := (intervalIntegral.integral_hasDerivAt_left hI
    (continuousOn_inv_spread.stronglyMeasurableAtFilter isOpen_Ioo t ⟨h0, h5⟩)
    (continuousOn_inv_spread.continuousAt (Ioo_mem_nhds h0 h5))).exp.const_mul (9 / 2)
  refine this.congr_deriv ?_
  rw [exitSize]
  ring

/-- Near the ends the size is the square of the radius. -/
theorem exitSize_of_le {t : ℝ} (h : 1 / 2 ≤ t) (h5 : t < 5) : exitSize t = 5 - t := by
  have h1 : ∫ τ in t..1 / 2, (spread τ)⁻¹ = ∫ τ in t..1 / 2, (5 - τ)⁻¹ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_ge h] at hτ
    simp only [spread_of_le hτ.1]
  rw [exitSize, h1, intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) 5,
    integral_inv_of_pos (by norm_num) (by linarith), Real.exp_log (by
      exact div_pos (by linarith) (by norm_num))]
  ring

/-- In the middle half of a band the size is at least `9 / 2`. -/
theorem le_exitSize {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) : 9 / 2 ≤ exitSize t := by
  have : 0 ≤ ∫ τ in t..1 / 2, (spread τ)⁻¹ := by
    refine intervalIntegral.integral_nonneg h fun τ hτ => inv_nonneg.2 ?_
    rcases (h0.trans hτ.1).eq_or_lt with h' | h'
    · rw [← h', spread_zero]
    · exact (spread_pos h' (by linarith [hτ.2])).le
  have := Real.one_le_exp this
  unfold exitSize
  linarith

/-- The size falls with the height. -/
theorem exitSize_strictAntiOn : StrictAntiOn exitSize (Ioo 0 5) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun t ht =>
    (hasDerivAt_exitSize ht.1 ht.2).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hasDerivAt_exitSize ht.1 ht.2).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 (exitSize_pos t)) (spread_pos ht.1 ht.2)

/-- The factor by which the angle about the middle of an end is contracted in the direction. -/
def contraction (t : ℝ) : ℝ := spread t / exitSize t

/-- The derivative of the contraction. -/
theorem hasDerivAt_contraction {t : ℝ} (h0 : 0 < t) (h5 : t < 5) :
    HasDerivAt contraction (5 * deriv saddleProfile t / exitSize t) t := by
  refine ((hasDerivAt_spread t).div (hasDerivAt_exitSize h0 h5) (exitSize_pos t).ne').congr_deriv ?_
  have := exitSize_pos t
  have := spread_pos h0 h5
  field_simp
  ring

/-- The contraction is positive. -/
theorem contraction_pos {t : ℝ} (h0 : 0 < t) (h5 : t < 5) : 0 < contraction t :=
  div_pos (spread_pos h0 h5) (exitSize_pos t)

/-- Near the ends nothing is contracted. -/
theorem contraction_of_le {t : ℝ} (h : 1 / 2 ≤ t) (h5 : t < 5) : contraction t = 1 := by
  rw [contraction, exitSize_of_le h h5, spread_of_le h, div_self (by linarith)]

/-- The contraction does not fall with the height in a band. -/
theorem monotoneOn_contraction : MonotoneOn contraction (Ioo 0 5) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t ht =>
    (hasDerivAt_contraction ht.1 ht.2).continuousAt.continuousWithinAt) (fun t ht => ?_)
    fun t ht => ?_
  · rw [interior_Ioo] at ht
    exact (hasDerivAt_contraction ht.1 ht.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo] at ht
    rw [(hasDerivAt_contraction ht.1 ht.2).deriv]
    exact div_nonneg (mul_nonneg (by norm_num) (deriv_saddleProfile_nonneg t)) (exitSize_pos t).le

/-- The contraction is at most one. -/
theorem contraction_le_one {t : ℝ} (h0 : 0 < t) (h5 : t < 5) : contraction t ≤ 1 := by
  rcases le_or_gt (1 / 2) t with h | h
  · exact (contraction_of_le h h5).le
  rw [← contraction_of_le le_rfl (by norm_num : (1 / 2 : ℝ) < 5)]
  exact monotoneOn_contraction ⟨h0, h5⟩ (by norm_num) h.le

/-- In the middle of a band all directions come together. -/
theorem contraction_zero : contraction 0 = 0 := by rw [contraction, spread_zero, zero_div]

/-- The contraction is continuous in the middle of a band. -/
theorem continuousWithinAt_contraction_zero : ContinuousWithinAt contraction (Ici 0) 0 := by
  rw [ContinuousWithinAt, contraction_zero]
  have h1 : Tendsto spread (𝓝[Ici 0] 0) (𝓝 0) := by
    have := (contDiff_spread.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
    rwa [spread_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  all_goals
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with t ht
    have hs : 0 ≤ spread t := by
      rcases (show 0 ≤ t from ht.1).eq_or_lt with h | h
      · rw [← h, spread_zero]
      · exact (spread_pos h (by linarith [show t < 1 / 2 from ht.2])).le
  · exact div_nonneg hs (exitSize_pos t).le
  · refine div_le_self hs ?_
    linarith [le_exitSize ht.1 (le_of_lt ht.2)]

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- The point `q` of the disc with bands lies in the direction `y`, where the Liouville form has the
size `v`: the numbers `y`, read modulo `2π`, and `v` are coordinates in which the Liouville form is
`v dy`. -/
def HasDirection (B : BandedPlane e Y) (q : Y) (y v : ℝ) : Prop :=
  ∃ (j : ℕ) (z : ℂ), z.im ∈ Ioo 0 5 ∧ (z.im < 1 / 2 → |z.re| < π / (2 * d)) ∧
    B.disc (endMap d j z) = q ∧ y = π * j / d + contraction z.im * z.re ∧ v = exitSize z.im

/-- Two points of ends have one image. -/
theorem endMap_eq_endMap_iff {j k : ℕ} {z w : ℂ} (hz : z.im < 5) (hw : w.im < 5) :
    endMap d j z = endMap d k w ↔
      z.im = w.im ∧ ∃ m : ℤ, π * j / d + z.re = π * k / d + w.re + m * (2 * π) := by
  constructor
  · intro h
    have him : z.im = w.im := by
      have := congrArg normSq h
      rw [normSq_endMap hz, normSq_endMap hw] at this
      linarith
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
    exact ⟨him, m, by simpa [him] using congrArg Complex.im hm⟩
  · rintro ⟨him, m, hm⟩
    refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
    rw [him, hm]
    push_cast
    ring

/-- Two angles about the middles of ends that differ by little belong to one end. -/
theorem eq_of_angle_eq {j k : ℕ} {a b : ℝ} {m : ℤ} (ha : |a| < π / (2 * d)) (hb : |b| < π / (2 * d))
    (h : π * j / d + a = π * k / d + b + m * (2 * π)) : a = b := by
  have hd : (0 : ℝ) < d := by
    by_contra! hd
    have : (d : ℝ) = 0 := le_antisymm hd (Nat.cast_nonneg d)
    rw [this, mul_zero, div_zero] at ha
    exact absurd ha (abs_nonneg a).not_gt
  set e : ℤ := (j : ℤ) - k - 2 * d * m with he
  have hπ := Real.pi_pos
  have heq : π * (e : ℝ) / d = b - a := by
    rw [he]
    push_cast
    field_simp at h ⊢
    linarith
  have h1 : |b - a| < π / d := by
    have : π / d = π / (2 * d) + π / (2 * d) := by field_simp; ring
    rw [this]
    exact (abs_sub _ _).trans_lt (add_lt_add hb ha)
  rw [← heq, abs_div, abs_mul, abs_of_pos hπ, abs_of_pos hd] at h1
  have h2 := (div_lt_div_iff_of_pos_right hd).1 h1
  have he0 : e = 0 := Int.abs_lt_one_iff.1 (by
    have : |(e : ℝ)| < 1 := by nlinarith
    exact_mod_cast this)
  rw [he0, Int.cast_zero, mul_zero, zero_div] at heq
  linarith

variable {B : BandedPlane e Y} {q q' : Y} {y y' v v' : ℝ}

/-- The direction and the size are determined by the point. -/
theorem HasDirection.unique (h : HasDirection B q y v) (h' : HasDirection B q y' v') :
    (y : Real.Angle) = y' ∧ v = v' := by
  obtain ⟨j, z, hz, hzr, hq, rfl, rfl⟩ := h
  obtain ⟨k, w, hw, hwr, hq', rfl, rfl⟩ := h'
  have h5 : ∀ {z : ℂ} {j}, z.im ∈ Ioo 0 5 → normSq (endMap d j z) < 5 := fun hz => by
    rw [normSq_endMap hz.2]
    linarith [hz.1]
  obtain ⟨him, m, hm⟩ := (endMap_eq_endMap_iff hz.2 hw.2).1
    (B.injOn_disc (h5 hz) (h5 hw) (hq.trans hq'.symm))
  refine ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, ?_⟩, by rw [him]⟩
  rw [him] at hzr ⊢
  rcases lt_or_ge w.im (1 / 2) with h | h
  · have := eq_of_angle_eq (hzr h) (hwr h) hm
    rw [this] at hm ⊢
    linarith
  · rw [contraction_of_le h hw.2]
    linarith

/-- **The direction and the size are coordinates.** -/
theorem HasDirection.eq (h : HasDirection B q y v) (h' : HasDirection B q' y' v)
    (hy : (y : Real.Angle) = y') : q = q' := by
  obtain ⟨j, z, hz, hzr, rfl, rfl, rfl⟩ := h
  obtain ⟨k, w, hw, hwr, rfl, rfl, hv⟩ := h'
  have him : z.im = w.im := exitSize_strictAntiOn.injOn hz hw hv
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hy
  refine congrArg B.disc ((endMap_eq_endMap_iff hz.2 hw.2).2 ⟨him, m, ?_⟩)
  rw [him] at hzr hm
  have hc := contraction_pos hw.1 hw.2
  rcases lt_or_ge w.im (1 / 2) with h | h
  · have hlt : ∀ {a : ℝ}, |a| < π / (2 * d) → |contraction w.im * a| < π / (2 * d) := fun ha => by
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_of_le_one_left (abs_nonneg _) (contraction_le_one hw.1 hw.2)).trans_lt ha
    have := eq_of_angle_eq (j := j) (k := k) (m := m) (hlt (hzr h)) (hlt (hwr h)) (by linarith)
    rw [this] at hm
    rw [mul_left_cancel₀ hc.ne' this]
    linarith
  · rw [contraction_of_le h hw.2] at hm
    linarith

/-- The ends are counted modulo their number. -/
theorem endMap_mod (j : ℕ) (z : ℂ) : endMap d (j % (2 * d)) z = endMap d j z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h1 : ((2 * d : ℕ) : ℝ) * (j / (2 * d) : ℕ) + (j % (2 * d) : ℕ) = j := by
    exact_mod_cast Nat.div_add_mod j (2 * d)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : π * (j % (2 * d) : ℕ) / d + z.re =
      π * j / d + z.re - (j / (2 * d) : ℕ) * (2 * π) := by
    rw [← h1]
    push_cast
    field_simp
    ring
  refine exp_eq_exp_iff_exists_int.2 ⟨-((j / (2 * d) : ℕ) : ℤ), ?_⟩
  rw [h2]
  generalize j / (2 * d) = n
  push_cast
  ring

/-- The slope of the profile of a band is even. -/
theorem deriv_saddleProfile_neg (t : ℝ) : deriv saddleProfile (-t) = deriv saddleProfile t := by
  have h : saddleProfile = fun t => -saddleProfile (-t) := funext fun t => by
    rw [saddleProfile_neg, neg_neg]
  conv_rhs => rw [h]
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- The velocity of a curve in a chart. -/
theorem mfderiv_curve {p : ℝ → Y} {φ : ℂ → Y} {c : ℝ → ℂ} {c' : ℂ} {u : ℝ} (hc : HasDerivAt c c' u)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ (c u)) (hev : ∀ᶠ r in 𝓝 u, p r = φ (c r)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p u (1 : ℝ) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ (c u) c' := by
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := p) (f := φ ∘ c) hev, mfderiv_comp u
    (hφ.contMDiffAt.mdifferentiableAt (by simp)) hc.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    hc.hasFDerivAt.hasMFDerivAt.mfderiv]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ (c u)) (one_smul ℝ c')

variable [IsManifold (𝓡 2) ∞ Y] {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The Liouville form along a curve** in terms of direction and size. -/
theorem hasDerivAt_direction (hB : B.IsLiouville lam) {p : ℝ → Y} {z : ℝ → ℂ} {z' : ℂ} {u : ℝ}
    {j : ℕ} (hz : HasDerivAt z z' u) (hp : ∀ᶠ r in 𝓝 u, p r = B.disc (endMap d j (z r)))
    (hzu : (z u).im ∈ Ioo 0 5) (hzr : (z u).im < 1 / 2 → |(z u).re| < π / (2 * d))
    (h0 : 0 ≤ B.height (p u)) :
    HasDerivAt (fun r => π * j / d + contraction (z r).im * (z r).re)
      (lam (p u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p u (1 : ℝ)] / exitSize (z u).im) u := by
  have hre : HasDerivAt (fun r => (z r).re) z'.re u := by
    exact reCLM.hasFDerivAt.comp_hasDerivAt u hz
  have him : HasDerivAt (fun r => (z r).im) z'.im u := by
    exact imCLM.hasFDerivAt.comp_hasDerivAt u hz
  have h1 := (((hasDerivAt_contraction hzu.1 hzu.2).comp u him).mul hre).const_add (π * j / d)
  refine h1.congr_deriv ?_
  have hg := exitSize_pos (z u).im
  rw [eq_div_iff hg.ne', comp_apply, contraction]
  have hpu := hp.self_of_nhds
  suffices lam (p u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p u (1 : ℝ)] =
      5 * deriv saddleProfile (z u).im * z'.im * (z u).re + spread (z u).im * z'.re by
    rw [this]
    field_simp
  rcases lt_or_ge (z u).im (1 / 2) with h | h
  · -- in a band
    have hd : 0 < d := by
      by_contra! hd
      obtain rfl : d = 0 := by omega
      have := hzr h
      simp at this
      linarith [abs_nonneg (z u).re]
    obtain ⟨⟨i, b⟩, hib⟩ := ((Fintype.bijective_iff_injective_and_card e).2
      ⟨B.injective, by simp [mul_comm]⟩).2 ⟨j % (2 * d), Nat.mod_lt _ (by omega)⟩
    have hband : ∀ᶠ r in 𝓝 u, z r ∈ band d ∧ 0 < (z r).im := by
      refine hz.continuousAt.eventually (((isOpen_band d).inter
        (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨⟨hzr h, ?_⟩, hzu.1⟩)
      rw [abs_of_pos hzu.1]
      linarith
    have hev : ∀ᶠ r in 𝓝 u, p r = B.strip i ((sideSign b : ℂ) * z r) := by
      filter_upwards [hp, hband] with r hr hb
      rw [hr, ← endMap_mod, ← B.disc_endMap (i, b) hb.1 hb.2, hib]
    have hmem : (sideSign b : ℂ) * z u ∈ band d := by
      cases b
      · simpa [sideSign] using neg_mem_band hband.self_of_nhds.1
      · simpa [sideSign] using hband.self_of_nhds.1
    have hcos : -1 / 2 < Real.cos (2 * d * ((sideSign b : ℂ) * z u).re) := by
      rw [hev.self_of_nhds, B.height_strip i _ hmem, bandProfile] at h0
      have := abs_lt.1 hmem.2
      nlinarith
    rw [mfderiv_curve (hz.const_mul (sideSign b : ℂ)) (B.isLocalDiffeomorphAt_strip i _ hmem) hev,
      hev.self_of_nhds, hB.apply_strip i _ hmem hcos]
    cases b
    · simp [sideSign, saddleProfile_neg, deriv_saddleProfile_neg, spread]
      ring
    · simp [sideSign, spread]
      ring
  · -- in the disc
    have hn : normSq (endMap d j (z u)) = 5 - (z u).im := normSq_endMap hzu.2
    have hf : HasDerivAt (fun r => endMap d j (z r)) _ u :=
      (hasFDerivAt_endMap (d := d) (j := j) hzu.2).comp_hasDerivAt u hz
    rw [mfderiv_curve hf (B.isLocalDiffeomorphAt_disc _ (by rw [hn]; linarith)) hp, hpu,
      hB.apply_disc _ (by rw [hn]; linarith), deriv_saddleProfile_of_le (h.trans (le_abs_self _)),
      spread_of_le h, ← hn, normSq_apply]
    simp
    ring

/-! ### Strands -/

/-- The coordinates of an end are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_endMap (d j : ℕ) {z : ℂ} (hz : z.im < 5) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (endMap d j) z := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ ?_ ?_
  · exact BoundarylessManifold.isInteriorPoint
  · filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz] with w hw
      using (contDiffAt_endMap hw).contMDiffAt
  · rw [mfderiv_eq_fderiv, (hasFDerivAt_endMap hz).fderiv]
    exact (LinearMap.equivOfDetNeZero _ (det_endMap_deriv_pos d j hz).ne').bijective

/-- A curve near a point in the image of a local diffeomorphism is the image of a curve. -/
theorem exists_lift {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {φ : ℂ → N} {w : ℂ}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ φ w) {p : ℝ → N} {u : ℝ}
    (hp : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ p u) (h : p u = φ w) :
    ∃ z : ℝ → ℂ, ContDiffAt ℝ ∞ z u ∧ z u = w ∧ ∀ᶠ r in 𝓝 u, p r = φ (z r) := by
  obtain ⟨Φ, hw, hΦ⟩ := hφ
  have hmem : p u ∈ Φ.target := by
    rw [h, hΦ hw]
    exact Φ.map_source hw
  refine ⟨fun r => Φ.symm (p r), ?_, ?_, ?_⟩
  · exact (((Φ.symm.contMDiffOn_toFun _ hmem).contMDiffAt
      (Φ.open_target.mem_nhds hmem)).comp u hp).contDiffAt
  · simp only [h, hΦ hw]
    exact Φ.left_inv hw
  · filter_upwards [hp.continuousAt.eventually (Φ.open_target.mem_nhds hmem)] with r hr
    exact ((hΦ (Φ.map_target hr)).trans (Φ.right_inv hr)).symm

end FurtherProofs.ContactClass
