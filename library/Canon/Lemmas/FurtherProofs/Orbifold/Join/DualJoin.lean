/-
The automorphism of a bundle over a join which is dual to the product of a surface and a line.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection

/-!
# The dual automorphism over a join

A join of cylinders contains the product of a surface `S` and the punctured plane.  About a section
of imaginary units over `S` there are rotations which make a full turn across the lower half of the
plane.  They are an automorphism of the bundle over the join.  At early times it is the automorphism
dual to both copies of `S`, and it is the identity at the times after `-1 / 2`.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.exists_isBundleMap_dual`: **the automorphism**.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far fold)
open Complex (normSq)

/-- A smooth function which is at least `4`. -/
private def scale (a : ℝ) : ℝ := 4 + Real.smoothTransition (a - 4) * (a - 4)

private theorem four_le_scale (a : ℝ) : 4 ≤ scale a := by
  rcases le_total a 4 with h | h
  · simp [scale, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 h))

/-- Twice the cosine of the angle near the unit circle.  Far out it is the first coordinate in the
two planes. -/
private def phase (z : ℂ) : ℝ :=
  z.re * √(scale ((normSq z + (normSq z)⁻¹ - 2) / 4) / normSq z)

private theorem contDiffAt_phase {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ phase z := by
  have h0 : normSq z ≠ 0 := (Complex.normSq_pos.2 hz).ne'
  have h1 : ContDiffAt ℝ ∞ (fun z => normSq z) z := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).contDiffAt
  have h2 : ContDiff ℝ ∞ scale := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const))
  refine Complex.reCLM.contDiff.contDiffAt.mul (ContDiffAt.sqrt (ContDiffAt.div
    (h2.contDiffAt.comp z (((h1.add (h1.inv h0)).sub contDiffAt_const).div_const 4)) h1 h0) ?_)
  have := four_le_scale ((normSq z + (normSq z)⁻¹ - 2) / 4)
  have := Complex.normSq_pos.2 hz
  positivity

private theorem re_fold (z : ℂ) : (fold z).re = z.re * ((1 - (normSq z)⁻¹) / 2) := by
  simp [fold]
  ring

private theorem im_fold (z : ℂ) : (fold z).im = z.im * ((1 + (normSq z)⁻¹) / 2) := by
  simp [fold]
  ring

/-- Where it is small, the points lie near the imaginary axis. -/
private theorem lt_abs_im_fold {z : ℂ} (hz : z ≠ 0) (h : |phase z| ≤ 1) :
    (‖z‖ + ‖z‖⁻¹) / 4 < |(fold z).im| := by
  have h0 := norm_pos_iff.2 hz
  have h1 : 2 / ‖z‖ ≤ √(scale ((normSq z + (normSq z)⁻¹ - 2) / 4) / normSq z) := by
    rw [Complex.normSq_eq_norm_sq]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow]
    gcongr
    exact (by norm_num : (2 : ℝ) ^ 2 = 4).trans_le (four_le_scale _)
  rw [phase, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have h2 := (mul_le_mul_of_nonneg_left h1 (abs_nonneg z.re)).trans h
  rw [mul_div_assoc', div_le_one h0] at h2
  have h3 : ‖z‖ / 2 < |z.im| := by
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    have h3 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs, sq, sq]
    nlinarith [abs_nonneg z.re]
  have h4 : ‖z‖⁻¹ = ‖z‖ * (normSq z)⁻¹ := by
    rw [Complex.normSq_eq_norm_sq]
    field_simp
  have h5 : 0 < (normSq z)⁻¹ := inv_pos.2 (Complex.normSq_pos.2 hz)
  rw [im_fold, abs_mul, abs_of_pos (by positivity : 0 < (1 + (normSq z)⁻¹) / 2), h4]
  nlinarith

/-- In the lower half plane these points belong to early times. -/
private theorem im_fold_lt {z : ℂ} (hz : z ≠ 0) (hz' : z.im ≤ 0) (h : |phase z| ≤ 1) :
    z.im < 0 ∧ (fold z).im < -(1 / 2) := by
  have h0 := norm_pos_iff.2 hz
  have h1 := lt_abs_im_fold hz h
  have h2 : 2 ≤ ‖z‖ + ‖z‖⁻¹ := by
    have h2 : ‖z‖ * ‖z‖⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
    nlinarith [sq_nonneg (‖z‖ - ‖z‖⁻¹), inv_pos.2 h0]
  have h3 : 0 < (1 + (normSq z)⁻¹) / 2 := by
    have := Complex.normSq_nonneg z
    positivity
  have h4 : (fold z).im ≤ 0 := (im_fold z).trans_le (mul_nonpos_of_nonpos_of_nonneg hz' h3.le)
  rw [abs_of_nonpos h4] at h1
  refine ⟨hz'.lt_of_ne fun h5 => ?_, by linarith⟩
  rw [im_fold, h5, zero_mul] at h1
  linarith

/-- The points near the unit circle. -/
private theorem phase_eq {z : ℂ} (h : 1 / 2 < ‖z‖) (h' : ‖z‖ < 2) :
    phase z = 2 * (z.re / ‖z‖) := by
  have h0 : 0 < ‖z‖ := one_half_pos.trans h
  have h1 : (normSq z + (normSq z)⁻¹ - 2) / 4 ≤ 4 := by
    have h2 : (normSq z)⁻¹ ≤ 4 := by
      rw [Complex.normSq_eq_norm_sq]
      exact inv_le_of_inv_le₀ four_pos (by nlinarith)
    have h3 : normSq z ≤ 4 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith
    linarith
  rw [phase, scale, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h1), zero_mul, add_zero,
    Complex.normSq_eq_norm_sq, show (4 : ℝ) / ‖z‖ ^ 2 = (2 / ‖z‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

/-- The points far out. -/
private theorem phase_eq_of_far {z : ℂ} (h : 3 ≤ |(fold z).im|) :
    phase z = if 1 < ‖z‖ then (fold z).re else -(fold z).re := by
  have h0 : 0 < normSq z := Complex.normSq_pos.2 fun hz => by norm_num [hz, fold] at h
  have h1 : normSq z * (normSq z)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have h2 : 5 ≤ (normSq z + (normSq z)⁻¹ - 2) / 4 := by
    have h3 : 3 ^ 2 ≤ (fold z).im ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos three_pos])
    have h4 : z.im ^ 2 ≤ normSq z := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg z.re]
    rw [im_fold, mul_pow] at h3
    have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
    nlinarith
  have h3 : (normSq z + (normSq z)⁻¹ - 2) / 4 / normSq z = ((1 - (normSq z)⁻¹) / 2) ^ 2 := by
    field_simp
    ring
  rw [phase, scale, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel, h3,
    Real.sqrt_sq_eq_abs, re_fold]
  split_ifs with h4
  · rw [abs_of_nonneg]
    have h5 : (normSq z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith)
    linarith
  · rw [abs_of_nonpos, mul_neg]
    have h5 : 1 ≤ (normSq z)⁻¹ := (one_le_inv₀ h0).2 (by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z])
    linarith

/-- Both planes are covered. -/
private theorem exists_fold_eq {z : ℂ} (hz : 1 < |z.im|) (b : Bool) :
    ∃ w, w ≠ 0 ∧ ‖w‖ ≠ 1 ∧ decide (1 < ‖w‖) = b ∧ fold w = z := by
  obtain ⟨w, h0, rfl⟩ : ∃ w ≠ 0, fold w = z := by
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 + 1) two_pos
    have h1 : (z + v) * (v - z) = 1 := by linear_combination hv
    refine ⟨z + v, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [fold, inv_eq_of_mul_eq_one_right h1]
    ring
  have h1 : ‖w‖ ≠ 1 := fun h1 => by
    rw [im_fold, Complex.normSq_eq_norm_sq, h1] at hz
    norm_num at hz
    exact hz.not_ge ((Complex.abs_im_le_norm w).trans_eq h1)
  by_cases h2 : decide (1 < ‖w‖) = b
  · exact ⟨w, h0, h1, h2, rfl⟩
  · have h3 : ‖-w⁻¹‖ = ‖w‖⁻¹ := by rw [norm_neg, norm_inv]
    refine ⟨-w⁻¹, neg_ne_zero.2 (inv_ne_zero h0), by rwa [h3, ne_eq, inv_eq_one], ?_, ?_⟩
    · rw [h3]
      cases b
      · simpa using inv_le_one_of_one_le₀ (by simpa using h2 : 1 < ‖w‖).le
      · simpa using (one_lt_inv₀ (norm_pos_iff.2 h0)).2 (lt_of_le_of_ne (by simpa using h2) h1)
    · simp only [fold, inv_neg, inv_inv]
      ring

variable {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}

/-- The part of the join where the rotation is neither trivial nor full is closed. -/
private theorem IsJoin.isClosed_middle [T2Space Z] [CompactSpace S] (h : IsJoin u i r t) :
    IsClosed (r '' {p | toPlane p ≠ 0 ∧ p.1 ≤ 0 ∧ |phase (toPlane p)| ≤ 1}) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  set m := 4 * (|t z| + 1)
  let A : Set ℂ := Metric.closedBall 0 m \ Metric.ball 0 m⁻¹
  have hm : 0 < m := by positivity
  have hA {w : ℂ} (hw : w ∈ A) : w ≠ 0 := fun h0 => hw.2 (by simp [h0, hm])
  have hC : IsCompact (A ∩ {w | w.im ≤ 0} ∩ phase ⁻¹' Icc (-1) 1) := by
    have h1 : IsClosed (A ∩ {w | w.im ≤ 0}) := (Metric.isClosed_closedBall.sdiff
      Metric.isOpen_ball).inter (isClosed_le Complex.continuous_im continuous_const)
    refine (isCompact_closedBall (0 : ℂ) m).of_isClosed_subset
      (ContinuousOn.preimage_isClosed_of_isClosed (fun w hw =>
        (contDiffAt_phase (hA hw.1)).continuousAt.continuousWithinAt) h1 isClosed_Icc)
      fun w hw => hw.1.1.1
  have h1 : IsClosed (r '' (toPlane ⁻¹' (A ∩ {w | w.im ≤ 0} ∩ phase ⁻¹' Icc (-1) 1))) :=
    ((isCompact_preimage_toPlane hC).image_of_continuousOn (r.continuousOn.mono fun p hp =>
      h.source_right ▸ hA hp.1.1)).isClosed
  have h2 : z ∈ r '' (toPlane ⁻¹' (A ∩ {w | w.im ≤ 0} ∩ phase ⁻¹' Icc (-1) 1)) := by
    refine h1.closure_subset (mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1
      hz).and_eventually (h.continuous_time.continuousAt.eventually
        (Metric.ball_mem_nhds (t z) one_pos))).mono ?_))
    rintro _ ⟨⟨p, ⟨hp0, hp1, hp2⟩, rfl⟩, h3⟩
    rw [h.time_right p hp0, Real.dist_eq] at h3
    have h4 := lt_abs_im_fold hp0 hp2
    have h5 : |(fold (toPlane p)).im| < |t z| + 1 := by
      have h5 := abs_sub_abs_le_abs_sub (fold (toPlane p)).im (t z)
      linarith
    have h6 := norm_pos_iff.2 hp0
    have h7 := inv_pos.2 h6
    refine ⟨p, ⟨⟨⟨mem_closedBall_zero_iff.2 (by linarith), fun h8 => ?_⟩, hp1⟩,
      abs_le.1 hp2⟩, rfl⟩
    rw [mem_ball_zero_iff, ← inv_lt_inv₀ (inv_pos.2 hm) h6, inv_inv] at h8
    linarith
  obtain ⟨p, hp, rfl⟩ := h2
  exact ⟨p, ⟨hA hp.1.1, hp.1.2, abs_le.2 hp.2⟩, rfl⟩

open scoped Classical in
/-- Across the lower half of the punctured plane the rotations about the axis `ξ` make a full
turn. -/
private def joinRotor (r : OpenPartialHomeomorph (ℝ × ℝ × S) Z) (ξ : S → ℍ[ℝ]) (z : Z) : ℍ[ℝ] :=
  if z ∈ r.target ∧ (r.symm z).1 < 0 then
    rotor (Real.smoothTransition ((phase (toPlane (r.symm z)) + 1) / 2)) (ξ (r.symm z).2.2)
  else 1

variable {ξ : S → ℍ[ℝ]}

private theorem joinRotor_apply {p : ℝ × ℝ × S} (hp : p ∈ r.source) : joinRotor r ξ (r p) =
    if p.1 < 0 then rotor (Real.smoothTransition ((phase (toPlane p) + 1) / 2)) (ξ p.2.2)
    else 1 := by
  simp [joinRotor, hp]

private theorem norm_joinRotor (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) (z : Z) :
    ‖joinRotor r ξ z‖ = 1 := by
  unfold joinRotor
  split_ifs
  exacts [norm_rotor (h1 _) _, norm_one]

/-- Elsewhere the unit quaternions are real. -/
private theorem IsJoin.joinRotor_eq_or (h : IsJoin u i r t) {z : Z}
    (hz : z ∉ r '' {p | toPlane p ≠ 0 ∧ p.1 ≤ 0 ∧ |phase (toPlane p)| ≤ 1}) :
    joinRotor r ξ z = 1 ∨ joinRotor r ξ z = -1 := by
  by_cases hzr : z ∈ r.target
  · obtain ⟨p, hp, rfl⟩ := r.image_source_eq_target ▸ hzr
    rw [joinRotor_apply hp]
    split_ifs with h1
    · have h2 : 1 < |phase (toPlane p)| := lt_of_not_ge fun h2 =>
        hz ⟨p, ⟨h.source_right.le hp, h1.le, h2⟩, rfl⟩
      rcases lt_abs.1 h2 with h2 | h2
      · exact .inr (by simp [Real.smoothTransition.one_of_one_le
          (by linarith : 1 ≤ (phase (toPlane p) + 1) / 2), rotor])
      · exact .inl (by simp [Real.smoothTransition.zero_of_nonpos
          (by linarith : (phase (toPlane p) + 1) / 2 ≤ 0), rotor])
    · exact .inl rfl
  · exact .inl (if_neg fun h1 => hzr h1.1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] [OrbifoldSpace I' S] {n : ℕ} {TS : MetricFrame I' S n} {G : QuaternionBundle TS}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 1 + 1)} {F₀ : QuaternionBundle T₀}

/-- The rotations are smooth over the lower half. -/
private theorem IsJoin.isSmoothAt_joinRotor (h : IsJoin u i r t)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hξ : G.IsSmooth ξ)
    {p : ℝ × ℝ × S} (hp : toPlane p ≠ 0) (hp1 : p.1 < 0) : F₀.IsSmoothAt (joinRotor r ξ) (r p) := by
  have hps : p ∈ r.source := h.source_right.ge hp
  refine (hr.isCovered.isSmoothAt_comp_iff hps).1 ((isSmoothAt_rotor (F := G.cylinder.cylinder)
    (θ := fun p => Real.smoothTransition ((phase (toPlane p) + 1) / 2)) (η := fun p => ξ p.2.2) ?_
      (hξ.comp_snd.comp_snd.isSmoothAt p)).congr_of_eventuallyEq ?_)
  · have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) 𝓘(ℝ, ℂ) ∞
        (toPlane : ℝ × ℝ × OrbifoldSpace.Cover I' S → ℂ) (p.1, p.2.1, OrbifoldSpace.lift p.2.2) :=
      (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
        ((contMDiff_fst.comp contMDiff_snd).prodMk_space contMDiff_fst)).contMDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun z => Real.smoothTransition ((phase z + 1) / 2)) (toPlane p) :=
      Real.smoothTransition.contDiffAt.comp _ (((contDiffAt_phase hp).add
        contDiffAt_const).div_const 2)
    exact ContMDiffAt.comp (g := fun z => Real.smoothTransition ((phase z + 1) / 2))
      (f := (toPlane : ℝ × ℝ × OrbifoldSpace.Cover I' S → ℂ)) _ h3.contMDiffAt h2
  · filter_upwards [r.open_source.mem_nhds hps, continuous_fst.continuousAt.eventually_lt_const hp1]
      with q hq hq1
    exact (joinRotor_apply hq).trans (if_pos hq1)

/-- Far back the rotation is the full turn across the two collars. -/
private theorem IsJoin.joinRotor_left (h : IsJoin u i r t) (hu : IsPair u) {s : ℝ} (hs : s ≤ -far)
    (y : Y) : joinRotor r ξ (i (s, y)) = collarRotor (u false) (-ξ) y * collarRotor (u true) ξ y ∨
      joinRotor r ξ (i (s, y)) = -(collarRotor (u false) (-ξ) y * collarRotor (u true) ξ y) := by
  have hfar : 3 ≤ far := by
    have h1 := Real.add_one_le_exp (6 * Real.pi)
    have h2 := Real.two_le_pi
    rw [far]
    linarith
  have hs3 : 3 ≤ |s| := hfar.trans (by rw [abs_of_nonpos] <;> linarith)
  have hi {q : ℝ × Y} (hq : 3 ≤ |q.1|) : q ∈ i.source := by
    rw [h.source_left]
    intro h1
    linarith [h1.1]
  by_cases hy : ∃ b, y ∈ (u b).target
  · obtain ⟨b, hy⟩ := hy
    obtain ⟨⟨x, q⟩, hp, rfl⟩ := (u b).image_source_eq_target ▸ hy
    obtain ⟨w, hw0, hw1, hwb, hw⟩ := exists_fold_eq (z := ⟨x, s⟩) (by linarith) b
    have h1 : cross u (w.im, w.re, q) = (s, u b (x, q)) := by
      show tube (u (decide (1 < ‖w‖))) ((fold w).im, (fold w).re, q) = _
      rw [hwb, hw]
      rfl
    have h2 : w.im < 0 := by
      by_contra h2
      have h3 := Complex.normSq_nonneg w
      have h4 : 0 ≤ (fold w).im := im_fold w ▸ mul_nonneg (not_lt.1 h2) (by positivity)
      rw [hw] at h4
      linarith
    have h3 := phase_eq_of_far (z := w) (by rwa [hw])
    have h4 (b' : Bool) (η : S → ℍ[ℝ]) (hb : b ≠ b') : collarRotor (u b') η (u b (x, q)) = 1 := by
      refine if_neg fun h5 => hb ?_
      obtain ⟨q', -, h6⟩ := (u b').image_source_eq_target ▸ h5
      exact (hu.apply_eq_iff.1 h6.symm).1
    have h5 : joinRotor r ξ (i (s, u b (x, q))) =
        rotor (Real.smoothTransition ((phase w + 1) / 2)) (ξ q) := by
      rw [← h1, ← h.apply_right (w.im, w.re, q) hw0 hw1, joinRotor_apply (h.source_right.ge hw0)]
      exact if_pos h2
    rw [h5, h3, hw]
    cases b
    · rw [if_neg (of_decide_eq_false hwb), h4 true ξ (by simp), mul_one, collarRotor_apply hp,
        show (-x + 1) / 2 = 1 - (x + 1) / 2 by ring, Real.smoothTransition_one_sub, rotor_one_sub]
      exact .inr rfl
    · rw [if_pos (of_decide_eq_true hwb), h4 false (-ξ) (by simp), one_mul, collarRotor_apply hp]
      exact .inl rfl
  · have h1 (b : Bool) (η : S → ℍ[ℝ]) : collarRotor (u b) η y = 1 := if_neg fun h1 => hy ⟨b, h1⟩
    rw [h1, h1, mul_one]
    refine .inl (if_neg fun h2 => ?_)
    obtain ⟨p, hp, h3⟩ := r.image_source_eq_target ▸ h2.1
    have hp0 := h.source_right.le hp
    have h4 : ‖toPlane p‖ ≠ 1 := fun h4 =>
      h.compl_target.ge ⟨p, h4, h3⟩ (i.map_source (hi hs3))
    have h5 : (cross u p).1 = s := by
      have h5 := h.time_right p hp0
      rw [h3, h.time_left _ (hi hs3)] at h5
      exact h5.symm
    rw [h.apply_right p hp0 h4] at h3
    have h6 : (cross u p).2 = y := congrArg Prod.snd (i.injOn (hi (by rwa [h5])) (hi hs3) h3)
    refine hy ⟨decide (1 < ‖toPlane p‖), ?_⟩
    rw [← h6]
    exact (u _).map_source (hu.mem_source _ _)

/-- **The automorphism over a join** which is dual to the product of the surface and a line.  It
crosses the join between the two cylinders at negative times. -/
theorem IsJoin.exists_isBundleMap_dual [T2Space Z] [CompactSpace S] (h : IsJoin u i r t)
    (hu : IsPair u) (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) :
    ∃ U b, F₀.IsBundleMap F₀ (.refl Z) U 1 b ∧ (∀ z, -(1 / 2) ≤ t z → U z = .refl ℝ ℍ[ℝ]) ∧
      (∀ s ≤ -far, ∀ y q, U (i (s, y)) q =
        collarRotor (u false) (-ξ) y * collarRotor (u true) ξ y * q *
          (collarRotor (u false) (-ξ) y * collarRotor (u true) ξ y)⁻¹) ∧
      ∀ s (c : Circle), ∀ ρ ∈ Ioo (1 / 2 : ℝ) 2, ∀ q, U (r ((ρ * c : ℂ).im, (ρ * c : ℂ).re, s)) q =
        ringRotor ξ (s, c) * q * (ringRotor ξ (s, c))⁻¹ := by
  choose U hU using fun z => exists_forall_eq_mul_mul_inv (norm_joinRotor (r := r) h1 z)
  have hconj {z : Z} {v : ℍ[ℝ]} (hz : joinRotor r ξ z = v ∨ joinRotor r ξ z = -v) (q : ℍ[ℝ]) :
      U z q = v * q * v⁻¹ := by
    rw [hU]
    obtain hz | hz := hz <;> simp [hz]
  obtain ⟨b, hb⟩ := QuaternionBundle.exists_isBundleMap_of_conj (F := F₀) (U := U) fun z => by
    by_cases hz : z ∈ r '' {p | toPlane p ≠ 0 ∧ p.1 ≤ 0 ∧ |phase (toPlane p)| ≤ 1}
    · obtain ⟨p, ⟨hp0, hp1, hp2⟩, rfl⟩ := hz
      have hp := h.source_right.ge hp0
      refine ⟨joinRotor r ξ, ?_⟩
      filter_upwards [r.open_target.mem_nhds (r.map_source hp),
        (r.continuousAt_symm (r.map_source hp)).fst.eventually_lt_const (u := 0) (by
          beta_reduce
          rw [r.left_inv hp]
          exact (im_fold_lt hp0 hp1 hp2).1)] with y hy hy1
      refine ⟨?_, norm_ne_zero_iff.1 (by simp [norm_joinRotor h1]), hU y⟩
      rw [← r.right_inv hy]
      exact h.isSmoothAt_joinRotor hr hξ (h.source_right.le (r.map_target hy)) hy1
    · refine ⟨1, ?_⟩
      filter_upwards [h.isClosed_middle.isOpen_compl.mem_nhds hz] with y hy
      exact ⟨QuaternionBundle.isSmooth_one.isSmoothAt y, one_ne_zero, hconj (h.joinRotor_eq_or hy)⟩
  refine ⟨U, b, hb, fun z hz => LinearIsometryEquiv.ext fun q => ?_, fun s hs y => hconj ?_,
    fun s c ρ hρ => hconj (.inl ?_)⟩
  · refine (hconj (h.joinRotor_eq_or ?_) q).trans (by simp)
    rintro ⟨p, ⟨hp0, hp1, hp2⟩, rfl⟩
    rw [h.time_right p hp0] at hz
    exact hz.not_gt (im_fold_lt hp0 hp1 hp2).2
  · exact h.joinRotor_left hu hs y
  · have hρ0 : 0 < ρ := one_half_pos.trans hρ.1
    have h2 : toPlane ((ρ * c : ℂ).im, (ρ * c : ℂ).re, s) = ρ * c := rfl
    have h3 : ‖(ρ * c : ℂ)‖ = ρ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hρ0.le]
    have h4 : toPlane ((ρ * c : ℂ).im, (ρ * c : ℂ).re, s) ≠ 0 := norm_pos_iff.1 (h3.trans_gt hρ0)
    rw [joinRotor_apply (h.source_right.ge h4), ringRotor, h2,
      phase_eq (hρ.1.trans_eq h3.symm) (h3.trans_lt hρ.2), h3, Complex.re_ofReal_mul,
      mul_div_cancel_left₀ _ hρ0.ne', add_div, mul_div_cancel_left₀ _ two_ne_zero]
    exact if_congr ((Complex.im_ofReal_mul ρ c).symm ▸
      lt_iff_lt_of_le_iff_le (mul_nonneg_iff_of_pos_left hρ0)) rfl rfl

end FurtherProofs.Orbifold.Join
