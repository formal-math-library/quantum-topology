/-
The ends of linear problems as plain estimates.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale

/-!
# Bounds at the ends

A linear problem whose ends tend to those of operators that are invariant under scaling is close to
these operators there, whatever the scale at which they are looked at.  So its boundary condition
has a tame frame.

## Main results

* `KnotContact.DiscProblem.HasEnd.exists_near_puncture`,
  `KnotContact.DiscProblem.HasEnd.exists_near_top`: the estimates.
* `KnotContact.DiscProblem.HasEnds.exists_isTameFrame`: the frame is tame.

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (contDiffAt_scale scale scale_le)

namespace EndOperator.IsStatic

variable {C : EndOperator} {R R' : ℝ}

theorem mono (h : C.IsStatic R) (hR : R ≤ R') : C.IsStatic R' := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨h0.trans_le hR, fun s hs => (h1 s (hR.trans hs)).trans (h1 R' hR).symm,
    fun s hs => (h2 s (by linarith)).trans (h2 (-R') (by linarith)).symm,
    fun z hz hz' => h3 z hz (hR.trans hz')⟩

theorem frame_eq (h : C.IsStatic R) (h' : C.IsStatic R') : C.frame R' = C.frame R := by
  rcases le_total R R' with hR | hR
  exacts [h.2.1 R' hR, (h'.2.1 R hR).symm]

theorem frame_neg_eq (h : C.IsStatic R) (h' : C.IsStatic R') : C.frame (-R') = C.frame (-R) := by
  rcases le_total R R' with hR | hR
  exacts [h.2.2.1 (-R') (neg_le_neg hR), (h'.2.2.1 (-R) (neg_le_neg hR)).symm]

/-- The end of the term of order zero is homogeneous. -/
theorem smul_potential_eq (h : C.IsStatic R) (h' : C.IsStatic R') {u : ℂ} (hu : u ∈ upperHalf)
    (hu' : ‖u‖ = 1) : R' • C.potential (R' * u) = R • C.potential (R * u) := by
  wlog hR : R ≤ R' generalizing R R'
  · exact (this h' h (le_of_not_ge hR)).symm
  have h0 := h.1
  have h1 := h.2.2.2 (R * u) (by simpa [upperHalf] using mul_nonneg h0.le hu) (by
    rw [norm_mul, hu', mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]) (R' / R)
    ((one_le_div h0).2 hR)
  rw [← h1, smul_smul, mul_div_cancel₀ _ h0.ne', ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ h0.ne']

end EndOperator.IsStatic

namespace DiscProblem

variable {P : DiscProblem} {C : EndOperator} {x σ η : ℝ}

/-- One side of an end of a boundary condition. -/
private theorem exists_side_near {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {v : (Fin 3 → ℝ) →L[ℝ] Vec}
    {τ : ℝ} (h : IsExpDecaying σ fun w => F (x + τ * Real.exp w.re) - v) (hτ : |τ| = 1)
    (hη : 0 < η) : ∃ N, ∀ s : ℝ, 0 < τ * (s - x) → N ≤ σ * Real.log |s - x| →
      |s - x| * ‖deriv F s‖ ≤ η ∧ ‖F s - v‖ ≤ η := by
  obtain ⟨N, hN⟩ := h.exists_norm_lt hη
  obtain ⟨δ, hδ, c, N', hN'⟩ := h 1
  have h1 : Tendsto (fun t => c * Real.exp (-δ * t)) atTop (𝓝 (c * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul c
  rw [mul_zero] at h1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h1.eventually (eventually_lt_nhds hη))
  refine ⟨max N (max N' M), fun s hs hsN => ?_⟩
  simp only [max_le_iff] at hsN
  have hs0 : |s - x| = τ * (s - x) := by
    rw [← abs_of_pos hs, abs_mul, hτ, one_mul]
  have hpos : 0 < |s - x| := hs0 ▸ hs
  set u : ℂ := ((Real.log |s - x| : ℝ) : ℂ)
  have hu : u ∈ endStrip := by simp [endStrip, u, Real.pi_pos.le]
  have hu' : u.re = Real.log |s - x| := Complex.ofReal_re _
  have hsu : x + τ * Real.exp u.re = s := by
    rw [hu', Real.exp_log hpos, hs0, ← mul_assoc, ← abs_mul_abs_self τ, hτ]
    ring
  refine ⟨?_, ?_⟩
  · by_cases hd : DifferentiableAt ℝ F s
    · have h2 : HasFDerivAt (fun w : ℂ => x + τ * Real.exp w.re)
          ((τ * Real.exp u.re) • Complex.reCLM) u := by
        have := ((Complex.reCLM.hasFDerivAt (x := u)).exp.const_mul τ).const_add x
        rwa [smul_smul] at this
      have h3 : HasFDerivAt (fun w : ℂ => F (x + τ * Real.exp w.re) - v) _ u :=
        (HasFDerivAt.comp u (g := F) (hsu ▸ hd.hasFDerivAt) h2).sub_const v
      have h4 := (hN' u hu (hu' ▸ hsN.2.1)).trans_lt (hM _ (hu' ▸ hsN.2.2))
      rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_endStrip u hu),
        h3.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_endStrip u hu)] at h4
      refine le_trans (le_of_eq ?_) ((ContinuousLinearMap.le_of_opNorm_le _ h4.le 1).trans_eq
        (by rw [norm_one, mul_one]))
      rw [ContinuousLinearMap.comp_apply, smul_apply, Complex.reCLM_apply, Complex.one_re,
        smul_eq_mul, mul_one, hsu, fderiv_eq_smul_deriv, norm_smul, norm_mul, Real.norm_eq_abs τ,
        hτ, one_mul, hu', Real.exp_log hpos, Real.norm_of_nonneg hpos.le]
    · rw [deriv_zero_of_not_differentiableAt hd, norm_zero, mul_zero]
      exact hη.le
  · have := hN u hu (hu' ▸ hsN.1)
    rw [hsu] at this
    exact this.le

/-- Near an end the frame is that of the end, and its derivative is small at the scale. -/
private theorem HasEnd.exists_frame_near (h : P.HasEnd x σ C) (hη : 0 < η) :
    ∃ N, ∀ s : ℝ, s ≠ x → N ≤ σ * Real.log |s - x| → |s - x| * ‖deriv P.frame s‖ ≤ η ∧
      ∀ t, C.IsStatic (t * |s - x|) → ‖P.frame s - C.frame (t * (s - x))‖ ≤ η := by
  obtain ⟨R, hR, h1, h2, -⟩ := h
  obtain ⟨N, hN⟩ := exists_side_near (τ := 1) (by simpa only [one_mul] using h1) (by simp) hη
  obtain ⟨N', hN'⟩ := exists_side_near (τ := -1)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using h2) (by simp) hη
  refine ⟨max N N', fun s hs hsN => ?_⟩
  rw [max_le_iff] at hsN
  rcases hs.lt_or_gt with hs | hs
  · refine (hN' s (by linarith) hsN.2).imp_right fun h3 t ht => ?_
    rw [abs_of_neg (sub_neg.2 hs)] at ht
    rwa [show t * (s - x) = -(t * -(s - x)) by ring, hR.frame_neg_eq ht]
  · refine (hN s (by linarith) hsN.1).imp_right fun h3 t ht => ?_
    rw [abs_of_pos (sub_pos.2 hs)] at ht
    rwa [hR.frame_eq ht]

/-- Near an end the term of order zero is that of the end, up to a small error at the scale. -/
private theorem HasEnd.exists_potential_near (h : P.HasEnd x σ C) (hη : 0 < η) :
    ∃ N, ∀ z ∈ upperHalf, z ≠ x → N ≤ σ * Real.log ‖z - x‖ → ∀ t : ℝ, C.IsStatic (t * ‖z - x‖) →
      ‖z - x‖ * ‖P.potential z - t • C.potential (t * (z - x))‖ ≤ η := by
  obtain ⟨R, hR, -, -, h1⟩ := h
  obtain ⟨N, hN⟩ := h1.exists_norm_lt hη
  refine ⟨N, fun z hz hzx hzN t ht => ?_⟩
  have h0 : z - x ≠ 0 := sub_ne_zero.2 hzx
  have him : 0 ≤ (z - x).im := by simpa [upperHalf] using hz
  have h2 := hN (Complex.log (z - x)) ⟨by
    rw [Complex.log_im]
    exact Complex.arg_nonneg_iff.2 him, by
    rw [Complex.log_im]
    exact Complex.arg_le_pi _⟩ (by rwa [Complex.log_re])
  have hu : ‖z - x‖ * Complex.exp ((z - x).arg * Complex.I) = z - x :=
    Complex.norm_mul_exp_arg_mul_I _
  set u : ℂ := Complex.exp ((z - x).arg * Complex.I)
  have hu' : u ∈ upperHalf := by
    have h3 := congrArg Complex.im hu
    rw [Complex.im_ofReal_mul] at h3
    exact nonneg_of_mul_nonneg_right (h3 ▸ him) (norm_pos_iff.2 h0)
  have h3 := hR.smul_potential_eq ht hu' (Complex.norm_exp_ofReal_mul_I _)
  rw [Complex.ofReal_mul, mul_assoc, hu] at h3
  have h4 : (starRingEnd ℂ) (z - x) • P.potential z -
      (starRingEnd ℂ) (R * u) • C.potential (R * u) =
        (starRingEnd ℂ) (z - x) • (P.potential z - t • C.potential (t * (z - x))) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h5 := DFunLike.congr_fun h3 v
    simp only [smul_apply, sub_apply] at h5 ⊢
    rw [smul_sub]
    congr 1
    have h6 : (starRingEnd ℂ) (z - x) = (starRingEnd ℂ) u * ‖z - x‖ := by
      rw [← hu, map_mul, Complex.conj_ofReal, hu, mul_comm]
    rw [h6, map_mul, Complex.conj_ofReal, mul_comm, mul_smul, mul_smul, Complex.coe_smul,
      Complex.coe_smul, ← h5, mul_comm t, mul_smul]
  rw [Complex.exp_log h0, Complex.log_im, add_sub_cancel, h4, norm_smul, RCLike.norm_conj] at h2
  exact h2.le

/-- Near a puncture the problem is that of its end, at every scale. -/
theorem HasEnd.exists_near_puncture (h : P.HasEnd x (-1) C) (hη : 0 < η) : ∃ r > 0,
    (∀ s : ℝ, s ≠ x → |s - x| ≤ r → |s - x| * ‖deriv P.frame s‖ ≤ η ∧
      ∀ t, C.IsStatic (t * |s - x|) → ‖P.frame s - C.frame (t * (s - x))‖ ≤ η) ∧
    ∀ z ∈ upperHalf, z ≠ x → ‖z - x‖ ≤ r → ∀ t : ℝ, C.IsStatic (t * ‖z - x‖) →
      ‖z - x‖ * ‖P.potential z - t • C.potential (t * (z - x))‖ ≤ η := by
  obtain ⟨N, hN⟩ := h.exists_frame_near hη
  obtain ⟨N', hN'⟩ := h.exists_potential_near hη
  have hlog {u : ℝ} (hu : 0 < u) (h : u ≤ Real.exp (-max N N')) :
      N ≤ -1 * Real.log u ∧ N' ≤ -1 * Real.log u := by
    have h2 := Real.log_le_log hu h
    rw [Real.log_exp] at h2
    exact ⟨by linarith [le_max_left N N'], by linarith [le_max_right N N']⟩
  exact ⟨Real.exp (-max N N'), Real.exp_pos _,
    fun s hs hsr => hN s hs (hlog (abs_pos.2 (sub_ne_zero.2 hs)) hsr).1,
    fun z hz hzx hzr => hN' z hz hzx (hlog (norm_pos_iff.2 (sub_ne_zero.2 hzx)) hzr).2⟩

/-- Far out the problem is that of its end. -/
theorem HasEnd.exists_near_top (h : P.HasEnd 0 1 C) (hη : 0 < η) : ∃ R, C.IsStatic R ∧
    (∀ s : ℝ, R ≤ |s| → |s| * ‖deriv P.frame s‖ ≤ η ∧ ‖P.frame s - C.frame s‖ ≤ η) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → ‖z‖ * ‖P.potential z - C.potential z‖ ≤ η := by
  obtain ⟨N, hN⟩ := h.exists_frame_near hη
  obtain ⟨N', hN'⟩ := h.exists_potential_near hη
  obtain ⟨R, hR, -⟩ := h
  have hlog {u : ℝ} (h : max R (Real.exp (max N N')) ≤ u) :
      u ≠ 0 ∧ N ≤ 1 * Real.log u ∧ N' ≤ 1 * Real.log u ∧ C.IsStatic (1 * u) := by
    have h0 : 0 < u := hR.1.trans_le ((le_max_left _ _).trans h)
    have h1 := (Real.le_log_iff_exp_le h0).2 ((le_max_right _ _).trans h)
    exact ⟨h0.ne', by linarith [le_max_left N N'], by linarith [le_max_right N N'],
      hR.mono (by linarith [(le_max_left _ _).trans h])⟩
  refine ⟨max R (Real.exp (max N N')), hR.mono (le_max_left _ _), fun s hs => ?_,
    fun z hz hz' => ?_⟩
  · obtain ⟨h0, h1, -, h2⟩ := hlog hs
    have := hN s (abs_ne_zero.1 h0)
    simp only [sub_zero] at this
    exact (this h1).imp_right fun h3 => by simpa using h3 1 h2
  · obtain ⟨h0, -, h1, h2⟩ := hlog hz'
    have := hN' z hz
    simp only [Complex.ofReal_zero, sub_zero] at this
    simpa using this (norm_ne_zero_iff.1 h0) h1 1 h2

/-- The frame is bounded by `c`, and totally real with this bound. -/
private def IsBoundedFrame (c : ℝ) (g : (Fin 3 → ℝ) →L[ℝ] Vec) : Prop :=
  ‖g‖ ≤ c ∧ ∀ a b, ‖a‖ ≤ c * ‖g a + Complex.I • g b‖

private theorem IsBoundedFrame.mono {c c' : ℝ} {g : (Fin 3 → ℝ) →L[ℝ] Vec}
    (h : IsBoundedFrame c g) (hc : c ≤ c') : IsBoundedFrame c' g :=
  ⟨h.1.trans hc, fun a b => (h.2 a b).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

/-- Near a totally real frame all frames are uniformly totally real. -/
private theorem exists_isBoundedFrame {f : (Fin 3 → ℝ) →L[ℝ] Vec}
    (hf : LinearIndependent ℂ fun i => f (Pi.single i 1)) :
    ∃ c, ∃ η > 0, ∀ g, ‖g - f‖ ≤ η → IsBoundedFrame c g := by
  let T : (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] Vec := f.toLinearMap.coprod (Complex.I • f).toLinearMap
  have hT : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨a, b⟩ hab => ?_
    have hsum (a : Fin 3 → ℝ) : f a = ∑ i, (a i : ℂ) • f (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' a]
      simp only [map_sum, map_smul, Complex.coe_smul]
    have h1 : ∑ i, (a i + Complex.I * b i) • f (Pi.single i 1) = 0 := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← hsum]
      exact hab
    have h2 := Fintype.linearIndependent_iff.1 hf _ h1
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa using congrArg Complex.re (h2 i)
    · simpa using congrArg Complex.im (h2 i)
  obtain ⟨K, hK, hKT⟩ := T.exists_antilipschitzWith hT
  have hK' : (0 : ℝ) < K := hK
  refine ⟨max (2 * K) (‖f‖ + (4 * K : ℝ)⁻¹), (4 * K : ℝ)⁻¹, by positivity, fun g hg => ?_⟩
  suffices h : ∀ a b, ‖a‖ ≤ 2 * K * ‖g a + Complex.I • g b‖ from
    ⟨(norm_le_norm_add_norm_sub' g f).trans ((add_le_add_right hg _).trans (le_max_right _ _)),
      fun a b => (h a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  intro a b
  have h1 : ‖(a, b)‖ ≤ K * ‖f a + Complex.I • f b‖ := by
    have := hKT.le_mul_dist (a, b) 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at this
  have h2 : ‖f a + Complex.I • f b‖ ≤ ‖g a + Complex.I • g b‖ + 2 * (4 * K : ℝ)⁻¹ * ‖(a, b)‖ := by
    have h3 : f a + Complex.I • f b =
        g a + Complex.I • g b - ((g - f) a + Complex.I • (g - f) b) := by
      simp only [sub_apply, smul_sub]
      abel
    have h4 (a : Fin 3 → ℝ) : ‖(g - f) a‖ ≤ (4 * K : ℝ)⁻¹ * ‖a‖ := (g - f).le_of_opNorm_le hg a
    rw [h3]
    refine (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
    rw [norm_smul, Complex.norm_I, one_mul, mul_assoc, two_mul]
    exact add_le_add ((h4 a).trans (mul_le_mul_of_nonneg_left (norm_fst_le (a, b)) (by positivity)))
      ((h4 b).trans (mul_le_mul_of_nonneg_left (norm_snd_le (a, b)) (by positivity)))
  have h5 : K * (2 * (4 * K : ℝ)⁻¹ * ‖(a, b)‖) = ‖(a, b)‖ / 2 := by
    field_simp
    norm_num
  have h6 := norm_fst_le (a, b)
  have h7 := mul_le_mul_of_nonneg_left h2 hK'.le
  rw [mul_add, h5] at h7
  dsimp only at h6
  linarith

/-- The ends of a boundary condition over which there are problems are totally real. -/
private theorem exists_isBoundedFrame_end {R : ℝ} (hR : C.IsStatic R)
    (hC : ∃ Z : EndProblem, Z.IsOver C) :
    ∃ c, ∃ η > 0, ∀ s, C.IsStatic |s| → ∀ g, ‖g - C.frame s‖ ≤ η → IsBoundedFrame c g := by
  obtain ⟨Z, hZ⟩ := hC
  obtain ⟨R', hR', -⟩ := hZ.eq_top
  have h0 := hR.mono (le_max_left R R')
  have h1 := hZ.totallyReal (max R R')
  have h2 := hZ.totallyReal (-max R R')
  rw [hR' _ (by rw [abs_of_pos h0.1]; exact le_max_right _ _)] at h1
  rw [hR' _ (by rw [abs_neg, abs_of_pos h0.1]; exact le_max_right _ _)] at h2
  obtain ⟨c, η, hη, h⟩ := exists_isBoundedFrame h1
  obtain ⟨c', η', hη', h'⟩ := exists_isBoundedFrame h2
  refine ⟨max c c', min η η', lt_min hη hη', fun s hs g hg => ?_⟩
  rcases le_total 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0] at hs
    rw [h0.frame_eq hs] at hg
    exact (h g (hg.trans (min_le_left _ _))).mono (le_max_left _ _)
  · rw [abs_of_nonpos hs0] at hs
    rw [← neg_neg s, h0.frame_neg_eq hs] at hg
    exact (h' g (hg.trans (min_le_right _ _))).mono (le_max_right _ _)

/-- Bounds that hold near every point and far out hold everywhere. -/
private theorem exists_forall_of_locally {p : ℝ → ℝ → Prop}
    (hp : ∀ ⦃c c' s⦄, c ≤ c' → p c s → p c' s) (h : ∀ s₀, ∃ c, ∀ᶠ s in 𝓝 s₀, p c s)
    (htop : ∃ c R : ℝ, ∀ s, R ≤ |s| → p c s) : ∃ c, ∀ s, p c s := by
  obtain ⟨c, R, hc⟩ := htop
  obtain ⟨c', hc'⟩ : ∃ c', ∀ s ∈ Metric.closedBall (0 : ℝ) R, p c' s := by
    refine (isCompact_closedBall 0 R).induction_on (p := fun U => ∃ c, ∀ s ∈ U, p c s)
      ⟨0, fun _ h => h.elim⟩ (fun U V h ⟨c, hc⟩ => ⟨c, fun s hs => hc s (h hs)⟩)
      (fun U V ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨max c c', ?_⟩) fun s _ => ?_
    · rintro s (hs | hs)
      exacts [hp (le_max_left _ _) (hc s hs), hp (le_max_right _ _) (hc' s hs)]
    · obtain ⟨c, hc⟩ := h s
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hc, c, fun s hs => hs⟩
  refine ⟨max c c', fun s => ?_⟩
  rcases le_total |s| R with hs | hs
  exacts [hp (le_max_right _ _) (hc' s (by simpa using hs)), hp (le_max_left _ _) (hc s hs)]

/-- **The boundary condition** of a problem with ends has a tame frame. -/
theorem HasEnds.exists_isTameFrame {top : EndOperator} {C : Fin P.arity → EndOperator}
    (h : P.HasEnds top C) {X : Finset ℂ} (hX : P.IsMarkedBy X)
    (htop : ∃ R : EndProblem, R.IsOver top) (hC : ∀ i, ∃ Z : EndProblem, Z.IsOver (C i)) :
    ∃ A, IsTameFrame X A P.frame := by
  have hpt {s : ℝ} (hs : (s : ℂ) ∉ X) (i) : s ≠ P.puncture i := fun hi => hs ((hX.2 s).2 ⟨i, hi⟩)
  have key : ∃ c, ∀ s : ℝ, (s : ℂ) ∉ X →
      IsBoundedFrame c (P.frame s) ∧ scale X s * ‖deriv P.frame s‖ ≤ c := by
    refine exists_forall_of_locally (fun c c' s hc h hs => (h hs).imp (·.mono hc) (·.trans hc))
      (fun s₀ => ?_) ?_
    · by_cases hs₀ : (s₀ : ℂ) ∈ X
      · obtain ⟨i, rfl⟩ := (hX.2 s₀).1 hs₀
        obtain ⟨R, hR, -⟩ := h.hasEnd i
        obtain ⟨c, η, hη, hc⟩ := exists_isBoundedFrame_end hR (hC i)
        obtain ⟨r, hr, hs, -⟩ := (h.hasEnd i).exists_near_puncture hη
        refine ⟨max c η, ?_⟩
        filter_upwards [Metric.closedBall_mem_nhds (P.puncture i) hr] with s hsr hsX
        have h0 := abs_pos.2 (sub_ne_zero.2 (hpt hsX i))
        obtain ⟨h1, h2⟩ := hs s (hpt hsX i) hsr
        have h3 : R / |s - P.puncture i| * |s - P.puncture i| = R := div_mul_cancel₀ _ h0.ne'
        refine ⟨(hc _ ?_ _ (h2 _ (h3.symm ▸ hR))).mono (le_max_left _ _), le_trans ?_
          (h1.trans (le_max_right _ _))⟩
        · rwa [abs_mul, abs_of_pos (div_pos hR.1 h0), h3]
        · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have := scale_le hs₀ fun h => hpt hsX i (Complex.ofReal_injective h)
          rwa [← Complex.ofReal_sub, Complex.norm_real] at this
      · have ho : IsOpen {s : ℝ | ∀ i, s ≠ P.puncture i} := by
          convert isOpen_iInter_of_finite fun i => isOpen_ne (x := P.puncture i) using 1
          ext
          simp
        obtain ⟨c, η, hη, hc⟩ := exists_isBoundedFrame (h.totallyReal s₀ (hpt hs₀))
        have h1 : ContinuousAt P.frame s₀ :=
          h.contDiffOn_frame.continuousOn.continuousAt (ho.mem_nhds (hpt hs₀))
        have h2 : ContinuousAt (fun s : ℝ => scale X s * ‖deriv P.frame s‖) s₀ :=
          ((contDiffAt_scale hX.1.1 hs₀).continuousAt.comp
            Complex.continuous_ofReal.continuousAt).mul
            ((h.contDiffOn_frame.continuousOn_deriv_of_isOpen ho (by simp)).continuousAt
              (ho.mem_nhds (hpt hs₀))).norm
        refine ⟨max c (scale X s₀ * ‖deriv P.frame s₀‖ + 1), ?_⟩
        filter_upwards [h1.eventually_mem (Metric.closedBall_mem_nhds _ hη),
          h2.eventually_lt_const (lt_add_one _)] with s h3 h4 _
        exact ⟨(hc _ (mem_closedBall_iff_norm.1 h3)).mono (le_max_left _ _),
          h4.le.trans (le_max_right _ _)⟩
    · obtain ⟨R, hR, -⟩ := h.top
      obtain ⟨c, η, hη, hc⟩ := exists_isBoundedFrame_end hR htop
      obtain ⟨R', hR', hs, -⟩ := h.top.exists_near_top hη
      obtain ⟨a, ha⟩ := hX.1.1
      refine ⟨max c (2 * η), max R' ‖a‖, fun s hsR hsX => ?_⟩
      obtain ⟨h1, h2⟩ := hs s ((le_max_left _ _).trans hsR)
      refine ⟨(hc s (hR'.mono ((le_max_left _ _).trans hsR)) _ h2).mono (le_max_left _ _),
        le_trans ?_ (le_max_right _ _)⟩
      have h3 : scale X s ≤ 2 * |s| := (scale_le ha fun h : (s : ℂ) = a => hsX (h ▸ ha)).trans
        ((norm_sub_le _ _).trans (by
          rw [Complex.norm_real, Real.norm_eq_abs, two_mul]
          exact add_le_add_right ((le_max_right _ _).trans hsR) _))
      calc scale X s * ‖deriv P.frame s‖ ≤ 2 * |s| * ‖deriv P.frame s‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ 2 * η := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 zero_le_two
  obtain ⟨c, hc⟩ := key
  exact ⟨c, h.contDiffOn_frame.mono fun s hs i => hpt hs i, fun s hs => (hc s hs).1.1,
    fun s hs => (hc s hs).2, fun s hs => (hc s hs).1.2⟩

end DiscProblem

end KnotContact

end
