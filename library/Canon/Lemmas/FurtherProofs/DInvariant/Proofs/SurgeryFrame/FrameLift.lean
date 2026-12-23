import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Basic

/-!
# Lifting frames to spinors along homotopies

A family of frames of space that has a lift to spinors at one time has one at all times.  So a
homotopy of loops of frames does not change whether they lift to loops of spinors.

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.exists_frameSpinor`
* `FurtherProofs.DInvariant.SurgeryFrame.exists_loop_frameSpinor`
-/

open Set Function PoleDegree FloerAnalysis.SpinClass ComplexConjugate

open scoped Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

open FurtherProofs.DInvariant

/-- A frame spinor is not zero. -/
theorem IsFrameSpinor.ne_zero {v Y : ℝ × ℂ} {s : ℂ × ℂ} (h : IsFrameSpinor v Y s) : s ≠ 0 := by
  rintro rfl
  have := h.2.1
  simp [normal_eq] at this

/-- A frame spinor may be multiplied by a real factor without zeros. -/
theorem IsFrameSpinor.real_mul {v Y : ℝ × ℂ} {s : ℂ × ℂ} (h : IsFrameSpinor v Y s) {r : ℝ}
    (hr : r ≠ 0) : IsFrameSpinor v Y (r * s.1, r * s.2) := by
  refine ⟨h.1.mul r, ?_⟩
  rw [normal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h.2.2,
    mul_zero]
  exact ⟨mul_pos (by positivity) h.2.1, rfl⟩

section

variable {X : Type*} [PseudoMetricSpace X] {K : Set X}

/-- A point is moved towards the time `0`. -/
private theorem mem_Icc_mul {t q : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    t * q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 hq.1, mul_le_one₀ ht.2 hq.1 hq.2⟩

/-- A function without zeros that is positive at the time `0` has a continuous logarithm. -/
private theorem exists_log {N : ℝ × X → ℂ} (hN : ContinuousOn N (Icc 0 1 ×ˢ K))
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, N p ≠ 0) (hpos : ∀ x ∈ K, 0 < (N (0, x)).re) :
    ∃ l : ℝ × X → ℂ, ContinuousOn l (Icc 0 1 ×ˢ K) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, Complex.exp (l p) = N p := by
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_log_of_homotopy (A := ↥(Icc (0 : ℝ) 1 ×ˢ K))
    (fun p => N (p.1 * p.2.1.1, p.2.1.2))
    (hN.comp_continuous (by fun_prop) fun p => ⟨mem_Icc_mul p.1.2 p.2.2.1, p.2.2.2⟩)
    (fun p => h0 _ ⟨mem_Icc_mul p.1.2 p.2.2.1, p.2.2.2⟩) (fun p => Complex.log (N (0, p.1.2)))
    (Continuous.clog (hN.comp_continuous (by fun_prop) fun p =>
      ⟨left_mem_Icc.2 zero_le_one, p.2.2⟩) fun p => Or.inl (hpos _ p.2.2))
    fun p => by simpa using Complex.exp_log (h0 (0, p.1.2) ⟨left_mem_Icc.2 zero_le_one, p.2.2⟩)
  refine ⟨extend Subtype.val l 0, continuousOn_iff_continuous_domRestrict.2 ?_, fun p hp => ?_⟩
  · change Continuous (extend Subtype.val l 0 ∘ Subtype.val)
    rwa [extend_comp Subtype.val_injective]
  · rw [show extend Subtype.val l 0 p = l ⟨p, hp⟩ from
      Subtype.val_injective.extend_apply l 0 ⟨p, hp⟩, hexp]
    simp

/-- A lift to spinors at the time `0` extends to all times. -/
private theorem exists_spinor (hK : IsCompact K) {v : ℝ × X → ℝ × ℂ}
    (hv : ContinuousOn v (Icc 0 1 ×ˢ K)) (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, v p ≠ 0) {s₀ : X → ℂ × ℂ}
    (hs : ContinuousOn s₀ K) (hs' : ∀ x ∈ K, IsSpinor (v (0, x)) (s₀ x) ∧ s₀ x ≠ 0) :
    ∃ S : ℝ × X → ℂ × ℂ, ContinuousOn S (Icc 0 1 ×ˢ K) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, IsSpinor (v p) (S p) ∧ S p ≠ 0) ∧ ∀ x ∈ K, S (0, x) = s₀ x := by
  have hm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ K),
      ((1 - p.1) * p.2.1, p.2.2) ∈ Icc (0 : ℝ) 1 ×ˢ K := fun p hp =>
    ⟨mem_Icc_mul ⟨sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩ hp.2.1, hp.2.2⟩
  obtain ⟨S, hS, hS', hS0⟩ := exists_lift_rel (isCompact_Icc.prod hK)
    (f := fun p : ℝ × ℝ × X => v ((1 - p.1) * p.2.1, p.2.2)) (hv.comp (by fun_prop) hm)
    (fun p hp => h0 _ (hm p hp)) (s₁ := fun p => s₀ p.2)
    (hs.comp continuousOn_snd fun p hp => hp.2) fun p hp => by simpa using hs' _ hp.2
  refine ⟨S, hS, fun p hp => by simpa using hS' p hp, fun x hx => ?_⟩
  exact hS0 (0, x) ⟨left_mem_Icc.2 zero_le_one, hx⟩ fun t _ => by simp

/-- **Lifting frames.**  A lift of a family of frames to spinors at the time `0` extends to all
times. -/
theorem exists_frameSpinor (hK : IsCompact K) {v Y : ℝ × X → ℝ × ℂ}
    (hv : ContinuousOn v (Icc 0 1 ×ˢ K)) (hY : ContinuousOn Y (Icc 0 1 ×ˢ K))
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, v p ≠ 0 ∧ ∀ r : ℝ, Y p ≠ r • v p)
    {s₀ : X → ℂ × ℂ} (hs₀ : ContinuousOn s₀ K)
    (hs₀' : ∀ x ∈ K, IsFrameSpinor (v (0, x)) (Y (0, x)) (s₀ x)) :
    ∃ s : ℝ × X → ℂ × ℂ, ContinuousOn s (Icc 0 1 ×ˢ K) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, IsFrameSpinor (v p) (Y p) (s p)) ∧ ∀ x ∈ K, s (0, x) = s₀ x := by
  obtain ⟨S, hS, hS', hS0⟩ := exists_spinor hK hv (fun p hp => (h p hp).1) hs₀ fun x hx =>
    ⟨(hs₀' x hx).1, (hs₀' x hx).ne_zero⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ × X → ℂ, ∀ p, N p = normal (S p) (Y p) := ⟨_, fun _ => rfl⟩
  have hNc : ContinuousOn N (Icc 0 1 ×ˢ K) :=
    (continuous_normal.comp_continuousOn (hS.prodMk hY)).congr fun p _ => hN p
  have hpos : ∀ x ∈ K, 0 < (N (0, x)).re ∧ (N (0, x)).im = 0 := fun x hx => by
    rw [hN, hS0 x hx]
    exact (hs₀' x hx).2
  have hN0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, N p ≠ 0 := fun p hp => by
    rw [hN]
    exact normal_ne_zero (h p hp).1 (hS' p hp).1 (hS' p hp).2 (h p hp).2
  obtain ⟨l, hl, hexp⟩ := exists_log hNc hN0 fun x hx => (hpos x hx).1
  have hm : ContinuousOn (fun p : ℝ × X => Complex.exp ((l (0, p.2) - l p) / 2)) (Icc 0 1 ×ˢ K) :=
    (((hl.comp (f := fun p : ℝ × X => ((0 : ℝ), p.2)) (by fun_prop) fun p hp =>
      ⟨left_mem_Icc.2 zero_le_one, hp.2⟩).sub hl).div_const 2).cexp
  refine ⟨fun p => (Complex.exp ((l (0, p.2) - l p) / 2) * (S p).1,
    Complex.exp ((l (0, p.2) - l p) / 2) * (S p).2), (hm.mul hS.fst).prodMk (hm.mul hS.snd),
    fun p hp => ⟨(hS' p hp).1.mul _, ?_⟩, fun x hx => by simp [hS0 x hx]⟩
  have h0 : ((0 : ℝ), p.2) ∈ Icc (0 : ℝ) 1 ×ˢ K := ⟨left_mem_Icc.2 zero_le_one, hp.2⟩
  rw [normal_mul, ← hN, ← hexp p hp, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, sub_add_cancel, hexp _ h0]
  exact hpos _ hp.2

end

/-- Two spinors of one frame differ by a real factor without zeros. -/
private theorem spinorFactor_real {v Y : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0)
    (h : IsFrameSpinor v Y s) (h' : IsFrameSpinor v Y s') :
    (EulerVect.spinorFactor s s').im = 0 ∧ (EulerVect.spinorFactor s s').re ≠ 0 := by
  have e := EulerVect.eq_spinorFactor hv h.1 h.ne_zero h'.1
  obtain ⟨c, hc⟩ : ∃ c, c = EulerVect.spinorFactor s s' := ⟨_, rfl⟩
  rw [← hc] at e ⊢
  have h1 : normal s' Y = c ^ 2 * normal s Y := by rw [e, normal_mul]
  have hr := congrArg Complex.re h1
  have hi := congrArg Complex.im h1
  simp only [Complex.mul_re, Complex.mul_im, h.2.2, h'.2.2, mul_zero, sub_zero, zero_add, pow_two]
    at hr hi
  have h2 : 0 < c.re * c.re - c.im * c.im := (mul_pos_iff_of_pos_right h.2.1).1 (hr ▸ h'.2.1)
  have h3 : c.re * c.im + c.im * c.re = 0 := (mul_eq_zero.1 hi.symm).resolve_right h.2.1.ne'
  have h4 : c.re ≠ 0 := fun h0 => by nlinarith [mul_self_nonneg c.im]
  exact ⟨(mul_eq_zero.1 (by linarith : c.re * c.im = 0)).resolve_left h4, h4⟩

/-- **Loops of frames.**  Whether a loop of frames lifts to a loop of spinors does not change along
a homotopy. -/
theorem exists_loop_frameSpinor {v Y : ℝ × ℝ → ℝ × ℂ} (hv : ContinuousOn v (Icc 0 1 ×ˢ Icc 0 1))
    (hY : ContinuousOn Y (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, v p ≠ 0 ∧ ∀ r : ℝ, Y p ≠ r • v p)
    (hloop : ∀ t ∈ Icc (0 : ℝ) 1, v (t, 1) = v (t, 0) ∧ Y (t, 1) = Y (t, 0)) {s₀ : ℝ → ℂ × ℂ}
    (hs₀ : ContinuousOn s₀ (Icc 0 1)) (h1 : s₀ 1 = s₀ 0)
    (hs₀' : ∀ u ∈ Icc (0 : ℝ) 1, IsFrameSpinor (v (0, u)) (Y (0, u)) (s₀ u)) :
    ∃ s₁ : ℝ → ℂ × ℂ, ContinuousOn s₁ (Icc 0 1) ∧ s₁ 1 = s₁ 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsFrameSpinor (v (1, u)) (Y (1, u)) (s₁ u) := by
  obtain ⟨s, hs, hs', h0⟩ := exists_frameSpinor isCompact_Icc hv hY h hs₀ hs₀'
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, ∀ t, c t = EulerVect.spinorFactor (s (t, 0)) (s (t, 1)) :=
    ⟨_, fun _ => rfl⟩
  have hcr : ∀ t ∈ Icc (0 : ℝ) 1, (c t).im = 0 ∧ (c t).re ≠ 0 := fun t ht => by
    have h2 := hs' (t, 1) ⟨ht, m1⟩
    rw [(hloop t ht).1, (hloop t ht).2] at h2
    rw [hc]
    exact spinorFactor_real (h (t, 0) ⟨ht, m0⟩).1 (hs' (t, 0) ⟨ht, m0⟩) h2
  have hcc : ContinuousOn (fun t => (c t).re) (Icc 0 1) := by
    simp only [hc]
    exact Complex.continuous_re.comp_continuousOn (EulerVect.continuousOn_spinorFactor
      (hs.comp (by fun_prop) fun t ht => ⟨ht, m0⟩) (hs.comp (by fun_prop) fun t ht => ⟨ht, m1⟩)
      fun t ht => (hs' (t, 0) ⟨ht, m0⟩).ne_zero)
  have hc0 : c 0 = 1 := by
    rw [hc, h0 1 m1, h1, ← h0 0 m0]
    simpa using EulerVect.spinorFactor_mul (hs' (0, 0) ⟨m0, m0⟩).ne_zero 1
  have hc1 : 0 < (c 1).re := by
    by_contra! hneg
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' zero_le_one hcc
      (show (0 : ℝ) ∈ Icc (c 1).re (c 0).re from ⟨hneg, by simp [hc0]⟩)
    exact (hcr t ht).2 ht'
  have hs1 : s (1, 1) = (c 1 * (s (1, 0)).1, c 1 * (s (1, 0)).2) := by
    rw [hc]
    have h2 := (hs' (1, 1) ⟨m1, m1⟩).1
    rw [(hloop 1 m1).1] at h2
    exact EulerVect.eq_spinorFactor (h (1, 0) ⟨m1, m0⟩).1 (hs' (1, 0) ⟨m1, m0⟩).1
      (hs' (1, 0) ⟨m1, m0⟩).ne_zero h2
  have hsc : ContinuousOn (fun u => s (1, u)) (Icc 0 1) :=
    hs.comp (by fun_prop) fun u hu => ⟨m1, hu⟩
  have hec : Continuous fun u : ℝ => ((Real.exp (-u * Real.log (c 1).re) : ℝ) : ℂ) := by fun_prop
  refine ⟨fun u => ((Real.exp (-u * Real.log (c 1).re) : ℝ) * (s (1, u)).1,
    (Real.exp (-u * Real.log (c 1).re) : ℝ) * (s (1, u)).2),
    (hec.continuousOn.mul hsc.fst).prodMk (hec.continuousOn.mul hsc.snd), ?_,
    fun u hu => (hs' (1, u) ⟨m1, hu⟩).real_mul (Real.exp_pos _).ne'⟩
  have e : ((Real.exp (-1 * Real.log (c 1).re) : ℝ) : ℂ) * c 1 = 1 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hc1,
      show c 1 = ((c 1).re : ℂ) from Complex.ext rfl (hcr 1 m1).1]
    simp [hc1.ne']
  simp only [hs1, ← mul_assoc, e, one_mul, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one]

end FurtherProofs.DInvariant.SurgeryFrame
