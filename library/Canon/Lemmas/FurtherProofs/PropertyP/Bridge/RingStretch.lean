/-
The part of the ring near its boundary is stretched.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FoldAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingShell

/-!
# A stretch of the ring

The covering of the ring is stretched near the boundary of the ring, so that points which are near
the boundary of the inner part leave the inner part.

## Main results

* `FurtherProofs.PropertyP.exists_ringStretch`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The hole of the joined surfaces is homogeneous near the boundary of the ring. -/
theorem smoothRing_of_le {q : ℂ × ℂ} (hq : 2 ≤ ringHeight q) :
    smoothRing q = q.2 ^ 2 + (ringLog q : ℂ) ^ 2 := by
  show smoothHole q = _
  rw [smoothHole, ringBump_eq_zero hq, Complex.ofReal_zero, zero_div, add_zero]
  rfl

/-- **The stretch of the covering.**  The coordinates are multiplied by the factor `r`. -/
theorem exists_ringStretch (m : ℕ) {a b : ℝ} (ha : 3 ≤ a) (hab : a < b) :
    ∃ (E : smoothRing.piece m → smoothRing.piece m) (r : ℝ → ℝ), ContMDiff (𝓡 4) (𝓡 4) ∞ E ∧
      (∀ (g : Fin 2 → ℤˣ) x, E (g • x) = g • E x) ∧ (∀ h, 1 ≤ r h ∧ r h ^ 2 ≤ 3 / 2) ∧
      (∀ h, b ≤ h → h ≤ 4 → r h ^ 2 = 3 / 2) ∧ ∀ x h, ringHeight (smoothRing.base m x) = h →
        (h ≤ a → E x = x) ∧
          ringLog (smoothRing.base m (E x)) = r h * ringLog (smoothRing.base m x) ∧
          (smoothRing.base m (E x)).2 = r h * (smoothRing.base m x).2 ∧
            holeRoot (E x) = r h * holeRoot x := by
  let r (h : ℝ) : ℝ := √(1 + Real.smoothTransition ((h - a) / (b - a)) *
    Real.smoothTransition (5 - h) / 2)
  have h01 (u v : ℝ) : 0 ≤ Real.smoothTransition u * Real.smoothTransition v ∧
      Real.smoothTransition u * Real.smoothTransition v ≤ 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hr0 (h : ℝ) : 0 < 1 + Real.smoothTransition ((h - a) / (b - a)) *
      Real.smoothTransition (5 - h) / 2 := by linarith [(h01 ((h - a) / (b - a)) (5 - h)).1]
  have hr2 (h : ℝ) : r h ^ 2 = 1 + Real.smoothTransition ((h - a) / (b - a)) *
      Real.smoothTransition (5 - h) / 2 := Real.sq_sqrt (hr0 h).le
  have hr1 (h : ℝ) : 1 ≤ r h ∧ r h ^ 2 ≤ 3 / 2 := by
    have h1 := h01 ((h - a) / (b - a)) (5 - h)
    refine ⟨Real.one_le_sqrt.2 (by linarith), ?_⟩
    rw [hr2]
    linarith
  have hra {h : ℝ} (hh : h ≤ a) : r h = 1 := by
    have h1 : Real.smoothTransition ((h - a) / (b - a)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp only [r, h1, zero_mul, zero_div, add_zero, Real.sqrt_one]
  have hr5 {h : ℝ} (hh : 5 ≤ h) : r h = 1 := by
    have h1 : Real.smoothTransition (5 - h) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [r, h1, mul_zero, zero_div, add_zero, Real.sqrt_one]
  have hr4 (h : ℝ) (hb : b ≤ h) (h4 : h ≤ 4) : r h ^ 2 = 3 / 2 := by
    have h1 : Real.smoothTransition ((h - a) / (b - a)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    have h2 : Real.smoothTransition (5 - h) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hr2, h1, h2]
    norm_num
  have hrs : ContDiff ℝ ∞ r := by
    refine ContDiff.sqrt (contDiff_const.add (((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub contDiff_id))).div_const _)) fun h => (hr0 h).ne'
  -- the map of the ring
  let ρ (q : ℂ × ℂ) : ℝ := r (ringHeight q)
  let e (q : ℂ × ℂ) : ℂ × ℂ := (Complex.exp ((ρ q - 1) * ringLog q : ℝ) * q.1, ρ q * q.2)
  have hlog {q : ℂ × ℂ} (hq : q.1 ≠ 0) : ringLog (e q) = ρ q * ringLog q := by
    show Real.log ‖Complex.exp _ * q.1‖ = _
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)) (norm_ne_zero_iff.2 hq),
      Complex.norm_exp, Real.log_exp, Complex.ofReal_re]
    show (ρ q - 1) * ringLog q + ringLog q = _
    ring
  have hheight {q : ℂ × ℂ} (hq : q.1 ≠ 0) : ringHeight (e q) = ρ q ^ 2 * ringHeight q := by
    show ringLog (e q) ^ 2 + ‖(ρ q : ℂ) * q.2‖ ^ 2 = ρ q ^ 2 * (ringLog q ^ 2 + ‖q.2‖ ^ 2)
    rw [hlog hq, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have he1 {q : ℂ × ℂ} (hq : ρ q = 1) : e q = q := by
    simp [e, hq]
  have hhole {q : ℂ × ℂ} (hq : q.1 ≠ 0) : smoothRing (e q) = (ρ q : ℂ) ^ 2 * smoothRing q := by
    rcases le_or_gt (ringHeight q) a with h1 | h1
    · have h2 : ρ q = 1 := hra h1
      rw [he1 h2, h2, Complex.ofReal_one, one_pow, one_mul]
    · have h2 : 1 ≤ ρ q := (hr1 _).1
      have h3 : 1 ≤ ρ q ^ 2 := one_le_pow₀ h2
      rw [smoothRing_of_le (by rw [hheight hq]; nlinarith), smoothRing_of_le (by linarith), hlog hq]
      show ((ρ q : ℂ) * q.2) ^ 2 + _ = _
      push_cast
      ring
  have hmem {q : ℂ × ℂ} (hq : q ∈ smoothRing.part) : e q ∈ smoothRing.part := by
    have h1 : (ρ q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le (hr1 _).1).ne'
    refine ⟨⟨mul_ne_zero (Complex.exp_ne_zero _) hq.1.1, ?_⟩, ?_⟩
    · show ringHeight (e q) < 3 ^ 2
      rw [hheight hq.1.1]
      have h2 : ringHeight q < 3 ^ 2 := hq.1.2
      rcases le_or_gt 5 (ringHeight q) with h3 | h3
      · have h4 : ρ q = 1 := hr5 h3
        rw [h4, one_pow, one_mul]
        exact h2
      · have h4 : ρ q ^ 2 ≤ 3 / 2 := (hr1 _).2
        have h5 : 0 ≤ ringHeight q := add_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith
    · exact (hhole hq.1.1).trans_ne (mul_ne_zero (pow_ne_zero 2 h1) hq.2)
  -- the map of the covering
  rcases isEmpty_or_nonempty (smoothRing.piece m) with h0 | h0
  · exact ⟨id, r, fun x => isEmptyElim x, fun _ _ => rfl, hr1, hr4, fun x => isEmptyElim x⟩
  let k (q : ℂ × ℂ) : ℂ := Complex.exp ((ρ q - 1) * ringLog q / 2 : ℝ)
  have hk (q : ℂ × ℂ) : k q ^ 2 = Complex.exp ((ρ q - 1) * ringLog q : ℝ) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  let φ : Fin 2 → smoothRing.piece m → ℂ :=
    ![fun x => k (smoothRing.base m x) ^ m * ρ (smoothRing.base m x) * smoothRing.root m 0 x,
      fun x => k (smoothRing.base m x) * smoothRing.root m 1 x]
  have hes : ContDiffOn ℝ ∞ e {q | q.1 ≠ 0} := by
    have h1 : ContDiffOn ℝ ∞ ρ {q | q.1 ≠ 0} := hrs.comp_contDiffOn contDiffOn_ringHeight
    exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn ((h1.sub contDiffOn_const).mul
      contDiffOn_log_norm)).cexp).mul contDiff_fst.contDiffOn).prodMk
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn h1).mul contDiff_snd.contDiffOn)
  have : Nonempty ((smoothRing.isLabelling m).piece RingHole.finrank_ring
    isLocalFrameOn_ringFrame) := h0
  have hq0 (x : smoothRing.piece m) : (smoothRing.base m x).1 ≠ 0 := (RingHole.base_mem x).1.1
  obtain ⟨E, hE, hE'⟩ : ∃ E : smoothRing.piece m → smoothRing.piece m,
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ E univ ∧ ∀ x ∈ univ,
        smoothRing.base m (E x) = e (smoothRing.base m x) ∧
          ∀ i, smoothRing.root m i (E x) = φ i x := by
    have hρc : Continuous fun x => ρ (smoothRing.base m x) := hrs.continuous.comp
      (contDiffOn_ringHeight.continuousOn.comp_continuous RingHole.contMDiff_base.continuous hq0)
    have hkc : Continuous fun x => k (smoothRing.base m x) :=
      (Complex.continuous_ofReal.comp (((hρc.sub continuous_const).mul
        (contDiffOn_log_norm.continuousOn.comp_continuous RingHole.contMDiff_base.continuous
          hq0)).div_const 2)).cexp
    refine IsLabelling.exists_lift (hA := smoothRing.isLabelling m) (hE := RingHole.finrank_ring)
      (he := isLocalFrameOn_ringFrame) (g := e ∘ smoothRing.base m) (ρ := φ) isOpen_univ
      (hes.contMDiffOn.comp RingHole.contMDiff_base.contMDiffOn fun x _ => hq0 x)
      (fun x _ => hmem (RingHole.base_mem x)) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      (Fin.forall_fin_two.2 ⟨fun x _ => ?_, fun x _ => ?_⟩)
    · exact (((hkc.pow m).mul (Complex.continuous_ofReal.comp hρc)).mul
        (smoothRing.continuous_root m 0)).continuousOn
    · exact (hkc.mul (smoothRing.continuous_root m 1)).continuousOn
    · have h1 : smoothRing.root m 0 x ^ 2 = (smoothRing.base m x).1 ^ m *
        smoothRing (smoothRing.base m x) := IsLabelling.root_sq 0 x
      show (k _ ^ m * ρ _ * smoothRing.root m 0 x) ^ 2 = (Complex.exp _ * _) ^ m * smoothRing (e _)
      rw [hhole (hq0 x), mul_pow, mul_pow, h1, pow_right_comm, hk, mul_pow]
      ring
    · have h1 : smoothRing.root m 1 x ^ 2 = (smoothRing.base m x).1 := IsLabelling.root_sq 1 x
      show (k _ * smoothRing.root m 1 x) ^ 2 = Complex.exp _ * (smoothRing.base m x).1
      rw [mul_pow, hk, h1]
  have hb (x) := (hE' x trivial).1
  have h0 (x) := (hE' x trivial).2 0
  have h1 (x) := (hE' x trivial).2 1
  refine ⟨E, r, contMDiffOn_univ.1 hE, fun g x => ?_, hr1, hr4, ?_⟩
  · refine RingHole.eq_of_root_eq ?_ ?_ ?_
    · rw [hb, RingHole.base_smul, RingHole.base_smul, hb]
    · rw [RingHole.root_smul, h0, h0]
      show k _ ^ m * ρ _ * smoothRing.root m 0 _ = (g 0 : ℤ) * (k _ ^ m * ρ _ * _)
      rw [RingHole.base_smul, RingHole.root_smul]
      ring
    · rw [RingHole.root_smul, h1, h1]
      show k _ * smoothRing.root m 1 _ = (g 1 : ℤ) * (k _ * _)
      rw [RingHole.base_smul, RingHole.root_smul]
      ring
  · rintro x _ rfl
    refine ⟨fun h => ?_, ?_, ?_, ?_⟩
    · have h2 : ρ (smoothRing.base m x) = 1 := hra h
      have h3 : k (smoothRing.base m x) = 1 := by simp [k, h2]
      refine RingHole.eq_of_root_eq ((hb x).trans (he1 h2)) ((h0 x).trans ?_) ((h1 x).trans ?_)
      · show k _ ^ m * ρ _ * smoothRing.root m 0 _ = _
        rw [h2, h3, one_pow, Complex.ofReal_one, one_mul, one_mul]
      · show k _ * smoothRing.root m 1 _ = _
        rw [h3, one_mul]
    · rw [hb, hlog (hq0 x)]
    · rw [hb]
    · have h2 : k (smoothRing.base m x) ≠ 0 := Complex.exp_ne_zero _
      rw [holeRoot, h0, h1]
      show k _ ^ m * ρ _ * smoothRing.root m 0 x * ((k _ * smoothRing.root m 1 x) ^ m)⁻¹ =
        ρ _ * holeRoot x
      rw [mul_pow, mul_inv, holeRoot]
      field_simp

end FurtherProofs.PropertyP
