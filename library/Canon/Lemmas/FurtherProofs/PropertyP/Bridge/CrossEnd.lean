/-
Crossing surfaces in the ring as functions of a square.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetRegular

/-!
# Crossing surfaces

The holes `crossingHole` and `smoothHole` of the ring are moved until they are functions of `z ^ 2`
and `x`, where `x` is the logarithm of the modulus of `q.1` and `z` is `q.2`.

## Main definitions

* `FurtherProofs.PropertyP.crossEnd`, `FurtherProofs.PropertyP.smoothEnd`: the new holes.

## Main results

* `FurtherProofs.PropertyP.surjective_fderiv_sq_add`: a criterion for regular zeros.
* `FurtherProofs.PropertyP.exists_isRingIsomorphism_crossEnd`,
  `FurtherProofs.PropertyP.exists_isRingIsomorphism_smoothEnd`: the coverings stay the same.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A criterion for regular zeros** of functions which are symmetric under the half turn. -/
theorem surjective_fderiv_sq_add {F : ℝ × ℂ → ℂ} {v : ℝ × ℂ} (hF : DifferentiableAt ℝ F v)
    {a : ℝ → ℂ} {a' : ℂ} (ha : HasDerivAt a a' (‖v.2‖ ^ 2))
    (h : ∀ w, F (v.1, w) = w ^ 2 + a (‖w‖ ^ 2)) (h0 : F v = 0) (hv : v.2 ≠ 0)
    (h1 : (a (‖v.2‖ ^ 2) * conj a').re ≤ 0) : Function.Surjective (fderiv ℝ F v) := by
  have h2 : v.2 ^ 2 = -a (‖v.2‖ ^ 2) := eq_neg_of_add_eq_zero_left ((h v.2).symm.trans h0)
  have key {γ : ℝ → ℂ} {w d : ℂ} {r : ℝ} (hr : γ r = v.2) (hγ : HasDerivAt γ w r)
      (hd : HasDerivAt (fun s => γ s ^ 2 + a (‖γ s‖ ^ 2)) d r) : fderiv ℝ F v (0, w) = d := by
    have h3 := hF.hasFDerivAt.comp_hasDerivAt_of_eq r ((hasDerivAt_const r v.1).prodMk hγ)
      (Prod.ext rfl hr.symm)
    exact h3.unique (hd.congr_of_eventuallyEq (.of_forall fun s => h (γ s)))
  have h3 : fderiv ℝ F v (0, Complex.I * v.2) = 2 * Complex.I * v.2 ^ 2 := by
    have h4 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * v.2) (Complex.I * v.2) 0 := by
      have h5 := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const v.2)
      exact h5.congr_deriv (by simp)
    refine key (r := 0) (by simp) h4 ?_
    have h5 (s : ℝ) : ‖Complex.exp (s * Complex.I) * v.2‖ = ‖v.2‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [h5]
    exact ((h4.pow 2).add_const _).congr_deriv (by simp; ring)
  have h4 : fderiv ℝ F v (0, v.2) = 2 * v.2 ^ 2 + (2 * ‖v.2‖ ^ 2 : ℝ) • a' := by
    have h4 : HasDerivAt (fun s : ℝ => (s : ℂ) * v.2) v.2 1 :=
      ((hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const v.2).congr_deriv (by simp)
    refine key (r := 1) (by simp) h4 ?_
    have h5 (s : ℝ) : ‖(s : ℂ) * v.2‖ ^ 2 = s ^ 2 * ‖v.2‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [h5]
    have h6 : HasDerivAt (fun s : ℝ => s ^ 2 * ‖v.2‖ ^ 2) (2 * ‖v.2‖ ^ 2) 1 :=
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).congr_deriv (by norm_num)
    refine ((h4.pow 2).add (ha.scomp_of_eq 1 h6 (by ring))).congr_deriv ?_
    simp
    ring
  refine surjective_of_im_ne_zero (fderiv ℝ F v).toLinearMap (u := (0, Complex.I * v.2))
    (v := (0, v.2)) ?_
  show (fderiv ℝ F v (0, Complex.I * v.2) * conj (fderiv ℝ F v (0, v.2))).im ≠ 0
  have h5 : 0 < Complex.normSq (a (‖v.2‖ ^ 2)) := Complex.normSq_pos.2 fun h5 =>
    pow_ne_zero 2 hv (by rw [h2, h5, neg_zero])
  rw [h3, h4, h2]
  generalize a (‖v.2‖ ^ 2) = α at h1 h5
  have h6 (n : ℝ) : (2 * Complex.I * -α * conj (2 * -α + n • a')).im =
      4 * Complex.normSq α - 2 * n * (α * conj a').re := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [h6]
  nlinarith [mul_nonneg (sq_nonneg ‖v.2‖) (neg_nonneg.2 h1)]

/-- The bump of the ring, which becomes a function of `x` alone. -/
def crossBump (t : ℝ) (v : ℝ × ℂ) : ℝ :=
  (1 - t) * Real.smoothTransition (2 - v.1 ^ 2 - ‖v.2‖ ^ 2) +
    t * Real.smoothTransition (2 - 4 * v.1 ^ 2)

/-- The hole is moved from `crossingHole` to a function of `z ^ 2` and `x`. -/
def crossPath (t : ℝ) (v : ℝ × ℂ) : ℂ := v.2 ^ 2 + (v.1 - crossBump t v * Complex.I) ^ 2

/-- The hole is moved from `smoothHole` to a function of `z ^ 2` and `x`. -/
def smoothPath (t : ℝ) (v : ℝ × ℂ) : ℂ :=
  v.2 ^ 2 + (v.1 ^ 2 + ((1 - t) * Real.smoothTransition (2 - v.1 ^ 2 - ‖v.2‖ ^ 2) / 2 +
    t * Real.smoothTransition (2 - 4 * v.1 ^ 2) ^ 2) : ℝ)

private theorem contDiff_smoothTransition_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q => Real.smoothTransition (f q) :=
  Real.smoothTransition.contDiff.comp hf

theorem contDiff_crossPath : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => crossPath q.1 q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.1 := contDiff_snd.fst
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => crossBump q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul (contDiff_smoothTransition_comp ((contDiff_const.sub
      (h0.pow 2)).sub (contDiff_snd.snd.norm_sq ℝ)))).add (contDiff_fst.mul
        (contDiff_smoothTransition_comp (contDiff_const.sub (contDiff_const.mul (h0.pow 2)))))
  exact (contDiff_snd.snd.pow 2).add (((Complex.ofRealCLM.contDiff.comp h0).sub
    ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)).pow 2)

theorem contDiff_smoothPath : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => smoothPath q.1 q.2 := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.1 := contDiff_snd.fst
  exact (contDiff_snd.snd.pow 2).add (Complex.ofRealCLM.contDiff.comp ((h0.pow 2).add
    ((((contDiff_const.sub contDiff_fst).mul (contDiff_smoothTransition_comp ((contDiff_const.sub
      (h0.pow 2)).sub (contDiff_snd.snd.norm_sq ℝ)))).div_const 2).add (contDiff_fst.mul
        ((contDiff_smoothTransition_comp
          (contDiff_const.sub (contDiff_const.mul (h0.pow 2)))).pow 2)))))

private theorem hasDerivAt_bump (c n : ℝ) : ∃ d ≤ 0,
    HasDerivAt (fun n => Real.smoothTransition (c - n)) d n := by
  have h1 := (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero (c - n)).hasDerivAt
  exact ⟨_, by simpa using Real.smoothTransition.monotone.deriv_nonneg (x := c - n),
    h1.comp n ((hasDerivAt_id n).const_sub c)⟩

theorem surjective_fderiv_crossPath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℝ × ℂ}
    (h : crossPath t v = 0) : Function.Surjective (fderiv ℝ (crossPath t) v) := by
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_bump (2 - v.1 ^ 2) (‖v.2‖ ^ 2)
  have h1 := ((hd'.const_mul (1 - t)).add_const (t * Real.smoothTransition (2 - 4 * v.1 ^ 2)))
  have h2 := ((h1.ofReal_comp.mul_const Complex.I).const_sub (v.1 : ℂ)).pow 2
  have h3 : 0 ≤ crossBump t v := add_nonneg (mul_nonneg (sub_nonneg.2 ht.2)
    (Real.smoothTransition.nonneg _)) (mul_nonneg ht.1 (Real.smoothTransition.nonneg _))
  refine surjective_fderiv_sq_add ((contDiff_crossPath.comp
    (contDiff_prodMk_right t)).differentiable (by simp) v) h2 (fun w => rfl) h (fun h0 => ?_) ?_
  · have h4 : (v.1 : ℂ) - crossBump t v * Complex.I = 0 := by
      have h5 : v.2 ^ 2 + (v.1 - crossBump t v * Complex.I) ^ 2 = 0 := h
      simpa [h0] using h5
    have h5 : v.1 = 0 := by simpa using congrArg Complex.re h4
    have h6 : crossBump t v = 0 := by simpa using congrArg Complex.im h4
    norm_num [crossBump, h0, h5, Real.smoothTransition.one_of_one_le] at h6
  · show (((v.1 : ℂ) - crossBump t v * Complex.I) ^ 2 * conj _).re ≤ 0
    have h4 (x b c : ℝ) : (((x : ℂ) - b * Complex.I) ^ 2 *
        conj (2 * ((x : ℂ) - b * Complex.I) * -(c * Complex.I))).re =
          2 * b * c * (x ^ 2 + b ^ 2) := by
      simp [sq]
      ring
    refine (congrArg (fun w => (((v.1 : ℂ) - crossBump t v * Complex.I) ^ 2 * conj w).re)
      ?_).trans_le ((h4 v.1 (crossBump t v) ((1 - t) * d)).trans_le ?_)
    · simp [crossBump]
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) hd)) (by positivity)

theorem surjective_fderiv_smoothPath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℝ × ℂ}
    (h : smoothPath t v = 0) : Function.Surjective (fderiv ℝ (smoothPath t) v) := by
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_bump (2 - v.1 ^ 2) (‖v.2‖ ^ 2)
  have h1 := (((((hd'.const_mul (1 - t)).div_const 2).add_const
    (t * Real.smoothTransition (2 - 4 * v.1 ^ 2) ^ 2)).const_add (v.1 ^ 2)).ofReal_comp)
  have h2 : 0 ≤ (1 - t) * Real.smoothTransition (2 - v.1 ^ 2 - ‖v.2‖ ^ 2) / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (Real.smoothTransition.nonneg _)) zero_le_two
  have h3 : 0 ≤ t * Real.smoothTransition (2 - 4 * v.1 ^ 2) ^ 2 := mul_nonneg ht.1 (sq_nonneg _)
  refine surjective_fderiv_sq_add ((contDiff_smoothPath.comp
    (contDiff_prodMk_right t)).differentiable (by simp) v) h1 (fun w => rfl) h (fun h0 => ?_) ?_
  · rw [smoothPath] at h
    rw [h0] at h h2
    rw [zero_pow two_ne_zero, zero_add, Complex.ofReal_eq_zero] at h
    have h5 : v.1 = 0 := by nlinarith [sq_nonneg v.1]
    norm_num [h5, Real.smoothTransition.one_of_one_le] at h
    linarith [ht.1, ht.2]
  · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [sq_nonneg v.1])
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) hd)
        zero_le_two)

private theorem mix_le_one {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : a ≤ 1) (hb : b ≤ 1) :
    (1 - t) * a + t * b ≤ 1 := by
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hb ht.1]

/-- Outside a ball the zeros do not move. -/
theorem crossPath_eq_zero {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v : ℝ × ℂ} (hv : 3 < ballHeight v)
    (h : crossPath r v = 0) (t : ℝ) : crossPath t v = 0 := by
  have h1 : ‖v.2‖ ^ 2 = v.1 ^ 2 + crossBump r v ^ 2 := by
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_pow, norm_pow] at h2
    rw [h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have h2 : crossBump r v ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hr.2)
    (Real.smoothTransition.nonneg _)) (mul_nonneg hr.1 (Real.smoothTransition.nonneg _)),
      mix_le_one hr (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)⟩
  rw [ballHeight] at hv
  have h3 (t : ℝ) : crossBump t v = 0 := by
    rw [crossBump, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos]
    · ring
    · nlinarith [h2.1, h2.2]
    · linarith
  rw [crossPath, h3] at h ⊢
  exact h

/-- Outside a ball the zeros do not move. -/
theorem smoothPath_eq_zero {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v : ℝ × ℂ} (hv : 3 < ballHeight v)
    (h : smoothPath r v = 0) (t : ℝ) : smoothPath t v = 0 := by
  set b := (1 - r) * Real.smoothTransition (2 - v.1 ^ 2 - ‖v.2‖ ^ 2) / 2 +
    r * Real.smoothTransition (2 - 4 * v.1 ^ 2) ^ 2 with hb
  have h0 : b ∈ Icc (0 : ℝ) 1 := by
    have h1 := Real.smoothTransition.nonneg (2 - v.1 ^ 2 - ‖v.2‖ ^ 2)
    have h2 := Real.smoothTransition.le_one (2 - v.1 ^ 2 - ‖v.2‖ ^ 2)
    have h3 := Real.smoothTransition.nonneg (2 - 4 * v.1 ^ 2)
    have h4 := Real.smoothTransition.le_one (2 - 4 * v.1 ^ 2)
    rw [hb, mul_div_assoc]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (by linarith)) (mul_nonneg hr.1
      (sq_nonneg _)), mix_le_one hr (by linarith) (pow_le_one₀ h3 h4)⟩
  have h1 : ‖v.2‖ ^ 2 = v.1 ^ 2 + b := by
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [h0.1])] at h2
    exact h2
  rw [ballHeight] at hv
  have h3 (t : ℝ) : (1 - t) * Real.smoothTransition (2 - v.1 ^ 2 - ‖v.2‖ ^ 2) / 2 +
      t * Real.smoothTransition (2 - 4 * v.1 ^ 2) ^ 2 = 0 := by
    rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos]
    · ring
    · nlinarith [h0.1, h0.2]
    · linarith
  rw [smoothPath, h3] at h ⊢
  exact h

/-- Two surfaces which cross at different times, as a function of `q.2 ^ 2`. -/
def crossEnd : RingHole := .ofBall (crossPath 1) (contDiff_crossPath.comp (contDiff_prodMk_right 1))

/-- The joined surfaces, as a function of `q.2 ^ 2`. -/
def smoothEnd : RingHole :=
  .ofBall (smoothPath 1) (contDiff_smoothPath.comp (contDiff_prodMk_right 1))

theorem exists_isRingIsomorphism_crossEnd (m : ℕ) :
    ∃ α : crossingRing.piece m → crossEnd.piece m,
      IsRingIsomorphism (crossingRing.base m) (crossEnd.base m) α :=
  RingHole.exists_isRingIsomorphism_of_path m contDiff_crossPath (fun q _ => by
    simp [crossPath, crossBump, ballPoint, crossingRing, crossingHole, ringBump]) (fun _ _ => rfl)
    (fun t ht v => surjective_fderiv_crossPath ht) fun v hv s hs t _ h =>
      crossPath_eq_zero hs hv h t

theorem exists_isRingIsomorphism_smoothEnd (m : ℕ) :
    ∃ α : smoothRing.piece m → smoothEnd.piece m,
      IsRingIsomorphism (smoothRing.base m) (smoothEnd.base m) α :=
  RingHole.exists_isRingIsomorphism_of_path m contDiff_smoothPath (fun q _ => by
    simp [smoothPath, ballPoint, smoothRing, smoothHole, ringBump, add_assoc]) (fun _ _ => rfl)
    (fun t ht v => surjective_fderiv_smoothPath ht) fun v hv s hs t _ h =>
      smoothPath_eq_zero hs hv h t

end FurtherProofs.PropertyP
