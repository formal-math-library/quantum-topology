/-
A path from the reflected crossing of two sheets to the sheets which are joined.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingFlip
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetRegular

/-!
# A path of holes in the ring

The reflection of the ring carries the crossing of two sheets to two sheets which do not cross, and
these are moved to the sheets which are joined so that the orientations fit.  All functions have the
form `q.2 ^ 2 + a`, where `a` only depends on the norms of the coordinates.

## Main definition

* `FurtherProofs.PropertyP.ringPath`: the path.

## Main results

* `FurtherProofs.PropertyP.surjective_fderiv_ringPath`: zero is a regular value.
* `FurtherProofs.PropertyP.ringPath_one`: the end of the path.
* `FurtherProofs.PropertyP.crossingHole_ringFlip_eq_zero`,
  `FurtherProofs.PropertyP.isSquareTimes_crossingHole`: the start of the path.
-/

open scoped ContDiff ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A regular zero.**  The function is the sum of a square and a function `a` of the norm, whose
norm does not grow. -/
private theorem surjective_fderiv_sq_add {a : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a z)
    (hz : z ≠ 0) (h : ∀ w, ‖w‖ = ‖z‖ → a w = a z)
    (hanti : Antitone fun t : ℝ => ‖a (Complex.exp t * z)‖)
    (h0 : z ^ 2 + a z = 0) : Function.Surjective (fderiv ℝ (fun w => w ^ 2 + a w) z) := by
  have hD : ∀ {c : ℝ → ℂ} {v : ℂ}, c 0 = z → HasDerivAt c v 0 →
      HasDerivAt (fun t => c t ^ 2 + a (c t)) (fderiv ℝ (fun w => w ^ 2 + a w) z v) 0 :=
    fun h1 h2 => HasFDerivAt.comp_hasDerivAt (l := fun w => w ^ 2 + a w)
      (l' := fderiv ℝ (fun w => w ^ 2 + a w) z) 0
      (by rw [h1]; exact ((differentiableAt_id.pow 2).add ha).hasFDerivAt) h2
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * z) (Complex.I * z) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp.mul_const z
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp t * z) z 0 := by
    have := (Complex.ofRealCLM.hasDerivAt (x := 0)).cexp.mul_const z
    simpa using this
  have h3 : fderiv ℝ (fun w => w ^ 2 + a w) z (Complex.I * z) = -2 * Complex.I * a z := by
    refine (hD (by simp) h1).unique (((h1.pow 2).add_const (a z)).congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun t => ?_))
    · simp
      linear_combination 2 * Complex.I * h0
    · simp [h (Complex.exp (t * Complex.I) * z) (by simp [Complex.norm_exp])]
  have h4 : HasDerivAt (fun t : ℝ => a (Complex.exp t * z)) (fderiv ℝ a z z) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := a) 0 (by simpa using ha.hasFDerivAt) h2
  have h5 : fderiv ℝ (fun w => w ^ 2 + a w) z z = -2 * a z + fderiv ℝ a z z :=
    (hD (by simp) h2).unique (((h2.pow 2).add h4).congr_deriv (by
      simp
      linear_combination 2 * h0))
  have h6 : (fderiv ℝ a z z).re * (a z).re + (fderiv ℝ a z z).im * (a z).im ≤ 0 := by
    have h7 : Antitone fun t : ℝ => ‖a (Complex.exp t * z)‖ ^ 2 := fun s t hst =>
      pow_le_pow_left₀ (norm_nonneg _) (hanti hst) 2
    have h8 := h4.norm_sq.deriv ▸ h7.deriv_nonpos (x := 0)
    simp at h8
    linarith
  have h7 : 0 < (a z).re ^ 2 + (a z).im ^ 2 := by
    have h8 := Complex.normSq_pos.2 fun h8 : a z = 0 => hz (by simpa [h8] using h0)
    rwa [Complex.normSq_apply, ← sq, ← sq] at h8
  refine surjective_of_im_ne_zero (fderiv ℝ (fun w => w ^ 2 + a w) z).toLinearMap
    (u := Complex.I * z) (v := z) ?_
  show (fderiv ℝ (fun w => w ^ 2 + a w) z (Complex.I * z) *
    conj (fderiv ℝ (fun w => w ^ 2 + a w) z z)).im ≠ 0
  rw [h3, h5]
  simp
  nlinarith

/-- A function which is positive at the middle of the ring, and is `ringBump` near the holes. -/
def ringSide (q : ℂ × ℂ) : ℝ :=
  ringBump q + Real.smoothTransition (‖q.2‖ ^ 2 - Real.log ‖q.1‖ ^ 2 - 1)

/-- A path between the turns on the two sides. -/
def flipPath (t : ℝ) (q : ℂ × ℂ) : ℂ :=
  sidePath (Real.log ‖q.1‖) ((1 - t) * sideBump (Real.log ‖q.1‖) + t * ringSide q) *
    conj (sidePath (Real.log ‖q.1‖) (ringSide q))

/-- The square of the distance of the two holes. -/
def ringGap (t : ℝ) (q : ℂ × ℂ) : ℝ :=
  Real.log ‖q.1‖ ^ 2 + (1 - t) * ringBump q ^ 2 + t * (ringBump q / 2)

/-- **A path of holes**, from the reflected crossing to the holes which are joined. -/
def ringPath (t : ℝ) (q : ℂ × ℂ) : ℂ :=
  q.2 ^ 2 + ringGap t q * (flipPath t q / conj (flipPath t q))

section Path

variable {t : ℝ} {q : ℂ × ℂ}

theorem ringSide_pos (h : Real.log ‖q.1‖ = 0) : 0 < ringSide q := by
  have h1 : 0 ≤ ringBump q := Real.smoothTransition.nonneg _
  have h2 : 0 ≤ Real.smoothTransition (‖q.2‖ ^ 2 - Real.log ‖q.1‖ ^ 2 - 1) :=
    Real.smoothTransition.nonneg _
  rcases lt_or_ge (‖q.2‖ ^ 2) 2 with h3 | h3
  · exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by rw [h]; linarith)) h2
  · exact add_pos_of_nonneg_of_pos h1 (Real.smoothTransition.pos_of_pos (by rw [h]; linarith))

theorem flipPath_ne_zero (ht : t ∈ Icc (0 : ℝ) 1) : flipPath t q ≠ 0 := by
  refine mul_ne_zero (sidePath_ne_zero fun h => ?_) ((map_ne_zero _).2
    (sidePath_ne_zero fun h => (ringSide_pos h).ne'))
  rw [h, sideBump_zero, mul_one]
  have h1 := mul_nonneg ht.1 (ringSide_pos h).le
  rcases ht.2.lt_or_eq with h2 | rfl
  · linarith
  · linarith [ringSide_pos h]

theorem norm_flipPath_div (ht : t ∈ Icc (0 : ℝ) 1) : ‖flipPath t q / conj (flipPath t q)‖ = 1 := by
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (flipPath_ne_zero ht))]

theorem ringPath_one (q : ℂ × ℂ) : ringPath 1 q = smoothHole q := by
  have h1 : flipPath 1 q = Complex.normSq (sidePath (Real.log ‖q.1‖) (ringSide q)) := by
    rw [flipPath, sub_self, zero_mul, zero_add, one_mul, Complex.mul_conj]
  have h2 := flipPath_ne_zero (q := q) (right_mem_Icc.2 zero_le_one)
  rw [h1] at h2
  rw [ringPath, h1, Complex.conj_ofReal, div_self h2, smoothHole, ringGap]
  push_cast
  ring

/-- The zeros near the boundary of the ring do not move. -/
theorem ringPath_eq_smoothHole (h : 2 < ringHeight q) (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : ringPath t q = 0) : ∀ s, ringPath s q = smoothHole q := by
  rw [ringHeight] at h
  have h1 : ringBump q = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 : ‖q.2‖ ^ 2 = Real.log ‖q.1‖ ^ 2 := by
    have h3 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_mul, norm_flipPath_div ht, mul_one, norm_pow, Complex.norm_real, ringGap,
      h1] at h3
    rw [h3]
    simp
  have h3 : 1 / 2 ≤ |Real.log ‖q.1‖| := by
    rw [← abs_of_nonneg (one_half_pos (α := ℝ)).le, ← sq_le_sq]
    linarith
  have h4 : ringSide q = 0 := by
    rw [ringSide, h1, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  have h5 : Real.log ‖q.1‖ ≠ 0 := fun h5 => by
    rw [h5] at h3
    norm_num at h3
  intro s
  rw [ringPath, smoothHole, ringGap, flipPath, h1, h4, sideBump_of_le h3]
  simp [sidePath, h5]

/-- The reflected crossing up to a square. -/
private def ringStart (q : ℂ × ℂ) : ℂ :=
  q.2 ^ 2 + flipTurn (Real.log ‖q.1‖) ^ 2 * conj (sidePath (Real.log ‖q.1‖) (ringBump q)) ^ 2

private theorem crossingHole_ringFlip (q : ℂ × ℂ) :
    crossingHole (ringFlip q) = flipTurn (Real.log ‖q.1‖) ^ 2 * conj (ringStart q) := by
  have h1 : flipTurn (Real.log ‖q.1‖) * conj (flipTurn (Real.log ‖q.1‖)) = 1 := by
    rw [Complex.mul_conj', norm_flipTurn]
    simp
  rw [crossingHole, norm_ringFlip_fst, ringBump_ringFlip, ringStart, ringFlip, sidePath]
  simp only [map_add, map_mul, map_pow, Complex.conj_conj]
  linear_combination -(Real.log ‖q.1‖ - ringBump q * Complex.I) ^ 2 *
    (flipTurn (Real.log ‖q.1‖) * conj (flipTurn (Real.log ‖q.1‖)) + 1) * h1

private theorem sq_flipTurn (x : ℝ) :
    flipTurn x ^ 2 = sidePath x (sideBump x) / conj (sidePath x (sideBump x)) := by
  have h1 := sidePath_sideBump_ne_zero x
  have h2 := (map_ne_zero conj).2 h1
  rw [flipTurn, neg_sq, div_pow, ← Complex.mul_conj']
  field_simp

private theorem ringStart_or (q : ℂ × ℂ) : ringStart q = ringPath 0 q ∨
    ringPath 0 q ≠ 0 ∧ ringStart q / ringPath 0 q ∈ Complex.slitPlane := by
  have h1 : ∀ x b : ℝ, sidePath x b * conj (sidePath x b) = x ^ 2 + b ^ 2 := fun x b => by
    apply Complex.ext <;> simp [sidePath, ← Complex.ofReal_pow] <;> ring
  have h2 : ringGap 0 q = Real.log ‖q.1‖ ^ 2 + ringBump q ^ 2 := by
    rw [ringGap]
    ring
  have h3 : ringBump q ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rcases le_or_gt (‖q.2‖ ^ 2) (Real.log ‖q.1‖ ^ 2 + 1) with h | h
  · left
    have h4 : ringSide q = ringBump q := by
      rw [ringSide, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
    have h5 : sidePath (Real.log ‖q.1‖) (ringBump q) ≠ 0 := sidePath_ne_zero fun h5 => by
      rw [← h4]
      exact (ringSide_pos h5).ne'
    have h6 := (map_ne_zero conj).2 h5
    have h7 := (map_ne_zero conj).2 (sidePath_sideBump_ne_zero (Real.log ‖q.1‖))
    rw [ringStart, ringPath, sq_flipTurn, h2, flipPath, h4, sub_zero, one_mul, zero_mul, add_zero,
      map_mul, Complex.conj_conj]
    push_cast
    rw [← h1]
    field_simp
  · right
    have h4 : 0 < ‖q.2‖ ^ 2 := by linarith [sq_nonneg (Real.log ‖q.1‖)]
    have h5 : q.2 ≠ 0 := fun h5 => by simp [h5] at h4
    have h6 : ∀ w : ℂ, ‖w‖ = Real.log ‖q.1‖ ^ 2 + ringBump q ^ 2 →
        0 < ((q.2 ^ 2 + w) / q.2 ^ 2).re := fun w hw => by
      rw [add_div, div_self (pow_ne_zero 2 h5), Complex.add_re, Complex.one_re]
      have h7 : ‖w / q.2 ^ 2‖ < 1 := by
        rw [norm_div, norm_pow, div_lt_one h4]
        linarith
      linarith [neg_abs_le (w / q.2 ^ 2).re, Complex.abs_re_le_norm (w / q.2 ^ 2)]
    have h7 : 0 < (ringPath 0 q / q.2 ^ 2).re := h6 _ (by
      rw [norm_mul, norm_flipPath_div (left_mem_Icc.2 zero_le_one), mul_one, Complex.norm_real, h2,
        Real.norm_of_nonneg (by positivity)])
    refine ⟨fun h8 => by simp [h8] at h7, ?_⟩
    rw [← div_div_div_cancel_right₀ (pow_ne_zero 2 h5)]
    refine div_mem_slitPlane_of_re_pos (h6 _ ?_) h7
    rw [norm_mul, norm_pow, norm_pow, norm_flipTurn, one_pow, one_mul, Complex.norm_conj,
      ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, ← Complex.mul_conj, h1]
    push_cast
    ring

/-- The holes at the start are those of the reflected crossing. -/
theorem crossingHole_ringFlip_eq_zero : crossingHole (ringFlip q) = 0 ↔ ringPath 0 q = 0 := by
  have h1 : flipTurn (Real.log ‖q.1‖) ≠ 0 := norm_ne_zero_iff.1 (by simp)
  rw [crossingHole_ringFlip, mul_eq_zero, map_eq_zero, or_iff_right (pow_ne_zero 2 h1)]
  rcases ringStart_or q with h | ⟨h, h'⟩
  · rw [h]
  · exact iff_of_false (fun h0 => Complex.slitPlane_ne_zero h' (by rw [h0, zero_div])) h

theorem contDiff_sidePath : ContDiff ℝ ∞ fun p : ℝ × ℝ => sidePath p.1 p.2 :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

/-- The path of holes is smooth. -/
theorem contDiffOn_ringPath : ContDiffOn ℝ ∞
    (fun p : ℝ × ℂ × ℂ => ringPath (Real.smoothTransition p.1) p.2) (univ ×ˢ {q | q.1 ≠ 0}) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => Real.log ‖p.2.1‖) (univ ×ˢ {q | q.1 ≠ 0}) :=
    contDiffOn_log_norm.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => ‖p.2.2‖ ^ 2 := contDiff_snd.snd.norm_sq ℝ
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => ringBump p.2) (univ ×ˢ {q | q.1 ≠ 0}) :=
    contDiffOn_ringBump.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => ringSide p.2) (univ ×ˢ {q | q.1 ≠ 0}) :=
    h3.add (hσ.comp_contDiffOn ((h2.contDiffOn.sub (h1.pow 2)).sub contDiffOn_const))
  have h5 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => sideBump (Real.log ‖p.2.1‖))
      (univ ×ˢ {q | q.1 ≠ 0}) :=
    hσ.comp_contDiffOn (contDiffOn_const.sub (contDiffOn_const.mul (h1.pow 2)))
  have h6 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => Real.smoothTransition p.1)
      (univ ×ˢ {q | q.1 ≠ 0}) := (hσ.comp contDiff_fst).contDiffOn
  have h7 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => flipPath (Real.smoothTransition p.1) p.2)
      (univ ×ˢ {q | q.1 ≠ 0}) :=
    (contDiff_sidePath.comp_contDiffOn (h1.prodMk
      (((contDiffOn_const.sub h6).mul h5).add (h6.mul h4)))).mul
      (Complex.conjCLE.contDiff.comp_contDiffOn (contDiff_sidePath.comp_contDiffOn (h1.prodMk h4)))
  have h8 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => ringGap (Real.smoothTransition p.1) p.2)
      (univ ×ˢ {q | q.1 ≠ 0}) :=
    ((h1.pow 2).add ((contDiffOn_const.sub h6).mul (h3.pow 2))).add (h6.mul (h3.div_const 2))
  have h9 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℂ => conj (flipPath (Real.smoothTransition p.1) p.2))
      (univ ×ˢ {q | q.1 ≠ 0}) := Complex.conjCLE.contDiff.comp_contDiffOn h7
  exact ((contDiff_snd.comp contDiff_snd).pow 2).contDiffOn.add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn h8).mul (h7.mul (h9.inv fun p _ =>
      (map_ne_zero _).2 (flipPath_ne_zero
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))))

private theorem ringGap_nonneg (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ ringGap t q := by
  have h1 : 0 ≤ ringBump q := Real.smoothTransition.nonneg _
  have h2 := sub_nonneg.2 ht.2
  have h3 := ht.1
  unfold ringGap
  positivity

/-- Zero is a regular value of the path of holes. -/
theorem surjective_fderiv_ringPath (hq : q.1 ≠ 0) (h0 : ringPath (Real.smoothTransition t) q = 0) :
    Function.Surjective (fderiv ℝ (ringPath (Real.smoothTransition t)) q) := by
  have ht : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 : DifferentiableAt ℝ (ringPath (Real.smoothTransition t)) q := by
    have h1 := (contDiffOn_ringPath (t, q) ⟨mem_univ _, hq⟩).contDiffAt
      ((isOpen_univ.prod (isOpen_ne.preimage continuous_fst)).mem_nhds ⟨mem_univ _, hq⟩)
    exact (h1.comp q (f := fun q => (t, q))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  generalize Real.smoothTransition t = t at *
  have h2 : DifferentiableAt ℝ (fun z => ringPath t (q.1, z)) q.2 :=
    DifferentiableAt.comp (g := ringPath t) q.2 h1 (by fun_prop)
  have h3 : fderiv ℝ (fun z => ringPath t (q.1, z)) q.2 =
      (fderiv ℝ (ringPath t) q).comp (.inr ℝ ℂ ℂ) :=
    (HasFDerivAt.comp (g := ringPath t) q.2 h1.hasFDerivAt
      (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  let a : ℂ → ℂ := fun z =>
    ringGap t (q.1, z) * (flipPath t (q.1, z) / conj (flipPath t (q.1, z)))
  have ha : DifferentiableAt ℝ a q.2 := by
    refine (h2.sub (differentiableAt_id.pow 2)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact (add_sub_cancel_left (z ^ 2) _).symm
  have ha' : ∀ z, ‖a z‖ = ringGap t (q.1, z) := fun z => by
    rw [norm_mul, norm_flipPath_div ht, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (ringGap_nonneg ht)]
  have h4 : Function.Surjective (fderiv ℝ (fun z => ringPath t (q.1, z)) q.2) := by
    refine surjective_fderiv_sq_add (a := a) ha (fun hz => ?_) (fun w hw => ?_) (fun r s hrs => ?_)
      h0
    · have h4 : ringGap t q = 0 := by
        rw [← ha' q.2, norm_eq_zero]
        have h4 : q.2 ^ 2 + a q.2 = 0 := h0
        linear_combination h4 - q.2 * hz
      have h5 : 0 ≤ ringBump q := Real.smoothTransition.nonneg _
      have h6 := mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg (ringBump q))
      have h7 := mul_nonneg ht.1 (div_nonneg h5 zero_le_two)
      have h8 : Real.log ‖q.1‖ ^ 2 = 0 := by
        rw [ringGap] at h4
        linarith [sq_nonneg (Real.log ‖q.1‖)]
      have h9 : ringBump q = 1 := Real.smoothTransition.one_of_one_le (by
        rw [h8, hz]
        norm_num)
      rw [ringGap, h8, h9] at h4
      linarith [ht.2]
    · simp only [a, ringGap, flipPath, ringBump, ringSide, hw]
    · show ‖a _‖ ≤ ‖a _‖
      rw [ha', ha']
      have h4 : ringBump (q.1, Complex.exp s * q.2) ≤ ringBump (q.1, Complex.exp r * q.2) :=
        Real.smoothTransition.monotone (sub_le_sub_left (by
          simp only [norm_mul, Complex.norm_exp, Complex.ofReal_re]
          gcongr) _)
      have h5 : 0 ≤ ringBump (q.1, Complex.exp s * q.2) := Real.smoothTransition.nonneg _
      have h6 := sub_nonneg.2 ht.2
      have h7 := ht.1
      unfold ringGap
      gcongr
  rw [h3] at h4
  exact Function.Surjective.of_comp h4

theorem continuousOn_ringPath (t : ℝ) :
    ContinuousOn (ringPath (Real.smoothTransition t)) {q | q.1 ≠ 0} :=
  ContinuousOn.comp (g := fun p : ℝ × ℂ × ℂ => ringPath (Real.smoothTransition p.1) p.2)
    (f := fun q => (t, q)) contDiffOn_ringPath.continuousOn (Continuous.prodMk_right t).continuousOn
      fun _ hq => ⟨mem_univ _, hq⟩

/-- The coverings at the start are those of the reflected crossing. -/
theorem isSquareTimes_crossingHole : IsSquareTimes {q | q.1 ≠ 0 ∧ ringPath 0 q ≠ 0} (ringPath 0)
    fun q => crossingHole (ringFlip q) := by
  set U : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ ringPath 0 q ≠ 0}
  have hU : U ⊆ {q | q.1 ≠ 0} := fun q hq => hq.1
  have h1 := contDiffOn_log_norm.continuousOn.mono hU
  have h2 := contDiff_flipTurn.continuous.comp_continuousOn h1
  have h3 : ContinuousOn ringStart U := (continuous_snd.pow 2).continuousOn.add ((h2.pow 2).mul
    ((Complex.continuous_conj.comp_continuousOn (contDiff_sidePath.continuous.comp_continuousOn
      (h1.prodMk (contDiffOn_ringBump.continuousOn.mono hU)))).pow 2))
  have h4 : ∀ q ∈ U, ringStart q / ringPath 0 q ∈ Complex.slitPlane := fun q hq => by
    rcases ringStart_or q with h | h
    · rw [h, div_self hq.2]
      exact Complex.one_mem_slitPlane
    · exact h.2
  have h5 : ∀ q ∈ U, ringStart q ≠ 0 := fun q hq h5 =>
    Complex.slitPlane_ne_zero (h4 q hq) (by rw [h5, zero_div])
  refine (IsSquareTimes.of_slitPlane ?_ h3 h4).trans ⟨fun q => flipTurn (Real.log ‖q.1‖) *
    (‖ringStart q‖ / ringStart q), h2.mul ((Complex.continuous_ofReal.comp_continuousOn h3.norm).div
      h3 h5), fun q hq => ⟨mul_ne_zero (norm_ne_zero_iff.1 (by simp)) (div_ne_zero
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h5 q hq))) (h5 q hq)), ?_⟩⟩
  · simpa using (continuousOn_ringPath 0).mono hU
  · refine (crossingHole_ringFlip q).trans ?_
    rw [← norm_div_sq_mul (h5 q hq)]
    ring

end Path

end FurtherProofs.PropertyP
