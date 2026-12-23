/-
Two sections without common zeros of the line bundle over the flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineOf
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# The line of the line bundle over the torus

The line bundle of constant curvature over the flat torus has degree one.  So it has two sections
without common zeros, one of which has only one zero, and that is transverse.  The line bundle is
the field of lines which these sections give.

## Main result

* `FurtherProofs.InstantonKnot.exists_squareLine_pair`: the sections.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold Real

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- The character of the real line with period one. -/
private def wave (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

private theorem wave_add (s t : ℝ) : wave (s + t) = wave s * wave t := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem wave_int (n : ℤ) : wave n = 1 :=
  Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩

private theorem wave_add_int (t : ℝ) (n : ℤ) : wave (t + n) = wave t := by
  rw [wave_add, wave_int, mul_one]

private theorem norm_wave (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem conj_wave_mul (t : ℝ) : conj (wave t) * wave t = 1 := by
  rw [Complex.conj_mul', norm_wave]
  norm_num

private theorem contDiff_wave {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : V → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun x => wave (h x) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hh)).mul contDiff_const).cexp

/-- The angle of the path: zero before `1 / 3`, and `π / 2` from `2 / 3` on. -/
private def angle (t : ℝ) : ℝ := π / 2 * smoothTransition (3 * t - 1)

/-- Paths from `(1, 0)` to `(wave z, 0)` in the unit sphere. -/
private def path (t z : ℝ) : Fin 2 → ℂ :=
  ![1 + (sin (angle t) ^ 2 : ℝ) * (wave z - 1), (sin (angle t) * cos (angle t) : ℝ) * (wave z - 1)]

private theorem path_of_nonpos {t : ℝ} (z : ℝ) (ht : t ≤ 1 / 3) : path t z = ![1, 0] := by
  simp [path, angle, smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)]

private theorem path_of_one_le {t : ℝ} (z : ℝ) (ht : 2 / 3 ≤ t) : path t z = ![wave z, 0] := by
  simp [path, angle, smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]

private theorem path_add_int (t z : ℝ) (n : ℤ) : path t (z + n) = path t z := by
  rw [path, path, wave_add_int]

private theorem sum_path (t z : ℝ) : ∑ i, ‖path t z i‖ ^ 2 = 1 := by
  have h1 := sin_sq_add_cos_sq (angle t)
  have h2 : (wave z).re ^ 2 + (wave z).im ^ 2 = 1 := by
    have h := Complex.sq_norm (wave z)
    rw [norm_wave, Complex.normSq_apply] at h
    linarith
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [path, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re,
    Complex.sub_im]
  linear_combination (sin (angle t) ^ 2 * (((wave z).re - 1) ^ 2 + (wave z).im ^ 2)) * h1 +
    sin (angle t) ^ 2 * h2

private theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

private theorem contDiff_path (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => path p.1 p.2 i := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => wave p.2 - 1 :=
    (contDiff_wave contDiff_snd).sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => angle p.1 := contDiff_angle.comp contDiff_fst
  fin_cases i
  · exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (h2.sin.pow 2)).mul h1)
  · exact (Complex.ofRealCLM.contDiff.comp (h2.sin.mul h2.cos)).mul h1

/-- The zero of the first component of the path. -/
private theorem path_eq_zero {t z : ℝ} (h : path t z 0 = 0) :
    t = 1 / 2 ∧ ∃ n : ℤ, z = 1 / 2 + n := by
  have h1 : (((1 - sin (angle t) ^ 2 : ℝ)) : ℂ) = -((sin (angle t) ^ 2 : ℝ) * wave z) := by
    rw [path, Matrix.cons_val_zero] at h
    push_cast at h ⊢
    linear_combination h
  have h2 : sin (angle t) ^ 2 = 1 / 2 := by
    have h3 := congrArg norm h1
    rw [norm_neg, norm_mul, norm_wave, Complex.norm_real, Complex.norm_real,
      norm_of_nonneg (by linarith [sin_sq_le_one (angle t)]), norm_of_nonneg (sq_nonneg _)] at h3
    linarith
  refine ⟨?_, ?_⟩
  · have h3 : cos (π * smoothTransition (3 * t - 1)) = cos (π / 2) := by
      rw [show π * smoothTransition (3 * t - 1) = 2 * angle t by rw [angle]; ring, cos_two_mul',
        cos_sq', h2, cos_pi_div_two]
      norm_num
    have h4 := injOn_cos ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
      mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩
        ⟨by positivity, by linarith [pi_pos]⟩ h3
    have h5 := Skein.eq_half_of_smoothTransition (x := 3 * t - 1)
      (mul_left_cancel₀ pi_ne_zero (h4.trans (by ring)))
    linarith
  · rw [h2] at h1
    have h3 : wave (z - 1 / 2) = 1 := by
      have h4 : wave (1 / 2) = -1 := by
        rw [wave, show 2 * π * (1 / 2) = π by ring, Complex.exp_pi_mul_I]
      have h5 := wave_add (z - 1 / 2) (1 / 2)
      rw [sub_add_cancel, h4] at h5
      push_cast at h1
      linear_combination h5 - 2 * h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
    refine ⟨n, ?_⟩
    have h4 : ((2 * π * (z - 1 / 2) : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by push_cast; ring))
    have h5 := mul_left_cancel₀ (by positivity) (Complex.ofReal_injective h4)
    linarith

/-- The path, continued over the plane. -/
private def spiral (i : Fin 2) (t z : ℝ) : ℂ := wave (⌊t⌋ * z) * path (Int.fract t) z i

private theorem spiral_add (i : Fin 2) (t z : ℝ) (m n : ℤ) :
    spiral i (t + m) (z + n) = wave (m * z) * spiral i t z := by
  have h : ((⌊t⌋ + m : ℤ) : ℝ) * (z + n) = m * z + ⌊t⌋ * z + ((⌊t⌋ + m) * n : ℤ) := by
    push_cast
    ring
  rw [spiral, spiral, Int.floor_add_intCast, Int.fract_add_intCast, path_add_int, h, wave_add_int,
    wave_add, mul_assoc]

private theorem spiral_eq (i : Fin 2) {t : ℝ} {n : ℤ} (ht : t ∈ Ioo (n - 1 / 3 : ℝ) (n + 1))
    (z : ℝ) : spiral i t z = wave (n * z) * path (t - n) z i := by
  rcases le_or_gt (n : ℝ) t with h | h
  · have h1 : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨h, ht.2⟩
    rw [spiral, Int.fract, h1]
  · have h1 : ⌊t⌋ = n - 1 := Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith [ht.1])
    rw [spiral, Int.fract, h1, path_of_nonpos z (by linarith : t - n ≤ 1 / 3),
      path_of_one_le z (by push_cast; linarith [ht.1])]
    fin_cases i
    · simp [← wave_add, sub_mul]
    · simp

private theorem contDiff_spiral (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => spiral i p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have h1 : p.1 ∈ Ioo (⌊p.1⌋ - 1 / 3 : ℝ) (⌊p.1⌋ + 1) :=
    ⟨by linarith [Int.floor_le p.1], Int.lt_floor_add_one p.1⟩
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 - ⌊p.1⌋, q.2) := by fun_prop
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => wave (⌊p.1⌋ * q.2) :=
    contDiff_wave (contDiff_const.mul contDiff_snd)
  refine (h3.mul ((contDiff_path i).comp h2)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h1)] with q hq
  exact spiral_eq i hq q.2

private theorem sum_spiral (t z : ℝ) : ∑ i, ‖spiral i t z‖ ^ 2 = 1 := by
  simp only [spiral, norm_mul, norm_wave, one_mul]
  exact sum_path _ _

private theorem wave_half : wave (1 / 2) = -1 := by
  rw [wave, show 2 * π * (1 / 2) = π by ring, Complex.exp_pi_mul_I]

private theorem angle_half : angle (1 / 2) = π / 4 := by
  rw [angle, show 3 * (1 / 2) - 1 = (1 / 2 : ℝ) by norm_num, Skein.smoothTransition_half]
  ring

private theorem hasDerivAt_angle : HasDerivAt angle (3 * π) (1 / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have h2 : HasDerivAt smoothTransition 2 (3 * (1 / 2) - 1) := by
    rw [show 3 * (1 / 2) - 1 = (1 / 2 : ℝ) by norm_num]
    exact Skein.hasDerivAt_smoothTransition_half
  exact ((h2.comp (1 / 2) h1).const_mul (π / 2)).congr_deriv (by ring)

private theorem spiral_half (z : ℝ) : spiral 0 (1 / 2) z = (1 + wave z) / 2 ∧
    spiral 1 (1 / 2) z = (wave z - 1) / 2 := by
  have h (i : Fin 2) := spiral_eq i (t := 1 / 2) (n := 0) (by norm_num) z
  have h1 : (1 / 2 - (0 : ℤ) : ℝ) = 1 / 2 := by norm_num
  have h2 : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_self_sqrt zero_le_two]
    norm_num
  rw [h, h, h1, Int.cast_zero, zero_mul, ← Int.cast_zero, wave_int]
  simp only [path, angle_half, sin_pi_div_four, cos_pi_div_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, pow_two, Complex.ofReal_mul, h2]
  constructor <;> ring

/-- The derivative at the zero of the first component, in the first direction. -/
private theorem hasDerivAt_first : HasDerivAt (fun s : ℝ => conj (spiral 0 (1 / 2 + s) (1 / 2)) *
    spiral 1 (1 / 2 + s) (1 / 2)) (6 * π : ℝ) 0 := by
  have h1 : HasDerivAt (fun s => 2 * angle (1 / 2 + s)) (2 * (3 * π)) 0 :=
    (HasDerivAt.comp_const_add (1 / 2) 0 (by simpa using hasDerivAt_angle)).const_mul 2
  have h2 : 2 * angle (1 / 2 + 0) = π / 2 := by
    rw [add_zero, angle_half]
    ring
  have h3 := ((h1.cos.mul h1.sin).neg).ofReal_comp
  simp only [h2, sin_pi_div_two, cos_pi_div_two] at h3
  refine (h3.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq ?_
  have h4 : ContinuousAt (fun s : ℝ => 1 / 2 + s) 0 := by fun_prop
  filter_upwards [h4.preimage_mem_nhds (isOpen_Ioo.mem_nhds
    (by norm_num : (1 / 2 + 0 : ℝ) ∈ Ioo ((0 : ℤ) - 1 / 3 : ℝ) ((0 : ℤ) + 1)))] with s hs
  have h5 : (1 / 2 + s - (0 : ℤ) : ℝ) = 1 / 2 + s := by simp
  rw [spiral_eq 0 hs, spiral_eq 1 hs, h5, Int.cast_zero, zero_mul, ← Int.cast_zero, wave_int]
  simp only [path, wave_half, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, map_add, map_one,
    map_mul, map_sub, map_neg, Complex.conj_ofReal, Pi.neg_apply, Pi.mul_apply, cos_two_mul',
    sin_two_mul]
  push_cast
  linear_combination 2 * Complex.sin (angle (1 / 2 + s)) * Complex.cos (angle (1 / 2 + s)) *
    Complex.sin_sq_add_cos_sq (angle (1 / 2 + s))

/-- The derivative at the zero of the first component, in the second direction. -/
private theorem hasDerivAt_second : HasDerivAt (fun s : ℝ => conj (spiral 0 (1 / 2) (1 / 2 + s)) *
    spiral 1 (1 / 2) (1 / 2 + s)) (-(π * Complex.I)) 0 := by
  have h1 : HasDerivAt (fun s => 2 * π * (1 / 2 + s)) (2 * π) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).const_mul (2 * π)).congr_deriv (mul_one _)
  have h2 := (h1.sin.div_const 2).ofReal_comp.mul_const Complex.I
  rw [show 2 * π * (1 / 2 + 0) = π by ring, cos_pi] at h2
  refine (h2.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h3 : wave (1 / 2 + s) =
      cos (2 * π * (1 / 2 + s)) + sin (2 * π * (1 / 2 + s)) * Complex.I := by
    rw [wave, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h4 := conj_wave_mul (1 / 2 + s)
  simp only [(spiral_half _).1, (spiral_half _).2, map_div₀, map_add, map_one, map_ofNat]
  rw [h3] at h4 ⊢
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at h4 ⊢
  push_cast at h4 ⊢
  linear_combination h4 / 4

/-- The sections whose lifts to the plane are the components of the path. -/
private def torusPair (c : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (q : FlatTorus 2) : ℂ :=
  wave (lift q 0 * (c 1 - torusCoord 0 1 q)) * spiral i (lift q 0 - c 0) (lift q 1 - c 1)

private theorem torusPair_proj (c : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (y : EuclideanSpace ℝ (Fin 2)) : torusPair c i (proj y) =
      wave (y 0 * (c 1 - torusCoord 0 1 (proj y))) * spiral i (y 0 - c 0) (y 1 - c 1) := by
  choose m hm using proj_eq_proj_iff.1 (proj_lift (proj y)).symm
  obtain ⟨n, hn⟩ := exists_torusCoord_proj 0 1 y
  have h (i : Fin 2) : lift (proj y) i - c i = y i - c i + m i := by linarith [hm i]
  rw [torusPair, h, h, spiral_add, ← mul_assoc, ← wave_add, ← wave_add_int (y 0 * _) (-(m 0 * n)),
    hn]
  congr 2
  push_cast
  linear_combination (c 1 - (y 1 + n)) * hm 0

/-- **The line of the line bundle over the torus** is dual to any point. -/
theorem exists_squareLine_pair (a : FlatTorus 2) : ∃ f : Fin 2 → FlatTorus 2 → ℂ,
    (∀ i, squareLine.toMetricBundle.IsSmooth (f i)) ∧ (∀ y, ∑ i, ‖f i y‖ ^ 2 = 1) ∧
      IsLineOf (𝓡 2) {a} (lineOf f) := by
  obtain ⟨x, rfl⟩ := proj_surjective a
  set c : EuclideanSpace ℝ (Fin 2) := x - WithLp.toLp 2 fun _ => 1 / 2
  have hs (i : Fin 2) : squareLine.toMetricBundle.IsSmooth (torusPair c i) := by
    refine MetricBundle.isSmooth_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := proj_surjective q
    obtain ⟨k, hk⟩ := squareTorus.exists_mem_source (proj x)
    obtain ⟨m, hm⟩ := eventually_torusCoord_proj hk 0
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => m * y 1 + c 1 * y 0 := by fun_prop
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => (y 0 - c 0, y 1 - c 1) := by fun_prop
    have h3 := (contDiff_wave h1).mul ((contDiff_spiral i).comp h2)
    refine ⟨k, hk, contMDiffAt_of_proj (h3.contDiffAt.congr_of_eventuallyEq ?_)⟩
    filter_upwards [hm] with y hy
    obtain ⟨n, hn⟩ := exists_torusCoord_proj 0 1 y
    have h4 : squareLine.toMetricBundle.read k (torusPair c i) (proj y) =
        wave (torusCoord k 0 (proj y) * torusCoord 0 1 (proj y)) * torusPair c i (proj y) := by
      refine (congrArg (fun u : Circle => (u : ℂ) * torusPair c i (proj y))
        (phase_squareLine k (proj y))).trans ?_
      rw [Circle.coe_exp, wave, mul_assoc (2 * π)]
    have h5 : (y 0 + m) * (y 1 + n) + y 0 * (c 1 - (y 1 + n)) =
        m * y 1 + c 1 * y 0 + (m * n : ℤ) := by
      push_cast
      ring
    refine h4.trans ?_
    rw [torusPair_proj, ← mul_assoc, ← wave_add, hy, hn, h5, wave_add_int]
    rfl
  have hn (y : FlatTorus 2) : ∑ i, ‖torusPair c i y‖ ^ 2 = 1 := by
    simp only [torusPair, norm_mul, norm_wave, one_mul]
    exact sum_spiral _ _
  have hP (y : EuclideanSpace ℝ (Fin 2)) : lineOf (torusPair c) (proj y) 0 1 =
      conj (spiral 0 (y 0 - c 0) (y 1 - c 1)) * spiral 1 (y 0 - c 0) (y 1 - c 1) := by
    show conj (torusPair c 0 (proj y)) * torusPair c 1 (proj y) = _
    rw [torusPair_proj, torusPair_proj, map_mul]
    linear_combination conj (spiral 0 (y 0 - c 0) (y 1 - c 1)) * spiral 1 (y 0 - c 0) (y 1 - c 1) *
      conj_wave_mul (y 0 * (c 1 - torusCoord 0 1 (proj y)))
  have hc (i : Fin 2) : x i - c i = 1 / 2 := by simp [c]
  refine ⟨torusPair c, hs, hn, (LineBundle.isOfLine hs hn).isLineField, fun q => ?_, fun q hq => ?_⟩
  · have h1 : lineOf (torusPair c) q 0 0 = 0 ↔ torusPair c 0 q = 0 := by
      show conj (torusPair c 0 q) * torusPair c 0 q = 0 ↔ _
      rw [mul_eq_zero, map_eq_zero, or_self]
    rw [h1, mem_singleton_iff]
    obtain ⟨y, rfl⟩ := proj_surjective q
    rw [torusPair_proj]
    constructor
    · intro h
      obtain ⟨h2, n, h3⟩ := path_eq_zero ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left
        (Complex.exp_ne_zero _))).resolve_left (Complex.exp_ne_zero _))
      rw [Int.fract] at h2
      refine proj_eq_proj_iff.2 (Fin.forall_fin_two.2 ⟨⟨-⌊y 0 - c 0⌋, ?_⟩, -n, ?_⟩)
      · push_cast
        linarith [hc 0]
      · push_cast
        linarith [hc 1]
    · intro h
      rw [← torusPair_proj, h, torusPair_proj, hc, hc, (spiral_half _).1, wave_half]
      simp
  · obtain rfl : q = proj x := hq
    set G : EuclideanSpace ℝ (Fin 2) → ℂ := (fun y => lineOf (torusPair c) y 0 1) ∘ proj
    have hG : DifferentiableAt ℝ G x := (mdifferentiableAt_proj_iff _ x).1
      (((LineBundle.isOfLine hs hn).isLineField.contMDiff 0 1 (proj x)).mdifferentiableAt (by simp))
    have hx (j i : Fin 2) (s : ℝ) : (x + s • EuclideanSpace.single j 1 :
        EuclideanSpace ℝ (Fin 2)) i - c i = if i = j then 1 / 2 + s else 1 / 2 := by
      by_cases h : i = j
      · simp [← hc i, h]
        ring
      · simp [← hc i, h]
    have hd {j : Fin 2} {w : ℂ} (h : HasDerivAt (fun s : ℝ => lineOf (torusPair c)
        (proj (x + s • EuclideanSpace.single j 1)) 0 1) w 0) :
          fderiv ℝ G x (EuclideanSpace.single j 1) = w :=
      hG.lineDeriv_eq_fderiv.symm.trans (HasLineDerivAt.lineDeriv h)
    simp only [hP, hx] at hd
    intro w
    refine ⟨((w.re / (6 * π)) • EuclideanSpace.single 0 1 -
      (w.im / π) • EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)),
        (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => A _)
          (mfderiv_proj_eq_fderiv _ x)).trans ((map_sub (fderiv ℝ G x) _ _).trans ?_)⟩
    rw [map_smul, map_smul, hd (j := 0) (by simpa using hasDerivAt_first),
      hd (j := 1) (by simpa using hasDerivAt_second)]
    apply Complex.ext <;> simp

end FurtherProofs.InstantonKnot
