/-
Invariant line fields near an isometric circle.
-/
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Invariant line fields near an isometric circle

The map `z ↦ q + w / (z - p)` is the general Möbius transformation that moves `∞`; `p` is its
pole, `q` the image of `∞` and `r = √‖w‖` the radius of its isometric circle.  The phase of its
derivative turns twice around the unit circle along every circle about `p`, so a Beltrami
differential `μ` invariant under it cannot be close to a slowly varying function `f` of modulus one
on the two discs of radius comparable with `r` about `p` and `q`.

## Main results

* `Kleinian.LineField.area_le_lintegral`: the inequality for one transformation.
* `Kleinian.LineField.sq_norm_sub_le_loss`: the squared distance is bounded by the loss
  `1 - Re (μ conj f)` that appears in the Poincaré series inequality.
-/

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal MatrixGroups

noncomputable section

namespace Kleinian.LineField

/-- The Möbius map with pole `p` taking `∞` to `q`, of isometric radius `√‖w‖`. -/
def poleMap (p q w z : ℂ) : ℂ := q + w / (z - p)

/-- The factor `conj g' / g'` of the derivative `g' = -w / (z - p) ^ 2` of `poleMap p q w`, by
which that map pulls back Beltrami differentials. -/
def phase (p w z : ℂ) : ℂ := conj w / w * ((z - p) / conj (z - p)) ^ 2

/-- The closed annulus between the isometric circle of radius `r` and the circle of twice its
radius. -/
def ring' (p : ℂ) (r : ℝ) : Set ℂ := closedBall p (2 * r) \ ball p r

variable {p q w : ℂ} {r : ℝ}

/-- A point of the annulus has distance between `r` and `2 r` from the centre. -/
theorem mem_ring' {z : ℂ} : z ∈ ring' p r ↔ r ≤ ‖z - p‖ ∧ ‖z - p‖ ≤ 2 * r := by
  rw [ring', Set.mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm, not_lt, and_comm]

/-- The annulus is measurable. -/
theorem measurableSet_ring' : MeasurableSet (ring' p r) :=
  measurableSet_closedBall.diff measurableSet_ball

/-- The area of the annulus is three times that of the inner disc. -/
theorem volume_ring' (hr : 0 < r) :
    volume (ring' p r) = ENNReal.ofReal (3 * Real.pi * r ^ 2) := by
  rw [ring', measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, Complex.volume_closedBall,
    Complex.volume_ball, ← ENNReal.sub_mul (fun _ _ => ENNReal.coe_ne_top),
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul']
  · congr 1
    simp only [NNReal.coe_real_pi]
    ring
  · exact NNReal.coe_nonneg _

/-- The phase has modulus one away from the pole. -/
theorem norm_phase (hw : w ≠ 0) {z : ℂ} (hz : z ≠ p) : ‖phase p w z‖ = 1 := by
  have h1 : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw
  have h2 : (‖z - p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  have h3 : ‖conj z - conj p‖ = ‖z - p‖ := by rw [← map_sub, Complex.norm_conj]
  simp [phase, h1, h2, h3]

/-- The phase averages to zero on every annulus about the pole, by symmetry under an eighth of a
turn, which changes its sign. -/
theorem setIntegral_phase : ∫ z in ring' p r, phase p w z = 0 := by
  set a : Circle := Circle.exp (Real.pi / 4) with ha
  have hsq : (a : ℂ) ^ 2 = I := by
    rw [ha, Circle.coe_exp, ← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast; ring
  have hconj : conj (a : ℂ) = (a : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  set T : ℂ → ℂ := fun z => p + rotation a (z + -p) with hT
  have hmp : MeasurePreserving T volume volume :=
    ((measurePreserving_add_left volume p).comp (rotation a).measurePreserving).comp
      (measurePreserving_add_right volume (-p))
  have hemb : MeasurableEmbedding T :=
    ((measurableEmbedding_addLeft p).comp (rotation a).toHomeomorph.measurableEmbedding).comp
      (measurableEmbedding_addRight (-p))
  have hpre : T ⁻¹' ring' p r = ring' p r := by
    ext z
    simp [hT, mem_ring', rotation_apply, ← sub_eq_add_neg, Circle.norm_coe]
  have hphase : ∀ z, phase p w (T z) = -phase p w z := by
    intro z
    have h2 : ((a : ℂ) * (z - p) / ((a : ℂ)⁻¹ * conj (z - p))) ^ 2 =
        (a : ℂ) ^ 2 * (a : ℂ) ^ 2 * ((z - p) / conj (z - p)) ^ 2 := by
      rw [mul_div_mul_comm, div_inv_eq_mul]
      ring
    simp only [phase, hT, rotation_apply, add_sub_cancel_left, ← sub_eq_add_neg, map_mul, hconj,
      h2, hsq, I_mul_I]
    ring
  have h := hmp.setIntegral_preimage_emb hemb (phase p w) (ring' p r)
  rw [hpre] at h
  simp only [hphase, integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- The phase is measurable. -/
theorem measurable_phase : Measurable (phase p w) := by
  unfold phase
  fun_prop

/-- The phase is at mean square distance at least `√2` from one on the annulus. -/
theorem lintegral_phase_sub_one (hw : w ≠ 0) (hr : 0 < r) :
    ∫⁻ z in ring' p r, ENNReal.ofReal (‖phase p w z - 1‖ ^ 2) =
      ENNReal.ofReal (6 * Real.pi * r ^ 2) := by
  have hne : ∀ z ∈ ring' p r, z ≠ p := fun z hz h => by
    have := (mem_ring'.1 hz).1
    rw [h, sub_self, norm_zero] at this
    linarith
  have hpt : ∀ z ∈ ring' p r, ‖phase p w z - 1‖ ^ 2 = 2 - 2 * (phase p w z).re := by
    intro z hz
    have h1 := norm_phase hw (hne z hz)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, h1]
    simp; ring
  have hfin : volume (ring' p r) ≠ ⊤ := by rw [volume_ring' hr]; exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn (phase p w) (ring' p r) :=
    Measure.integrableOn_of_bounded (M := 1) hfin measurable_phase.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ring').2
        (ae_of_all _ fun z hz => (norm_phase hw (hne z hz)).le))
  have hre : ∫ z in ring' p r, (phase p w z).re = 0 := by
    have := (Complex.reCLM).integral_comp_comm hint
    simpa [setIntegral_phase] using this
  have hint2 : Integrable (fun z => 2 - 2 * (phase p w z).re) (volume.restrict (ring' p r)) :=
    (integrableOn_const hfin).sub ((hint.re).const_mul 2)
  rw [setLIntegral_congr_fun measurableSet_ring' (fun z hz => by rw [hpt z hz]),
    ← ofReal_integral_eq_lintegral_ofReal hint2
      ((ae_restrict_iff' measurableSet_ring').2 (ae_of_all _ fun z hz => by
        simp only [Pi.zero_apply]; rw [← hpt z hz]; positivity))]
  have hc : Integrable (fun _ : ℂ => (2 : ℝ)) (volume.restrict (ring' p r)) :=
    integrableOn_const hfin
  have hre' : Integrable (fun z => (phase p w z).re) (volume.restrict (ring' p r)) := hint.re
  rw [integral_sub hc (hre'.const_mul 2), integral_const_mul]
  simp only [setIntegral_const, smul_eq_mul]
  erw [hre]
  rw [measureReal_def, volume_ring' hr, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  ring

/-- On the annulus the map lands in the disc of radius `r` about `q`, and its Jacobian is at
least one sixteenth. -/
theorem poleMap_mem (hr : 0 < r) (hwr : ‖w‖ = r ^ 2) {z : ℂ} (hz : z ∈ ring' p r) :
    poleMap p q w z ∈ closedBall q r ∧ 1 / 16 ≤ normSq (-w / (z - p) ^ 2) := by
  obtain ⟨h1, h2⟩ := mem_ring'.1 hz
  have h0 : 0 < ‖z - p‖ := lt_of_lt_of_le hr h1
  constructor
  · rw [mem_closedBall, dist_eq_norm, poleMap, add_sub_cancel_left, norm_div, hwr,
      div_le_iff₀ h0]
    nlinarith
  · rw [Complex.normSq_eq_norm_sq, norm_div, norm_neg, hwr, norm_pow, div_pow,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    calc 1 * (‖z - p‖ ^ 2) ^ 2 ≤ 1 * ((2 * r) ^ 2) ^ 2 := by gcongr
      _ = (r ^ 2) ^ 2 * 16 := by ring

/-- A function composed with the map integrates over the annulus to at most sixteen times its
integral over the disc of radius `r` about `q`. -/
theorem lintegral_comp_poleMap (hr : 0 < r) (hwr : ‖w‖ = r ^ 2) (h : ℂ → ℝ≥0∞) :
    ∫⁻ z in ring' p r, h (poleMap p q w z) ≤ 16 * ∫⁻ z in closedBall q r, h z := by
  have hw : w ≠ 0 := norm_pos_iff.1 (by rw [hwr]; positivity)
  have hne : ∀ z ∈ ring' p r, z - p ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_lt_of_le hr (mem_ring'.1 hz).1)
  have hderiv : ∀ z ∈ ring' p r, HasDerivAt (poleMap p q w) (-w / (z - p) ^ 2) z := by
    intro z hz
    have h0 := ((hasDerivAt_id' z).sub_const p).inv (hne z hz)
    exact (((h0.const_mul w).const_add q).congr_deriv (by ring)).congr_of_eventuallyEq
      (.of_forall fun x => by simp [poleMap, div_eq_mul_inv])
  have hinj : InjOn (poleMap p q w) (ring' p r) := by
    intro x hx y hy hxy
    simp only [poleMap, add_right_inj] at hxy
    rw [div_eq_div_iff (hne x hx) (hne y hy)] at hxy
    linear_combination -(mul_left_cancel₀ hw hxy)
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ring'
    (fun z hz => ((hderiv z hz).complexToReal_fderiv).hasFDerivWithinAt) hinj h
  calc ∫⁻ z in ring' p r, h (poleMap p q w z)
      ≤ ∫⁻ z in ring' p r, 16 * (ENNReal.ofReal
          |((-w / (z - p) ^ 2) • (1 : ℂ →L[ℝ] ℂ)).det| * h (poleMap p q w z)) := by
        refine setLIntegral_mono' measurableSet_ring' fun z hz => ?_
        have hdet : ((-w / (z - p) ^ 2) • (1 : ℂ →L[ℝ] ℂ)).det = normSq (-w / (z - p) ^ 2) := by
          rw [← Algebra.norm_complex_apply, Algebra.norm_apply, ContinuousLinearMap.det]
          congr 1
        rw [hdet, abs_of_nonneg (normSq_nonneg _), ← mul_assoc]
        refine le_mul_of_one_le_left' ?_
        rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ENNReal.one_le_ofReal]
        linarith [(poleMap_mem (q := q) hr hwr hz).2]
    _ = 16 * ∫⁻ z in poleMap p q w '' ring' p r, h z := by
        rw [lintegral_const_mul' _ _ (by norm_num), key]
    _ ≤ 16 * ∫⁻ z in closedBall q r, h z := by
        gcongr
        rintro _ ⟨z, hz, rfl⟩
        exact (poleMap_mem hr hwr hz).1

/-- **The inequality for one transformation.**  Let `μ` be invariant under `poleMap p q w` and
let `f` have modulus one and be `s⁻¹`-Lipschitz on a set containing the two discs about `p` and
`q`.  If `3 r + |p - q| ≤ s / 4`, the squared distance between `μ` and `f` has integral at least a
fixed multiple of `r ^ 2` on those discs. -/
theorem area_le_lintegral {μ f : ℂ → ℂ} {B : Set ℂ} {s : ℝ} (hr : 0 < r) (hwr : ‖w‖ = r ^ 2)
    (hμ : Measurable μ) (hf : Measurable f) (hs : 0 < s) (hf1 : ∀ z ∈ B, ‖f z‖ = 1)
    (hlip : ∀ x ∈ B, ∀ y ∈ B, ‖f x - f y‖ ≤ ‖x - y‖ / s)
    (hinv : ∀ᵐ z, μ (poleMap p q w z) * phase p w z = μ z)
    (hBp : closedBall p (2 * r) ⊆ B) (hBq : closedBall q r ⊆ B)
    (hsmall : 3 * r + ‖p - q‖ ≤ s / 4) :
    ENNReal.ofReal (4 * r ^ 2) ≤
      4 * (∫⁻ z in closedBall p (2 * r), ENNReal.ofReal (‖μ z - f z‖ ^ 2)) +
        64 * ∫⁻ z in closedBall q r, ENNReal.ofReal (‖μ z - f z‖ ^ 2) := by
  set e : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖μ z - f z‖ ^ 2) with he
  have hem : Measurable e := ((hμ.sub hf).norm.pow_const 2).ennreal_ofReal
  have hw : w ≠ 0 := norm_pos_iff.1 (by rw [hwr]; positivity)
  have hp : p ∈ B := hBp (mem_closedBall_self (by linarith))
  set δ : ℝ := 8 * ((3 * r + ‖p - q‖) / s) ^ 2 with hδ
  have hpt : ∀ᵐ z ∂volume.restrict (ring' p r), ENNReal.ofReal (‖phase p w z - 1‖ ^ 2) ≤
      4 * e z + 4 * e (poleMap p q w z) + ENNReal.ofReal δ := by
    rw [ae_restrict_iff' measurableSet_ring']
    filter_upwards [hinv] with z hzinv hz
    obtain ⟨hq', -⟩ := poleMap_mem (q := q) hr hwr hz
    obtain ⟨h1, h2⟩ := mem_ring'.1 hz
    set g := poleMap p q w z with hg
    have hzB : z ∈ B := hBp (by rw [mem_closedBall, dist_eq_norm]; exact h2)
    have hξ : ‖phase p w z‖ = 1 := norm_phase hw (fun h => by
      rw [h, sub_self, norm_zero] at h1; linarith)
    set ξ := phase p w z
    have hLz : ‖f z - f p‖ ≤ (3 * r + ‖p - q‖) / s :=
      (hlip z hzB p hp).trans (by gcongr; linarith [norm_nonneg (p - q)])
    have hLg : ‖f p - f g‖ ≤ (3 * r + ‖p - q‖) / s := by
      refine (hlip p hp g (hBq hq')).trans ?_
      gcongr
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hq'
      linarith [norm_sub_le_norm_sub_add_norm_sub p q g]
    have hsplit : f p * (ξ - 1) =
        ξ * (f p - f g) + ξ * (f g - μ g) + (μ z - f z) + (f z - f p) := by
      rw [← hzinv]; ring
    have hkey : ‖ξ - 1‖ ≤ ‖f p - f g‖ + ‖μ g - f g‖ + ‖μ z - f z‖ + ‖f z - f p‖ := by
      calc ‖ξ - 1‖ = ‖f p * (ξ - 1)‖ := by rw [norm_mul, hf1 p hp, one_mul]
        _ ≤ _ := by
          rw [hsplit]
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hξ, one_mul, one_mul, norm_sub_rev (f g) (μ g)]
    have hreal : ‖ξ - 1‖ ^ 2 ≤ 4 * ‖μ z - f z‖ ^ 2 + 4 * ‖μ g - f g‖ ^ 2 + δ := by
      have hsum := pow_le_pow_left₀ (norm_nonneg _) hkey 2
      have ha := pow_le_pow_left₀ (norm_nonneg _) hLz 2
      have hb := pow_le_pow_left₀ (norm_nonneg _) hLg 2
      nlinarith [sq_nonneg (‖f p - f g‖ - ‖μ g - f g‖), sq_nonneg (‖μ z - f z‖ - ‖f z - f p‖),
        sq_nonneg (‖f p - f g‖ + ‖μ g - f g‖ - (‖μ z - f z‖ + ‖f z - f p‖))]
    calc ENNReal.ofReal (‖ξ - 1‖ ^ 2)
        ≤ ENNReal.ofReal (4 * ‖μ z - f z‖ ^ 2 + 4 * ‖μ g - f g‖ ^ 2 + δ) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = 4 * e z + 4 * e g + ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          simp [he]
  have hI := lintegral_mono_ae hpt
  rw [lintegral_phase_sub_one hw hr, lintegral_add_right _ measurable_const,
    lintegral_add_left (hem.const_mul 4), lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num), setLIntegral_const, volume_ring' hr,
    ← ENNReal.ofReal_mul (by positivity)] at hI
  have hA : ∫⁻ z in ring' p r, e z ≤ ∫⁻ z in closedBall p (2 * r), e z :=
    lintegral_mono_set sdiff_subset
  have hC : ∫⁻ z in ring' p r, e (poleMap p q w z) ≤ 16 * ∫⁻ z in closedBall q r, e z :=
    lintegral_comp_poleMap hr hwr e
  have hδle : δ * (3 * Real.pi * r ^ 2) ≤ 3 / 2 * (Real.pi * r ^ 2) := by
    have h14 : (3 * r + ‖p - q‖) / s ≤ 1 / 4 := by rw [div_le_iff₀ hs]; linarith
    have := pow_le_pow_left₀ (by positivity) h14 2
    nlinarith [mul_nonneg Real.pi_nonneg (sq_nonneg r)]
  have hI' : ENNReal.ofReal (6 * Real.pi * r ^ 2) ≤
      (4 * ∫⁻ z in closedBall p (2 * r), e z) + 64 * (∫⁻ z in closedBall q r, e z) +
        ENNReal.ofReal (3 / 2 * (Real.pi * r ^ 2)) := by
    refine hI.trans (add_le_add (add_le_add (by gcongr) ?_) (ENNReal.ofReal_le_ofReal hδle))
    calc 4 * ∫⁻ z in ring' p r, e (poleMap p q w z)
        ≤ 4 * (16 * ∫⁻ z in closedBall q r, e z) := by gcongr
      _ = _ := by rw [← mul_assoc]; norm_num
  have hsub : ENNReal.ofReal (6 * Real.pi * r ^ 2) - ENNReal.ofReal (3 / 2 * (Real.pi * r ^ 2)) ≤
      4 * (∫⁻ z in closedBall p (2 * r), e z) + 64 * ∫⁻ z in closedBall q r, e z :=
    tsub_le_iff_right.2 hI'
  refine le_trans ?_ hsub
  rw [← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.two_le_pi, sq_nonneg r])

/-- For `‖μ‖ ≤ 1` and `‖f‖ = 1` the squared distance is at most twice the loss. -/
theorem sq_norm_sub_le_loss {μ f : ℂ} (hμ : ‖μ‖ ≤ 1) (hf : ‖f‖ = 1) :
    ‖μ - f‖ ^ 2 ≤ 2 * (1 - (μ * conj f).re) := by
  have h1 : ‖μ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hμ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hf]
  nlinarith

/-- A matrix with non-zero lower left entry `c` acts away from its pole `-d / c` as `poleMap` with
`q = a / c` and `w = -1 / c ^ 2`. -/
theorem poleMap_eq_div (g : SL(2, ℂ)) (hc : g 1 0 ≠ 0) {z : ℂ} (hz : g 1 0 * z + g 1 1 ≠ 0) :
    poleMap (-g 1 1 / g 1 0) (g 0 0 / g 1 0) (-1 / g 1 0 ^ 2) z =
      (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hz' : z - -g 1 1 / g 1 0 = (g 1 0 * z + g 1 1) / g 1 0 := by field_simp; ring
  rw [poleMap, hz', div_div_eq_mul_div]
  field_simp
  linear_combination hdet

/-- The phase of `poleMap` for the data of a matrix is the Beltrami factor `conj g' / g'` of its
derivative `g' z = 1 / (c z + d) ^ 2`. -/
theorem phase_eq_conj_div (g : SL(2, ℂ)) (hc : g 1 0 ≠ 0) {z : ℂ}
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    phase (-g 1 1 / g 1 0) (-1 / g 1 0 ^ 2) z =
      conj (1 / (g 1 0 * z + g 1 1) ^ 2) / (1 / (g 1 0 * z + g 1 1) ^ 2) := by
  have hz' : z - -g 1 1 / g 1 0 = (g 1 0 * z + g 1 1) / g 1 0 := by field_simp; ring
  have hc' : conj (g 1 0) ≠ 0 := (map_ne_zero _).2 hc
  have hd' : conj (g 1 0 * z + g 1 1) ≠ 0 := (map_ne_zero _).2 hz
  rw [phase, hz']
  generalize g 1 0 * z + g 1 1 = D at hz hd'
  simp only [map_div₀, map_neg, map_pow, map_one]
  field_simp

end Kleinian.LineField
