/-
The volume of the deformed hyperbolic structures on the complement of the figure-eight knot.
-/
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Longitude
import Canon.Lemmas.FurtherNotions.CuspShape
import Canon.Lemmas.FurtherNotions.FigureEightGeometricBranch
import Canon.Lemmas.FurtherNotions.LogCoordinate
import Canon.Published2.IdealTetrahedron.BlochWigner

/-!
# Two ideal tetrahedra

The complement of the figure-eight knot is glued from two ideal tetrahedra, of shapes `z` and `w`.
The glueing equation is `z (1 - z) w (1 - w) = 1`, the square of the eigenvalue of the meridian is
`w (1 - z)` and that of the longitude is `-z (1 - z)`.  The solutions near the complete structure,
at which both tetrahedra are regular, are functions of `ζ = log (w (1 - z))`.

## Main results

* `FurtherNotions.FigureEightVolume.eventually_gluing`: the solutions of the glueing equation.
* `FurtherNotions.FigureEightVolume.eventually_eq_log`: a logarithm of the eigenvalue of the longitude
  is that of `-z (1 - z)` if the imaginary part of its derivative is positive.
* `FurtherNotions.FigureEightVolume.eventually_volume`: the volume as an integral of this logarithm.
-/

noncomputable section

open Filter Set Metric
open Complex hiding blochWigner
open Published2.IdealTetrahedron (blochWigner)
open FurtherTheory.FigureEightCurve (poly hasDerivAt_poly)
open Knot.FigureEightSurface (sqrtNegThree)
open scoped Topology Real

namespace FurtherNotions.FigureEightVolume

/-- The shape of the regular ideal tetrahedron, `(1 + i √3) / 2`. -/
def regular : ℂ := (1 + sqrtNegThree) / 2

/-- The square root of the polynomial of the curve at `exp ζ`, with the value `-i √3` at `ζ = 0`. -/
def root (ζ : ℂ) : ℂ := -sqrtNegThree * exp (log (poly (exp ζ) / -3) / 2)

/-- The shape of the first tetrahedron. -/
def shape₁ (ζ : ℂ) : ℂ := (1 + exp ζ - exp ζ ^ 2 - root ζ) / (2 * exp ζ)

/-- The shape of the second one. -/
def shape₂ (ζ : ℂ) : ℂ := (exp ζ ^ 2 + exp ζ - 1 - root ζ) / (2 * exp ζ)

/-- The square of `i √3`. -/
theorem sqrtNegThree_sq : sqrtNegThree ^ 2 = -3 := by
  rw [FurtherTheory.FigureEightCurve.sq_sqrtNegThree, poly]
  norm_num

/-- The imaginary part of `i √3` is positive. -/
theorem sqrtNegThree_im : 0 < sqrtNegThree.im := by simp [sqrtNegThree]

/-- The principal logarithms of `z` and of `1 - z` are differentiable if `Im z > 0`. -/
theorem mem_slitPlane_of_im_pos {z : ℂ} (h : 0 < z.im) : z ∈ slitPlane ∧ 1 - z ∈ slitPlane :=
  ⟨mem_slitPlane_iff.2 (.inr h.ne'), mem_slitPlane_iff.2 (.inr (by simpa using h.ne'))⟩

/-- Near `0` the square of the root is the polynomial. -/
theorem eventually_root_sq : ∀ᶠ ζ in 𝓝 0, root ζ ^ 2 = poly (exp ζ) := by
  have h : ContinuousAt (fun ζ => poly (exp ζ)) 0 := by unfold poly; fun_prop
  filter_upwards [h.eventually_ne (y := 0) (by norm_num [poly])] with ζ hζ
  have h1 : poly (exp ζ) / -3 ≠ 0 := div_ne_zero hζ (by norm_num)
  rw [root, mul_pow, neg_sq, sqrtNegThree_sq, ← exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, exp_log h1]
  ring

/-- The derivative of the root at `0`. -/
theorem hasDerivAt_root : HasDerivAt root (-sqrtNegThree) 0 := by
  have h1 := ((hasDerivAt_poly (exp 0)).comp 0 (hasDerivAt_exp 0)).div_const (-3)
  have h2 : (poly ∘ exp) 0 / -3 = 1 := by norm_num [poly]
  have h3 := ((h1.clog (by rw [h2]; exact one_mem_slitPlane)).div_const 2).cexp.const_mul
    (-sqrtNegThree)
  refine h3.congr_deriv ?_
  rw [h2]
  norm_num

/-- The value of the root at `0`. -/
theorem root_zero : root 0 = -sqrtNegThree := by
  rw [root, exp_zero]
  norm_num [poly]

/-- The two shapes at `0`. -/
theorem shape_zero : shape₁ 0 = regular ∧ shape₂ 0 = regular := by
  rw [shape₁, shape₂, root_zero, exp_zero, regular]
  constructor <;> ring

/-- The shapes are differentiable near `0`. -/
theorem eventually_differentiableAt :
    ∀ᶠ ζ in 𝓝 0, DifferentiableAt ℂ shape₁ ζ ∧ DifferentiableAt ℂ shape₂ ζ := by
  have h : ContinuousAt (fun ζ => poly (exp ζ) / -3) 0 := by unfold poly; fun_prop
  have h1 : poly (exp 0) / -3 ∈ slitPlane := by norm_num [poly]
  filter_upwards [h.preimage_mem_nhds (isOpen_slitPlane.mem_nhds h1)] with ζ hζ
  have hp : DifferentiableAt ℂ (fun ζ => poly (exp ζ) / -3) ζ := by unfold poly; fun_prop
  have hr : DifferentiableAt ℂ root ζ := ((hp.clog hζ).div_const 2).cexp.const_mul _
  have h2 : (2 : ℂ) * exp ζ ≠ 0 := mul_ne_zero two_ne_zero (exp_ne_zero _)
  unfold shape₁ shape₂
  exact ⟨by fun_prop (disch := exact h2), by fun_prop (disch := exact h2)⟩

/-- The derivative of the first shape at `0`. -/
theorem hasDerivAt_shape₁ : HasDerivAt shape₁ (-1) 0 := by
  have he := hasDerivAt_exp (0 : ℂ)
  have h := ((((he.const_add 1).fun_sub (he.fun_pow 2)).fun_sub hasDerivAt_root)).fun_div
    (he.const_mul 2) (by simp)
  refine h.congr_deriv ?_
  rw [root_zero, exp_zero]
  norm_num
  ring

/-- **The gluing equations.** The two tetrahedra fit together, `exp ζ` is the square of the
eigenvalue of the meridian, and `-z (1 - z)` is that of the longitude. -/
theorem eventually_gluing : ∀ᶠ ζ in 𝓝 0,
    shape₁ ζ * (1 - shape₁ ζ) * (shape₂ ζ * (1 - shape₂ ζ)) = 1 ∧
      shape₂ ζ * (1 - shape₁ ζ) = exp ζ ∧
      shape₁ ζ * (1 - shape₁ ζ) + shape₂ ζ * (1 - shape₂ ζ) =
        2 + (exp ζ + (exp ζ)⁻¹) - (exp ζ ^ 2 + (exp ζ ^ 2)⁻¹) := by
  filter_upwards [eventually_root_sq] with ζ h
  have hx := exp_ne_zero ζ
  rw [shape₁, shape₂]
  generalize root ζ = R at h
  generalize exp ζ = x at h hx
  rw [poly] at h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (R ^ 2 - (x ^ 2 + x + 1) * (x ^ 2 - 3 * x + 1) - 4 * x - 4 * x ^ 3) * h
  · field_simp
    linear_combination -h
  · field_simp
    linear_combination -2 * h

/-- The regular shape lies on the unit circle, in the upper half-plane, and `1 - z` is its complex
conjugate. -/
theorem regular_spec : 0 < regular.im ∧ 1 - regular = starRingEnd ℂ regular ∧ ‖regular‖ = 1 := by
  have h : (regular : ℂ) = ⟨1 / 2, √3 / 2⟩ := by
    apply Complex.ext <;> simp [regular, sqrtNegThree]
  refine ⟨by rw [h]; simp, ?_, ?_⟩
  · rw [h]
    apply Complex.ext
    · simp
      norm_num
    · simp
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, normSq_apply, h]
    have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    simp only
    linear_combination h3 / 4

/-- The logarithms of the regular shape and of its complex conjugate have the sum `0`. -/
theorem log_regular : log regular + log (1 - regular) = 0 := by
  obtain ⟨him, hc, hn⟩ := regular_spec
  rw [hc, log_conj _ fun h => him.ne' (arg_eq_pi_iff.1 h).2, add_conj, log_re, hn, Real.log_one,
    mul_zero, ofReal_zero]

/-- A continuous logarithm of `1` that vanishes at `0` vanishes near `0`. -/
theorem eventually_eq_zero {a : ℂ → ℂ} (ha : ContinuousAt a 0) (h0 : a 0 = 0)
    (h : ∀ᶠ ζ in 𝓝 0, exp (a ζ) = 1) : ∀ᶠ ζ in 𝓝 0, a ζ = 0 := by
  have h1 : ∀ᶠ ζ in 𝓝 0, |(a ζ).im| < π := (continuous_im.continuousAt.comp ha).abs.eventually
    (gt_mem_nhds (by simpa [h0] using Real.pi_pos))
  filter_upwards [h, h1] with ζ h2 h3
  rw [abs_lt] at h3
  rw [← log_exp h3.1 h3.2.le, h2, log_one]

/-- **The logarithms.** Near `0` the logarithms of `z`, `1 - z`, `w`, `1 - w` have the sum `0`, and
those of `w` and `1 - z` have the sum `ζ`. -/
theorem eventually_log : ∀ᶠ ζ in 𝓝 0, (0 < (shape₁ ζ).im ∧ 0 < (shape₂ ζ).im) ∧
    log (shape₁ ζ) + log (1 - shape₁ ζ) + log (shape₂ ζ) + log (1 - shape₂ ζ) = 0 ∧
      log (shape₂ ζ) + log (1 - shape₁ ζ) = ζ := by
  obtain ⟨h1, h2⟩ := shape_zero
  obtain ⟨hd1, hd2⟩ := eventually_differentiableAt.self_of_nhds
  obtain ⟨him, -, -⟩ := regular_spec
  have hmem := mem_slitPlane_of_im_pos him
  have hpos : ∀ᶠ ζ in 𝓝 0, 0 < (shape₁ ζ).im ∧ 0 < (shape₂ ζ).im :=
    ((continuous_im.continuousAt.comp hd1.continuousAt).eventually
      (lt_mem_nhds (by simpa [h1] using him))).and
    ((continuous_im.continuousAt.comp hd2.continuousAt).eventually
      (lt_mem_nhds (by simpa [h2] using him)))
  have c1 := hd1.continuousAt.clog (h1 ▸ hmem.1)
  have c1' := (hd1.const_sub 1).continuousAt.clog (by rw [h1]; exact hmem.2)
  have c2 := hd2.continuousAt.clog (h2 ▸ hmem.1)
  have c2' := (hd2.const_sub 1).continuousAt.clog (by rw [h2]; exact hmem.2)
  have hexp : ∀ᶠ ζ in 𝓝 0, (exp (log (shape₁ ζ)) = shape₁ ζ ∧
      exp (log (1 - shape₁ ζ)) = 1 - shape₁ ζ) ∧ exp (log (shape₂ ζ)) = shape₂ ζ ∧
        exp (log (1 - shape₂ ζ)) = 1 - shape₂ ζ := hpos.mono fun ζ h => by
    obtain ⟨h3, h4⟩ := mem_slitPlane_of_im_pos h.1
    obtain ⟨h5, h6⟩ := mem_slitPlane_of_im_pos h.2
    exact ⟨⟨exp_log (slitPlane_ne_zero h3), exp_log (slitPlane_ne_zero h4)⟩,
      exp_log (slitPlane_ne_zero h5), exp_log (slitPlane_ne_zero h6)⟩
  have e1 := eventually_eq_zero (((c1.add c1').add c2).add c2')
    (by simp only [h1, h2, Pi.add_apply, add_assoc, log_regular, add_zero])
    (by
      filter_upwards [hexp, eventually_gluing] with ζ h h'
      simp only [Pi.add_apply, exp_add, h.1.1, h.1.2, h.2.1, h.2.2]
      linear_combination h'.1)
  have e2 := eventually_eq_zero ((c2.add c1').sub continuousAt_id)
    (by simp [h1, h2, log_regular])
    (by
      filter_upwards [hexp, eventually_gluing] with ζ h h'
      simp only [Pi.add_apply, Pi.sub_apply, exp_sub, exp_add, h.1.2, h.2.1, h'.2.1, id]
      exact div_self (exp_ne_zero ζ))
  filter_upwards [hpos, e1, e2] with ζ h3 h4 h5
  exact ⟨h3, h4, sub_eq_zero.1 h5⟩

/-- The derivative of the logarithm of `z (1 - z)` at `0`. -/
theorem hasDerivAt_log :
    HasDerivAt (fun ζ => log (shape₁ ζ) + log (1 - shape₁ ζ)) sqrtNegThree 0 := by
  obtain ⟨h1, h2⟩ := mem_slitPlane_of_im_pos (shape_zero.1 ▸ regular_spec.1 : 0 < (shape₁ 0).im)
  have h3 : regular * (1 - regular) = 1 := by
    rw [regular]
    linear_combination -sqrtNegThree_sq / 4
  refine ((hasDerivAt_shape₁.clog h1).fun_add
    ((hasDerivAt_shape₁.const_sub 1).clog h2)).congr_deriv ?_
  rw [shape_zero.1, div_add_div _ _ (left_ne_zero_of_mul_eq_one h3)
    (right_ne_zero_of_mul_eq_one h3), h3, regular]
  ring

/-- Near the complete structure of the figure-eight knot the eigenvalues on every geometric curve
satisfy the factor of the A-polynomial other than `ℓ - 1`. -/
theorem eventually_curve {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {x ℓ : X → ℂ} {c : X}
    (h : Knot.IsGeometricCurve Knot.figureEight.toSphere x ℓ c) : ∀ᶠ q in 𝓝 c,
      x q ^ 2 + ℓ q * (-1 + x q + 2 * x q ^ 2 + x q ^ 3 - x q ^ 4) + ℓ q ^ 2 * x q ^ 2 = 0 := by
  obtain ⟨y, μ, l, ρ, hp, hcont, -, -, hl, hev⟩ := h.deforms_faithful
  have h1 : Continuous fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ => A 0 0 :=
    (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
  have h2 : ContinuousAt (fun q => (ρ q l) 0 0) c :=
    h1.continuousAt.comp (f := fun q => ρ q l) (hcont l).self_of_nhds
  filter_upwards [hev, h2.eventually_ne (y := 1) (by norm_num [hl])] with q ⟨h3, h4, h5, h6⟩ h7
  have h8 := Knot.FigureEightSurface.eq_one_or_curve_of_isPeripheralPair hp (ρ q) h4 h3
  replace h8 := h8.resolve_left h7
  rw [← h5, ← h6]
  rw [FigureEightPresentation.curve] at h8
  linear_combination h8

/-- **The branch.** A logarithm `L` of the eigenvalue of the longitude with `L 0 = iπ` and
`Im L' (0) > 0` is the one of `-z (1 - z)`. -/
theorem eventually_eq_log {L : ℂ → ℂ} {τ : ℂ} (hL : AnalyticAt ℂ L 0) (h0 : L 0 = π * I)
    (hτ : HasDerivAt L τ 0) (hpos : 0 < τ.im) (h : ∀ᶠ ζ in 𝓝 0, exp ζ ^ 2 + exp (L ζ) *
      (-1 + exp ζ + 2 * exp ζ ^ 2 + exp ζ ^ 3 - exp ζ ^ 4) + exp (L ζ) ^ 2 * exp ζ ^ 2 = 0) :
    ∀ᶠ ζ in 𝓝 0, L ζ = log (shape₁ ζ) + log (1 - shape₁ ζ) + π * I := by
  have hM : AnalyticAt ℂ (fun ζ => log (shape₁ ζ) + log (1 - shape₁ ζ)) 0 := by
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [eventually_differentiableAt, eventually_log] with ζ ⟨h1, _⟩ ⟨⟨h2, _⟩, _⟩
    obtain ⟨h3, h4⟩ := mem_slitPlane_of_im_pos h2
    exact (h1.clog h3).fun_add ((h1.const_sub 1).clog h4)
  have h1 := LogCoordinate.eventuallyEq_of_cosh_eq (hL.fun_sub analyticAt_const) hM
    (by rw [h0, sub_self]) (by simp only [shape_zero.1, log_regular]) ?_ (hτ.sub_const (π * I))
    hasDerivAt_log hpos sqrtNegThree_im
  · filter_upwards [h1] with ζ h2
    exact sub_eq_iff_eq_add.1 h2
  · filter_upwards [h, eventually_gluing, eventually_log] with ζ h1 ⟨h2, _, h3⟩ ⟨⟨h4, _⟩, _⟩
    obtain ⟨h5, h6⟩ := mem_slitPlane_of_im_pos h4
    have h7 : exp (log (shape₁ ζ) + log (1 - shape₁ ζ)) = shape₁ ζ * (1 - shape₁ ζ) := by
      rw [exp_add, exp_log (slitPlane_ne_zero h5), exp_log (slitPlane_ne_zero h6)]
    rw [cosh, cosh, exp_neg, exp_neg, h7, exp_sub, exp_pi_mul_I, inv_eq_of_mul_eq_one_right h2, h3]
    have hx := exp_ne_zero ζ
    have hl := exp_ne_zero (L ζ)
    field_simp
    linear_combination -h1

/-- The Bloch–Wigner dilogarithm along a curve in the upper half-plane has the derivative
`log |z| d arg (1 - z) - log |1 - z| d arg z`. -/
theorem hasDerivAt_blochWigner {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (him : 0 < (f t).im) : HasDerivAt (fun t => blochWigner (f t))
      ((log (f t)).re * (-f' / (1 - f t)).im - (log (1 - f t)).re * (f' / f t).im) t := by
  obtain ⟨h0, h1⟩ := mem_slitPlane_of_im_pos him
  have d1 := imCLM.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_dilog_of_one_sub_mem_slitPlane (slitPlane_ne_zero h0) h1).comp t hf)
  have d2 := imCLM.hasFDerivAt.comp_hasDerivAt t ((hf.const_sub 1).clog_real h1)
  have d3 := reCLM.hasFDerivAt.comp_hasDerivAt t (hf.clog_real h0)
  refine ((d1.add (d2.mul d3)).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · simp [blochWigner, Complex.blochWigner, log_re, log_im]
  · simp only [Function.comp_apply, imCLM_apply, reCLM_apply]
    rw [show -log (1 - f t) / f t * f' = -(log (1 - f t) * (f' / f t)) by ring, neg_im, mul_im]
    ring

/-- **The volume formula.** For a primitive `W` of the logarithm `L` of the eigenvalue of the
longitude the function `Im W - Re ζ Im L` is, up to a constant, the volume of the two tetrahedra. -/
theorem eventually_volume {L W : ℂ → ℂ} (hW : ∀ᶠ ζ in 𝓝 0, HasDerivAt W (L ζ) ζ)
    (hL : ∀ᶠ ζ in 𝓝 0, L ζ = log (shape₁ ζ) + log (1 - shape₁ ζ) + π * I) :
    ∀ᶠ ζ in 𝓝 0, (W ζ).im - ζ.re * (L ζ).im - (W 0).im =
      blochWigner (shape₁ ζ) + blochWigner (shape₂ ζ) - 2 * blochWigner regular := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hW.and (hL.and (eventually_differentiableAt.and eventually_log)))
  filter_upwards [ball_mem_nhds _ hr] with ζ hζ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ζ ∈ ball (0 : ℂ) r := fun t ht => by
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hζ
  set g : ℝ → ℝ := fun t => (W (t * ζ)).im - t * ζ.re * (L (t * ζ)).im -
    (blochWigner (shape₁ (t * ζ)) + blochWigner (shape₂ (t * ζ)))
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht => by
    set s := (t : ℂ) * ζ with hs
    have hsr := hmem t ht
    have hnear := isOpen_ball.mem_nhds hsr
    obtain ⟨hWs, hLs, ⟨hz, hw⟩, ⟨hzi, hwi⟩, hsum, hcoord⟩ := hball s hsr
    -- the derivatives of the four logarithms and their relations
    have hA := hz.hasDerivAt.clog (mem_slitPlane_of_im_pos hzi).1
    have hA' := (hz.hasDerivAt.const_sub 1).clog (mem_slitPlane_of_im_pos hzi).2
    have hB := hw.hasDerivAt.clog (mem_slitPlane_of_im_pos hwi).1
    have hB' := (hw.hasDerivAt.const_sub 1).clog (mem_slitPlane_of_im_pos hwi).2
    have r1 := (((hA.fun_add hA').fun_add hB).fun_add hB').unique
      ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [hnear] with y hy using (hball y hy).2.2.2.2.1))
    have r2 := (hB.fun_add hA').unique ((hasDerivAt_id s).congr_of_eventuallyEq
      (by filter_upwards [hnear] with y hy using (hball y hy).2.2.2.2.2))
    have hL' := ((hA.fun_add hA').add_const (π * I)).congr_of_eventuallyEq
      (by filter_upwards [hnear] with y hy using (hball y hy).2.1)
    -- the derivatives along the segment
    have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) * ζ) ζ t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const ζ
    have d1 := imCLM.hasFDerivAt.comp_hasDerivAt t (hWs.comp t hpath)
    have d2 := imCLM.hasFDerivAt.comp_hasDerivAt t (hL'.comp t hpath)
    have hzp := hz.hasDerivAt.comp t hpath
    have hwp := hw.hasDerivAt.comp t hpath
    refine ((d1.sub (((hasDerivAt_id t).mul_const ζ.re).mul d2)).sub
      ((hasDerivAt_blochWigner hzp hzi).add (hasDerivAt_blochWigner hwp hwi))).congr_deriv ?_
    simp only [Function.comp_apply, imCLM_apply, id, ← hs, hLs]
    have q1 := congrArg im (congrArg (· * ζ) r1)
    have q2 := congrArg im (congrArg (· * ζ) r2)
    have q3 := congrArg re hsum
    have q4 := congrArg re hcoord
    rw [← neg_mul, mul_div_right_comm, mul_div_right_comm, ← neg_mul, mul_div_right_comm,
      mul_div_right_comm]
    have e1 : s.re = t * ζ.re := by simp [s]
    rw [mul_im (_ + _ + _) ζ]
    simp only [add_mul, zero_mul, one_mul, add_im, add_re, zero_im, zero_re, e1, re_ofReal_mul,
      I_re, mul_zero] at q1 q2 q3 q4 ⊢
    linear_combination -((log (shape₁ s)).re + (log (1 - shape₁ s)).re) * q2 +
      ((deriv shape₁ s / shape₁ s * ζ).im + (-deriv shape₁ s / (1 - shape₁ s) * ζ).im) * q4 +
        (deriv shape₂ s / shape₂ s * ζ).im * q3 - (log (shape₂ s)).re * q1
  have h1 := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simp only [g, ofReal_one, one_mul, ofReal_zero, zero_mul, sub_zero, shape_zero.1,
    shape_zero.2] at h1
  linarith

end FurtherNotions.FigureEightVolume
