/-
The product of the circle and three-space with its two stereographic charts, and the domain of the
cobordism of a one-handle on the three-sphere in it.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Orientation
import Canon.Lemmas.Manifold.LeftInverse

/-!
# The domain of the cobordism of a one-handle

The cobordism of a one-handle on the three-sphere is `S¹ × D³` without an open ball.  Here the
product of the circle and `ℝ³` is charted over `ℝ⁴`; the two stereographic charts of the circle,
times `ℝ³`, are the maps `chart 1` and `chart (-1)` from `ℝ⁴ = ℝ × ℝ³`, and the domain is cut out
by one function.

## Main definitions

* `FloerAnalysis.OneHandleTrace.split`: the coordinates of `ℝ⁴` in `ℝ × ℝ³`.
* `FloerAnalysis.OneHandleTrace.Ambient`: the product of the circle and `ℝ³`.
* `FloerAnalysis.OneHandleTrace.chart`, `FloerAnalysis.OneHandleTrace.chartInv`: the charts.
* `FloerAnalysis.OneHandleTrace.domain`: `S¹ × D³` without the open ball of radius `1/2` of
  `chart 1`.
-/

open scoped Manifold ContDiff
open Metric Module Set

noncomputable section

namespace FloerAnalysis.OneHandleTrace

/-- Three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The last coordinate of a point of four-space and the other three, turned by a rotation. -/
def split : E4 ≃L[ℝ] ℝ × E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 3, -!₂[y 0, y 2, y 1])
      map_add' := fun y y' => Prod.ext rfl (by
        ext i; fin_cases i <;> simp [add_comm])
      map_smul' := fun r y => Prod.ext rfl (by
        ext i; fin_cases i <;> simp)
      invFun := fun q => !₂[-q.2 0, -q.2 2, -q.2 1, q.1]
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun q => Prod.ext rfl (by ext i; fin_cases i <;> simp) }

theorem split_apply (y : E4) : split y = (y 3, -!₂[y 0, y 2, y 1]) := rfl

theorem split_symm_apply (q : ℝ × E3) : split.symm q = !₂[-q.2 0, -q.2 2, -q.2 1, q.1] := rfl

/-- The square of the norm in these coordinates. -/
theorem norm_sq_eq (y : E4) : ‖y‖ ^ 2 = (split y).1 ^ 2 + ‖(split y).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_three, split_apply]
  simp
  ring

/-- A linear identification of the model of the product with `ℝ⁴`. -/
def coord : (EuclideanSpace ℝ (Fin 1) × E3) ≃L[ℝ] E4 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The change of model. -/
def modelChange : OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 1)) E3) E4 :=
  coord.toHomeomorph.toOpenPartialHomeomorph

/-- The change of model is smooth. -/
theorem contMDiffOn_modelChange :
    ContMDiffOn ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞ modelChange modelChange.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := coord) (U := univ) coord.continuous.continuousOn
    coord.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse change of model is smooth. -/
theorem contMDiffOn_modelChange_symm :
    ContMDiffOn (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ modelChange.symm modelChange.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := coord.symm) (U := univ)
    coord.symm.continuous.continuousOn coord.symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

/-- Every chart value lies in the source of the change of model. -/
theorem chartAt_mem_source (x : Circle × E3) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) E3) x x ∈ modelChange.source :=
  mem_univ _

/-- The product of the circle and `ℝ³`, charted over `ℝ⁴`. -/
abbrev Ambient : Type := Manifold.ModelChange modelChange (Circle × E3) chartAt_mem_source

instance : IsManifold (𝓡 4) ∞ Ambient :=
  Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 3)) (𝓡 4) contMDiffOn_modelChange
    contMDiffOn_modelChange_symm (Circle × E3) chartAt_mem_source

/-- The identification of the product with the ambient manifold. -/
def ambientDiffeo : (Circle × E3) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 3), 𝓡 4⟯ Ambient :=
  Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 3)) (𝓡 4) contMDiffOn_modelChange
    contMDiffOn_modelChange_symm (Circle × E3) chartAt_mem_source

/-- The point of the circle, as a complex number. -/
def circ (p : Ambient) : ℂ := (ambientDiffeo.symm p).1

/-- The coordinate in `ℝ³`. -/
def fib (p : Ambient) : E3 := (ambientDiffeo.symm p).2

/-- The point of the circle depends smoothly on the point. -/
theorem contMDiff_circ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ circ :=
  UnknotTrace.contMDiff_circleVal.comp (contMDiff_fst.comp ambientDiffeo.symm.contMDiff)

/-- The coordinate in `ℝ³` is smooth. -/
theorem contMDiff_fib : ContMDiff (𝓡 4) 𝓘(ℝ, E3) ∞ fib :=
  contMDiff_snd.comp ambientDiffeo.symm.contMDiff

/-- The coordinates determine the point. -/
theorem ambient_ext {p q : Ambient} (hc : circ p = circ q) (hb : fib p = fib q) : p = q :=
  ambientDiffeo.symm.injective (Prod.ext (Circle.ext hc) hb)

/-- The point is on the unit circle. -/
theorem re_sq_add_im_sq (p : Ambient) : (circ p).re ^ 2 + (circ p).im ^ 2 = 1 := by
  have h := Circle.normSq_coe (ambientDiffeo.symm p).1
  rw [Complex.normSq_apply] at h
  unfold circ
  linarith

/-- The real part is at most one. -/
theorem re_mem (p : Ambient) : -1 ≤ (circ p).re ∧ (circ p).re ≤ 1 := by
  have h := re_sq_add_im_sq p
  constructor <;> nlinarith [sq_nonneg (circ p).im]

/-- The stereographic parametrisation of the circle that sends `0` to `-σ`. -/
def circleVec (σ a : ℝ) : ℂ := ⟨-(σ * (1 - a ^ 2)) / (1 + a ^ 2), -(2 * a) / (1 + a ^ 2)⟩

/-- The parametrisation takes its values in the circle. -/
theorem circleVec_mem {σ : ℝ} (hσ : σ ^ 2 = 1) (a : ℝ) : circleVec σ a ∈ sphere (0 : ℂ) 1 := by
  have h : ‖circleVec σ a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [circleVec]
    field_simp
    linear_combination (1 - a ^ 2) ^ 2 * hσ
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (circleVec σ a)]

/-- The parametrisation depends smoothly on its argument. -/
theorem contDiff_circleVec (σ : ℝ) : ContDiff ℝ ∞ (circleVec σ) := by
  have hd : ∀ a : ℝ, 1 + a ^ 2 ≠ 0 := fun a => by positivity
  have h1 : ContDiff ℝ ∞ fun a : ℝ => -(σ * (1 - a ^ 2)) / (1 + a ^ 2) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).neg.div
      (contDiff_const.add (contDiff_id.pow 2)) hd
  have h2 : ContDiff ℝ ∞ fun a : ℝ => -(2 * a) / (1 + a ^ 2) :=
    (contDiff_const.mul contDiff_id).neg.div (contDiff_const.add (contDiff_id.pow 2)) hd
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2)

/-- The chart `(a, b) ↦ (stereographic a, b)` about the point `-σ` of the circle, for `σ = ±1`. -/
def chart (σ : {σ : ℝ // σ ^ 2 = 1}) (y : E4) : Ambient :=
  ambientDiffeo (⟨circleVec σ (split y).1, circleVec_mem σ.2 _⟩, (split y).2)

/-- The sign `1`. -/
def pos : {σ : ℝ // σ ^ 2 = 1} := ⟨1, by norm_num⟩

/-- The sign `-1`. -/
def neg : {σ : ℝ // σ ^ 2 = 1} := ⟨-1, by norm_num⟩

@[simp] theorem fib_chart (σ) (y : E4) : fib (chart σ y) = (split y).2 := by
  simp [fib, chart]

@[simp] theorem circ_chart (σ) (y : E4) : circ (chart σ y) = circleVec σ (split y).1 := by
  simp [circ, chart]

/-- The charts are smooth. -/
theorem contMDiff_chart (σ) : ContMDiff (𝓡 4) (𝓡 4) ∞ (chart σ) := by
  have := finrank_real_complex_fact'
  refine ambientDiffeo.contMDiff.comp (ContMDiff.prodMk ?_
    (contDiff_snd.comp split.contDiff).contMDiff)
  exact ContMDiff.codRestrict_sphere (E := ℂ) (n := 1)
    ((contDiff_circleVec σ.1).comp (contDiff_fst.comp split.contDiff)).contMDiff
    fun y => circleVec_mem σ.2 _

/-- The inverse of a chart. -/
def chartInv (σ : {σ : ℝ // σ ^ 2 = 1}) (p : Ambient) : E4 :=
  split.symm (-(circ p).im / (1 - σ.1 * (circ p).re), fib p)

/-- The distance of a point of a chart from the pole. -/
theorem one_sub_mul_re (σ) (y : E4) :
    1 - σ.1 * (circ (chart σ y)).re = 2 / (1 + (split y).1 ^ 2) := by
  have h : (σ.1 : ℝ) ^ 2 = 1 := σ.2
  rw [circ_chart, circleVec]
  field_simp
  linear_combination (1 - (split y).1 ^ 2) * h

/-- A point of a chart is not the pole. -/
theorem one_sub_mul_re_ne_zero (σ) (y : E4) : 1 - σ.1 * (circ (chart σ y)).re ≠ 0 := by
  rw [one_sub_mul_re]
  positivity

/-- The inverse of a chart undoes it. -/
theorem chartInv_chart (σ) (y : E4) : chartInv σ (chart σ y) = y := by
  rw [chartInv, one_sub_mul_re, fib_chart, circ_chart, circleVec]
  refine split.injective ?_
  rw [split.apply_symm_apply]
  refine Prod.ext ?_ rfl
  field_simp

/-- Every point other than the pole lies in the chart. -/
theorem chart_chartInv (σ : {σ : ℝ // σ ^ 2 = 1}) {p : Ambient}
    (hp : 1 - σ.1 * (circ p).re ≠ 0) : chart σ (chartInv σ p) = p := by
  have hs := re_sq_add_im_sq p
  have h2 : (σ.1 : ℝ) ^ 2 = 1 := σ.2
  have hA : 1 + (-(circ p).im / (1 - σ.1 * (circ p).re)) ^ 2 = 2 / (1 - σ.1 * (circ p).re) := by
    field_simp
    linear_combination hs + (circ p).re ^ 2 * h2
  refine ambient_ext ?_ (by simp [chartInv])
  rw [circ_chart, chartInv, split.apply_symm_apply]
  apply Complex.ext
  · simp only [circleVec]
    rw [hA, show 1 - (-(circ p).im / (1 - σ.1 * (circ p).re)) ^ 2 =
      2 - 2 / (1 - σ.1 * (circ p).re) by linarith]
    field_simp
    linear_combination (circ p).re * h2
  · simp only [circleVec]
    rw [hA]
    field_simp

/-- The inverse of a chart is smooth off the pole. -/
theorem contMDiffAt_chartInv (σ : {σ : ℝ // σ ^ 2 = 1}) {p : Ambient}
    (hp : 1 - σ.1 * (circ p).re ≠ 0) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartInv σ) p := by
  have h : ContDiffAt ℝ ∞ (fun q : ℂ × E3 => split.symm (-q.1.im / (1 - σ.1 * q.1.re), q.2))
      (circ p, fib p) :=
    split.symm.contDiff.contDiffAt.comp (circ p, fib p)
      (((((Complex.imCLM.contDiff.comp contDiff_fst).neg).contDiffAt.div
        (contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.comp
          contDiff_fst))).contDiffAt hp)).prodMk contDiff_snd.contDiffAt)
  exact ContMDiffAt.comp (f := fun q => (circ q, fib q)) p h.contMDiffAt
    ((contMDiff_circ p).prodMk_space (contMDiff_fib p))

/-- The charts have bijective differentials. -/
theorem bijective_mfderiv_chart (σ) (y : E4) :
    Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (chart σ) y) :=
  Manifold.bijective_mfderiv_of_leftInverse ((contMDiff_chart σ y).mdifferentiableAt (by simp))
    ((contMDiffAt_chartInv σ (one_sub_mul_re_ne_zero σ y)).mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall (chartInv_chart σ)) rfl

/-- The charts are injective. -/
theorem injective_chart (σ) : Function.Injective (chart σ) :=
  Function.LeftInverse.injective (chartInv_chart σ)

/-- The two charts differ by the inversion of the line. -/
theorem chart_neg_inv {a : ℝ} (ha : a ≠ 0) (b : E3) :
    chart neg (split.symm (a⁻¹, b)) = chart pos (split.symm (a, b)) := by
  refine ambient_ext ?_ (by simp)
  rw [circ_chart, circ_chart, split.apply_symm_apply, split.apply_symm_apply]
  apply Complex.ext <;>
  · simp only [circleVec, neg, pos]
    field_simp
    ring

/-- The function that is positive outside the open ball and zero on its boundary sphere. -/
def outerFun (p : Ambient) : ℝ :=
  (1 + (circ p).re) + (1 - (circ p).re) * (‖fib p‖ ^ 2 - 1 / 4)

/-- In the first chart the function is the squared distance less `1/4`, up to a positive
factor. -/
theorem outerFun_chart_pos (y : E4) :
    outerFun (chart pos y) = 2 / (1 + (split y).1 ^ 2) * (‖y‖ ^ 2 - 1 / 4) := by
  rw [outerFun, circ_chart, fib_chart, norm_sq_eq]
  simp only [pos, circleVec]
  field_simp
  ring

/-- A negative value forces a short second coordinate. -/
theorem norm_fib_lt_of_outerFun_nonpos {p : Ambient} (h : outerFun p ≤ 0) : ‖fib p‖ < 1 := by
  obtain ⟨h1, h2⟩ := re_mem p
  unfold outerFun at h
  by_contra hc
  push Not at hc
  have : 1 ≤ ‖fib p‖ ^ 2 := by nlinarith
  nlinarith

/-- Where the function is not positive the point lies in the first chart. -/
theorem one_sub_re_ne_zero_of_outerFun_nonpos {p : Ambient} (h : outerFun p ≤ 0) :
    1 - (pos.1 : ℝ) * (circ p).re ≠ 0 := fun h0 => by
  simp only [pos, one_mul] at h0
  unfold outerFun at h
  rw [h0, zero_mul] at h
  linarith

/-- The function that cuts out the domain. -/
def cut (p : Ambient) : ℝ := outerFun p * (1 - ‖fib p‖ ^ 2)

/-- The domain of the cobordism: `S¹ × D³` without the open ball. -/
def domain : Set Ambient := {p | 0 ≤ outerFun p ∧ ‖fib p‖ ≤ 1}

/-- The domain is where the cutting function is nonnegative. -/
theorem mem_domain_iff (p : Ambient) : p ∈ domain ↔ 0 ≤ cut p := by
  have hf := norm_nonneg (fib p)
  refine ⟨fun h => mul_nonneg h.1 (by nlinarith [h.2]), fun h => ?_⟩
  by_cases hg : 0 ≤ outerFun p
  · refine ⟨hg, not_lt.1 fun hb => ?_⟩
    have hpos : 0 < outerFun p := by
      rcases hg.lt_or_eq with h0 | h0
      · exact h0
      · exact absurd (norm_fib_lt_of_outerFun_nonpos h0.symm.le) (not_lt.2 hb.le)
    unfold cut at h
    nlinarith [mul_neg_of_pos_of_neg hpos (show 1 - ‖fib p‖ ^ 2 < 0 by nlinarith)]
  · push Not at hg
    have hb := norm_fib_lt_of_outerFun_nonpos hg.le
    unfold cut at h
    nlinarith [mul_neg_of_neg_of_pos hg (show 0 < 1 - ‖fib p‖ ^ 2 by nlinarith)]

/-- The squared norm of the coordinate in `ℝ³` is smooth. -/
theorem contMDiff_normSq_fib : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p => ‖fib p‖ ^ 2 :=
  (contDiff_norm_sq ℝ).contMDiff.comp contMDiff_fib

/-- The function is smooth. -/
theorem contMDiff_outerFun : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ outerFun :=
  have h : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p => (circ p).re :=
    Complex.reCLM.contDiff.contMDiff.comp contMDiff_circ
  (contMDiff_const.add h).add
    ((contMDiff_const.sub h).mul (contMDiff_normSq_fib.sub contMDiff_const))

/-- The cutting function is smooth. -/
theorem contMDiff_cut : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cut :=
  contMDiff_outerFun.mul (contMDiff_const.sub contMDiff_normSq_fib)

/-- A function with nonzero derivative along some curve of a chart has surjective differential. -/
theorem surjective_mfderiv_of_curve {f : Ambient → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (σ)
    {c : ℝ → E4} (hc : DifferentiableAt ℝ c 1) {d : ℝ}
    (hd : HasDerivAt (fun s => f (chart σ (c s))) d 1) (hd0 : d ≠ 0) :
    Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (chart σ (c 1))) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => chart σ (c s)) 1 :=
    ((contMDiff_chart σ (c 1)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).comp
      (1 : ℝ) hc.mdifferentiableAt
  have h2 := mfderiv_comp (1 : ℝ)
    ((hf (chart σ (c 1))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) h1
  let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s => chart σ (c s)) 1 (show ℝ from 1)
  have hw : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (chart σ (c 1)) w = d := by
    refine (congrArg (fun L => L (show ℝ from 1)) h2).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun s => f (chart σ (c s))) 1 1 = d
    rw [hd.hasFDerivAt.fderiv]
    simp
  intro r
  refine ⟨((show ℝ from r) / d) • w, (map_smul _ _ _).trans ?_⟩
  rw [hw]
  show (show ℝ from r) / d * d = r
  exact div_mul_cancel₀ _ hd0

/-- The cutting function has surjective differential at its zeros. -/
theorem surjective_mfderiv_cut {p : Ambient} (hp : cut p = 0) :
    Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut p) := by
  have hq : HasDerivAt (fun s : ℝ => s ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
  rcases mul_eq_zero.1 hp with hg | hb
  · have hb := norm_fib_lt_of_outerFun_nonpos hg.le
    set y := chartInv pos p with hy
    have hcy : chart pos y = p := chart_chartInv pos (one_sub_re_ne_zero_of_outerFun_nonpos hg.le)
    have hy2 : ‖y‖ ^ 2 = 1 / 4 := by
      have := outerFun_chart_pos y
      rw [hcy, hg] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h (by positivity)
      · linarith
    have key : (fun s : ℝ => cut (chart pos (s • y))) = fun s =>
        2 / (1 + s ^ 2 * (split y).1 ^ 2) * (s ^ 2 * (1 / 4) - 1 / 4) *
          (1 - s ^ 2 * ‖(split y).2‖ ^ 2) := by
      funext s
      rw [cut, outerFun_chart_pos, fib_chart, map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul,
        norm_smul, smul_eq_mul, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, hy2]
    have hw1 : ‖(split y).2‖ = ‖fib p‖ := by rw [← hcy, fib_chart]
    have hd : HasDerivAt (fun s : ℝ => cut (chart pos (s • y)))
        (2 / (1 + (split y).1 ^ 2) * (1 / 2) * (1 - ‖(split y).2‖ ^ 2)) 1 := by
      rw [key]
      have hA := ((hasDerivAt_const (1 : ℝ) (2 : ℝ)).div
        ((hq.mul_const ((split y).1 ^ 2)).const_add 1) (by positivity))
      have hB := (hq.mul_const (1 / 4 : ℝ)).sub_const (1 / 4 : ℝ)
      have hC := (hq.mul_const (‖(split y).2‖ ^ 2)).const_sub 1
      refine ((hA.mul hB).mul hC).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.div_apply, one_pow, one_mul]
      ring
    have := surjective_mfderiv_of_curve contMDiff_cut pos
      (c := fun s => s • y) (differentiableAt_id.smul_const y) hd (by
        rw [hw1]
        have : ‖fib p‖ ^ 2 < 1 := by nlinarith [norm_nonneg (fib p)]
        have : (0 : ℝ) < 1 - ‖fib p‖ ^ 2 := by linarith
        positivity)
    rw [one_smul, hcy] at this
    exact this
  · have hb1 : ‖fib p‖ ^ 2 = 1 := by linarith
    obtain ⟨hh1, hh2⟩ := re_mem p
    have hpos : 0 < outerFun p := by
      unfold outerFun
      rw [hb1]
      nlinarith
    obtain ⟨σ, hσ⟩ : ∃ σ : {σ : ℝ // σ ^ 2 = 1}, 1 - σ.1 * (circ p).re ≠ 0 := by
      by_cases h : 1 - (circ p).re = 0
      · exact ⟨neg, by simp only [neg]; intro h0; linarith⟩
      · exact ⟨pos, by simpa [pos] using h⟩
    set y := chartInv σ p with hy
    have hcy : chart σ y = p := chart_chartInv σ hσ
    let c : ℝ → E4 := fun s => split.symm ((split y).1, s • fib p)
    have hc1 : chart σ (c 1) = p := by
      simp only [c, one_smul]
      rw [show fib p = (split y).2 by simp [hy, chartInv], Prod.mk.eta, split.symm_apply_apply, hcy]
    have key : (fun s : ℝ => cut (chart σ (c s))) = fun s =>
        ((1 + (circ p).re) + (1 - (circ p).re) * (s ^ 2 - 1 / 4)) * (1 - s ^ 2) := by
      funext s
      have hh' : circ (chart σ (c s)) = circ p := by
        conv_rhs => rw [← hcy]
        simp only [circ_chart, c, split.apply_symm_apply]
      simp only [cut, outerFun, fib_chart, hh', c, split.apply_symm_apply, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, hb1, mul_one]
    have hd : HasDerivAt (fun s : ℝ => cut (chart σ (c s))) (-2 * outerFun p) 1 := by
      rw [key]
      have hA := ((hq.sub_const (1 / 4 : ℝ)).const_mul (1 - (circ p).re)).const_add
        (1 + (circ p).re)
      refine (hA.mul (hq.const_sub 1)).congr_deriv ?_
      rw [outerFun, hb1]
      simp
      ring
    have := surjective_mfderiv_of_curve contMDiff_cut σ (c := c)
      (split.symm.differentiableAt.comp (1 : ℝ)
        ((differentiableAt_const _).prodMk (differentiableAt_id.smul_const _))) hd
      (by intro h0; linarith)
    rwa [hc1] at this

end FloerAnalysis.OneHandleTrace
