/-
An orbifold structure along a torus that lies in one slice of the cylinder over the sphere.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.InstantonFloer.HopfStructure
import Canon.Lemmas.InstantonFloer.SurfaceEquation
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A torus in one slice of `ℝ × S³`

The torus where `h = x₀² + x₁² - x₂² - x₃²` vanishes, in the slice at the time `s + 1/2`, has the
defining function `(t - s - 1/2) + i h`.  It carries a flat model connection without sheet, an
orbifold metric that is a product before the time `s`, after the time `s + 1` and away from the
band `h² < 1/4`, and an orthogonal almost complex structure that does not depend on the time.
So it is a piece of surface that moves in time.

## Main results

* `SingularInstanton.MovingTorus.isSingularModelAlong_model`
* `SingularInstanton.MovingTorus.isOrbifoldMetricAlong_gram`
* `SingularInstanton.MovingTorus.isAlmostComplex_structure`
-/

open scoped Quaternion ContDiff ComplexConjugate Topology RealInnerProductSpace
open Metric Filter

noncomputable section

namespace SingularInstanton

namespace MovingTorus

/-! ### The height and its gradient -/

/-- The height, which vanishes on the torus. -/
def height (x : ℍ[ℝ]) : ℝ := x.re ^ 2 + x.imI ^ 2 - x.imJ ^ 2 - x.imK ^ 2

/-- Its derivatives along the frame. -/
def grad (x : ℍ[ℝ]) : Fin 3 → ℝ :=
  ![0, -4 * (x.re * x.imJ + x.imI * x.imK), -4 * (x.re * x.imK - x.imI * x.imJ)]

/-- The coordinates are inner products. -/
theorem coord_eq_inner (x : ℍ[ℝ]) :
    x.re = ⟪(1 : ℍ[ℝ]), x⟫ ∧ x.imI = ⟪imUnit 0, x⟫ ∧ x.imJ = ⟪imUnit 1, x⟫ ∧
      x.imK = ⟪imUnit 2, x⟫ := by
  have h : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 ∧
      (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 ∧
      (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [Quaternion.inner_def, h]

/-- The coordinates are smooth. -/
theorem contDiff_coord :
    ContDiff ℝ ∞ (fun x : ℍ[ℝ] => x.re) ∧ ContDiff ℝ ∞ (fun x : ℍ[ℝ] => x.imI) ∧
      ContDiff ℝ ∞ (fun x : ℍ[ℝ] => x.imJ) ∧ ContDiff ℝ ∞ (fun x : ℍ[ℝ] => x.imK) := by
  simp only [fun x : ℍ[ℝ] => (coord_eq_inner x).1, fun x : ℍ[ℝ] => (coord_eq_inner x).2.1,
    fun x : ℍ[ℝ] => (coord_eq_inner x).2.2.1, fun x : ℍ[ℝ] => (coord_eq_inner x).2.2.2]
  exact ⟨contDiff_const.inner ℝ contDiff_id, contDiff_const.inner ℝ contDiff_id,
    contDiff_const.inner ℝ contDiff_id, contDiff_const.inner ℝ contDiff_id⟩

/-- The coordinates of a differentiable curve are differentiable. -/
theorem hasDerivAt_coord {γ : ℝ → ℍ[ℝ]} {v : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => (γ s).re) v.re t ∧ HasDerivAt (fun s => (γ s).imI) v.imI t ∧
      HasDerivAt (fun s => (γ s).imJ) v.imJ t ∧ HasDerivAt (fun s => (γ s).imK) v.imK t := by
  have hi : ∀ u : ℍ[ℝ], HasDerivAt (fun s => ⟪u, γ s⟫) ⟪u, v⟫ t := fun u =>
    ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t h)
  simp only [fun x : ℍ[ℝ] => (coord_eq_inner x).1, fun x : ℍ[ℝ] => (coord_eq_inner x).2.1,
    fun x : ℍ[ℝ] => (coord_eq_inner x).2.2.1, fun x : ℍ[ℝ] => (coord_eq_inner x).2.2.2]
  exact ⟨hi _, hi _, hi _, hi _⟩

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height :=
  (((contDiff_coord.1.pow 2).add (contDiff_coord.2.1.pow 2)).sub
    (contDiff_coord.2.2.1.pow 2)).sub (contDiff_coord.2.2.2.pow 2)

/-- Its derivatives along the frame are smooth. -/
theorem contDiff_grad (k : Fin 3) : ContDiff ℝ ∞ fun x => grad x k := by
  obtain ⟨h0, h1, h2, h3⟩ := contDiff_coord
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const.mul ((h0.mul h2).add (h1.mul h3))
  · exact contDiff_const.mul ((h0.mul h3).sub (h1.mul h2))

/-- The derivative of the height along a curve. -/
theorem hasDerivAt_height {γ : ℝ → ℍ[ℝ]} {v : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => height (γ s))
      (2 * ((γ t).re * v.re + (γ t).imI * v.imI - (γ t).imJ * v.imJ - (γ t).imK * v.imK)) t := by
  obtain ⟨h0, h1, h2, h3⟩ := hasDerivAt_coord h
  refine ((((h0.pow 2).add (h1.pow 2)).sub (h2.pow 2)).sub (h3.pow 2)).congr_deriv ?_
  push_cast
  ring

/-- On a curve in the sphere the height changes by the components of the velocity times its
derivatives along the frame. -/
theorem hasDerivAt_height_sphere {γ : ℝ → ℍ[ℝ]} {v : ℍ[ℝ]} {t : ℝ} (h : HasDerivAt γ v t)
    (hn : ‖γ t‖ = 1) (hv : ⟪γ t, v⟫ = 0) :
    HasDerivAt (fun s => height (γ s))
      ((star (γ t) * v).imI * grad (γ t) 0 + (star (γ t) * v).imJ * grad (γ t) 1 +
        (star (γ t) * v).imK * grad (γ t) 2) t := by
  refine (hasDerivAt_height h).congr_deriv ?_
  have h1 : (γ t).re ^ 2 + (γ t).imI ^ 2 + (γ t).imJ ^ 2 + (γ t).imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
  rw [Quaternion.inner_def] at hv
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star] at hv
  simp [grad, Quaternion.imJ_mul, Quaternion.imK_mul]
  linear_combination 2 * ((γ t).re ^ 2 + (γ t).imI ^ 2 - (γ t).imJ ^ 2 - (γ t).imK ^ 2) * hv -
    2 * ((γ t).re * v.re + (γ t).imI * v.imI - (γ t).imJ * v.imJ - (γ t).imK * v.imK) * h1

/-- The frame curves move the height by its derivatives along the frame. -/
theorem hasDerivAt_height_frame (k : Fin 3) (x : ℍ[ℝ]) :
    HasDerivAt (fun s : ℝ => height (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)))
      (grad x k) 0 := by
  refine (hasDerivAt_height (hasDerivAt_frameCurve x (imUnit k))).congr_deriv ?_
  simp only [frameCurve_zero]
  have h : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 ∧
      (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 ∧
      (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  fin_cases k <;> simp [grad, h] <;> ring

/-- The gradient has no curl in the frame, whose brackets are `[e_a, e_{a+1}] = 2 e_{a+2}`. -/
theorem hasDerivAt_grad_frame (a : Fin 3) (x : ℍ[ℝ]) :
    ∃ d₁ d₂ : ℝ,
      HasDerivAt (fun s : ℝ =>
        grad (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit (a + 1))) (a + 2)) d₁ 0 ∧
      HasDerivAt (fun s : ℝ =>
        grad (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit (a + 2))) (a + 1)) d₂ 0 ∧
      d₁ - d₂ = 2 * grad x a := by
  have hd : ∀ k : Fin 3, _ := fun k => hasDerivAt_coord (hasDerivAt_frameCurve x (imUnit k))
  have h : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 ∧
      (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 ∧
      (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g0 : ∀ k, HasDerivAt (fun s : ℝ =>
      grad (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)) 0) 0 0 := fun k =>
    hasDerivAt_const 0 0
  have g1 := fun k =>
    ((((hd k).1.mul (hd k).2.2.1).add ((hd k).2.1.mul (hd k).2.2.2)).const_mul (-4 : ℝ))
  have g2 := fun k =>
    ((((hd k).1.mul (hd k).2.2.2).sub ((hd k).2.1.mul (hd k).2.2.1)).const_mul (-4 : ℝ))
  fin_cases a
  · refine ⟨_, _, g2 1, g1 2, ?_⟩
    simp [grad, h]
    ring
  · refine ⟨_, _, g0 2, g2 0, ?_⟩
    simp [grad, h]
    ring
  · refine ⟨_, _, g1 0, g0 1, ?_⟩
    simp [grad, h]
    ring

/-- On the sphere the gradient has length squared `4 (1 - h²)`. -/
theorem grad_sq {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    grad x 1 ^ 2 + grad x 2 ^ 2 = 4 * (1 - height x ^ 2) := by
  have h1 : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, one_mul]
  simp [grad, height]
  linear_combination 4 * (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 + 1) * h1

/-! ### The surface -/

/-- The torus at the time `s + 1/2`. -/
def torus (s : ℝ) : Set (ℝ × ℍ[ℝ]) := {p | ‖p.2‖ = 1 ∧ p.1 = s + 1 / 2 ∧ height p.2 = 0}

/-- Its defining function. -/
def definingFn (s t : ℝ) (x : ℍ[ℝ]) : ℂ := ⟨t - s - 1 / 2, height x⟩

/-- The defining function is smooth. -/
theorem contDiff_definingFn (s : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => definingFn s p.1 p.2 := by
  have h : (fun p : ℝ × ℍ[ℝ] => definingFn s p.1 p.2) =
      fun p => Complex.equivRealProdCLM.symm (p.1 - s - 1 / 2, height p.2) :=
    funext fun p => by apply Complex.ext <;> simp [definingFn, Complex.equivRealProdCLM_symm_apply]
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (((contDiff_fst.sub contDiff_const).sub
    contDiff_const).prodMk (contDiff_height.comp contDiff_snd))

/-- Its differential in the frame. -/
theorem surfaceDeriv_definingFn (s t : ℝ) (x : ℍ[ℝ]) (c : Fin 4 → ℝ) :
    surfaceDeriv (definingFn s) (t, x) c = ⟨c 0, ∑ k : Fin 3, c k.succ * grad x k⟩ := by
  have ht : HasDerivAt (fun r => definingFn s r x) 1 t := by
    have e : (fun r => definingFn s r x) =
        fun r => ((r - s - 1 / 2 : ℝ) : ℂ) + ((height x : ℝ) : ℂ) * Complex.I :=
      funext fun r => by apply Complex.ext <;> simp [definingFn]
    rw [e]
    simpa using (((hasDerivAt_id t).sub_const s).sub_const (1 / 2)).ofReal_comp.add_const
      (((height x : ℝ) : ℂ) * Complex.I)
  have hx : ∀ k, frameDeriv k (definingFn s t) x = (grad x k : ℂ) * Complex.I := fun k => by
    have e : definingFn s t = fun y => ((t - s - 1 / 2 : ℝ) : ℂ) + (height y : ℂ) * Complex.I :=
      funext fun y => by apply Complex.ext <;> simp [definingFn]
    rw [e]
    exact (((hasDerivAt_height_frame k x).ofReal_comp.mul_const Complex.I).const_add _).deriv
  rw [surfaceDeriv, ht.deriv]
  simp only [hx]
  apply Complex.ext <;> simp [Fin.sum_univ_three]

/-- It is a defining function of the torus everywhere. -/
theorem isSurfaceFunctionOn_definingFn (s : ℝ) :
    IsSurfaceFunctionOn (torus s) Set.univ (definingFn s) := by
  refine ⟨isOpen_univ, (contDiff_definingFn s).contDiffOn.comp (contDiffOn_fst.prodMk
    (((contDiffOn_snd.norm ℝ fun p hp => hp.1).inv fun p hp => norm_ne_zero_iff.2 hp.1).smul
      contDiffOn_snd)) (Set.mapsTo_univ _ _), fun t x hx _ => ?_, fun p hp => ?_⟩
  · refine ⟨fun h => ⟨hx, ?_, congrArg Complex.im h⟩, fun h => ?_⟩
    · have := congrArg Complex.re h
      simp [definingFn] at this
      linarith
    · obtain ⟨-, ht, hh⟩ := h
      simp only at ht hh
      apply Complex.ext <;> simp [definingFn, ht, hh]
  · intro z
    obtain ⟨⟨hn, -, hh⟩, -⟩ := hp
    have hg : grad p.2 1 ^ 2 + grad p.2 2 ^ 2 = 4 := by rw [grad_sq hn, hh]; norm_num
    refine ⟨![z.re, 0, z.im * grad p.2 1 / 4, z.im * grad p.2 2 / 4], ?_⟩
    rw [surfaceDeriv_definingFn]
    apply Complex.ext <;> simp [Fin.sum_univ_three]
    linear_combination z.im / 4 * hg

/-! ### Cut-offs -/

/-- A bump in time, supported in `[0, 1]` and `1` on `[1/4, 3/4]`. -/
def timeBump (t : ℝ) : ℝ := Real.smoothTransition (4 * t) * Real.smoothTransition (4 - 4 * t)

/-- The bump is smooth and non-negative. -/
theorem timeBump_spec : ContDiff ℝ ∞ timeBump ∧ ∀ t, 0 ≤ timeBump t :=
  ⟨(Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))),
    fun _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)⟩

/-- The bump and its derivative vanish outside the unit interval. -/
theorem timeBump_outside {t : ℝ} (h : t ≤ 0 ∨ 1 ≤ t) : timeBump t = 0 ∧ deriv timeBump t = 0 := by
  have e : timeBump t = 0 := by
    rcases h with h | h
    · rw [timeBump, Real.smoothTransition.zero_of_nonpos (x := 4 * t) (by linarith), zero_mul]
    · rw [timeBump, Real.smoothTransition.zero_of_nonpos (x := 4 - 4 * t) (by linarith), mul_zero]
  exact ⟨e, IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun r => by
    rw [e]; exact timeBump_spec.2 r)⟩

/-- The bump is `1` in the middle. -/
theorem timeBump_middle {t : ℝ} (h₁ : 1 / 4 ≤ t) (h₂ : t ≤ 3 / 4) : timeBump t = 1 := by
  rw [timeBump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-! ### The model connection -/

/-- The square of the length of `(t - 1/2, φ(t) h)`. -/
def phaseNorm (t u : ℝ) : ℝ := (t - 1 / 2) ^ 2 + (timeBump t * u) ^ 2

/-- The factor of the gradient in a quarter of the differential of the angle of that vector. -/
def spaceCoeff (t u : ℝ) : ℝ := (t - 1 / 2) * timeBump t / (4 * phaseNorm t u)

/-- The `dt` part of that differential. -/
def timeCoeff (t u : ℝ) : ℝ :=
  ((t - 1 / 2) * deriv timeBump t - timeBump t) * u / (4 * phaseNorm t u)

/-- A quarter of the differential of the angle, times `i`, moved by `s`. -/
def model (s : ℝ) : PairPath := fun t =>
  (fun x => timeCoeff (t - s) (height x) • imUnit 0,
    fun k x => (spaceCoeff (t - s) (height x) * grad x k) • imUnit 0)

/-- Off the torus the angle is defined. -/
theorem phaseNorm_ne_zero {s t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : (t, x) ∉ torus s) :
    phaseNorm (t - s) (height x) ≠ 0 := by
  intro e
  have h1 : (t - s - 1 / 2) ^ 2 = 0 ∧ (timeBump (t - s) * height x) ^ 2 = 0 := by
    constructor <;> unfold phaseNorm at e <;>
      nlinarith [sq_nonneg (t - s - 1 / 2), sq_nonneg (timeBump (t - s) * height x)]
  have ht : t - s = 1 / 2 := by linarith [sq_eq_zero_iff.1 h1.1]
  refine h ⟨hx, by linarith, ?_⟩
  rw [timeBump_middle (by linarith) (by linarith), one_mul] at h1
  exact sq_eq_zero_iff.1 h1.2

/-- Where the angle is defined the coefficients are smooth. -/
theorem contDiffAt_coeff {p : ℝ × ℝ} (h : phaseNorm p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => spaceCoeff q.1 q.2) p ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => timeCoeff q.1 q.2) p := by
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => timeBump q.1 := timeBump_spec.1.comp contDiff_fst
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv timeBump q.1 :=
    (contDiff_infty_iff_deriv.1 timeBump_spec.1).2.comp contDiff_fst
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 - 1 / 2 := contDiff_fst.sub contDiff_const
  have hD : ContDiff ℝ ∞ fun q : ℝ × ℝ => 4 * phaseNorm q.1 q.2 :=
    contDiff_const.mul ((hf.pow 2).add ((hb.mul contDiff_snd).pow 2))
  have h4 : 4 * phaseNorm p.1 p.2 ≠ 0 := mul_ne_zero (by norm_num) h
  exact ⟨(hf.mul hb).contDiffAt.div hD.contDiffAt h4,
    (((hf.mul hd).sub hb).mul contDiff_snd).contDiffAt.div hD.contDiffAt h4⟩

/-- Off the torus the model is continuous in the parameter, the time and the point. -/
theorem continuousAt_model {p : ℝ × ℝ × ℍ[ℝ]} (hx : ‖p.2.2‖ = 1) (h : p.2 ∉ torus p.1) :
    ContinuousAt (fun q : ℝ × ℝ × ℍ[ℝ] =>
      ((model q.1 q.2.1).1 q.2.2, fun k => (model q.1 q.2.1).2 k q.2.2)) p := by
  obtain ⟨h1, h2⟩ := contDiffAt_coeff (p := (p.2.1 - p.1, height p.2.2)) (phaseNorm_ne_zero hx h)
  have hc : ContinuousAt (fun q : ℝ × ℝ × ℍ[ℝ] => (q.2.1 - q.1, height q.2.2)) p :=
    ((continuous_snd.fst.sub continuous_fst).prodMk
      (contDiff_height.continuous.comp continuous_snd.snd)).continuousAt
  have hs : ContinuousAt (fun q : ℝ × ℝ × ℍ[ℝ] => spaceCoeff (q.2.1 - q.1) (height q.2.2)) p :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => spaceCoeff q.1 q.2)
      (f := fun q : ℝ × ℝ × ℍ[ℝ] => (q.2.1 - q.1, height q.2.2)) h1.continuousAt hc
  have ht : ContinuousAt (fun q : ℝ × ℝ × ℍ[ℝ] => timeCoeff (q.2.1 - q.1) (height q.2.2)) p :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => timeCoeff q.1 q.2)
      (f := fun q : ℝ × ℝ × ℍ[ℝ] => (q.2.1 - q.1, height q.2.2)) h2.continuousAt hc
  refine (ht.smul continuousAt_const).prodMk (continuousAt_pi.2 fun k => ?_)
  exact (hs.mul ((contDiff_grad k).continuous.comp continuous_snd.snd).continuousAt).smul
    continuousAt_const

/-- Before and after the piece the model is zero. -/
theorem model_outside {s t : ℝ} (h : t ≤ s ∨ s + 1 ≤ t) (x : ℍ[ℝ]) :
    (model s t).1 x = 0 ∧ ∀ k, (model s t).2 k x = 0 := by
  obtain ⟨h0, h1⟩ := timeBump_outside (t := t - s)
    (h.imp (fun e => by linarith) fun e => by linarith)
  simp [model, timeCoeff, spaceCoeff, h0, h1]

/-- The model is flat off the torus. -/
theorem curvature_model {s t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : (t, x) ∉ torus s) (k : Fin 3) :
    curvatureElectric (model s) t k x = 0 ∧ curvatureForm (model s t).2 k x = 0 := by
  set τ := t - s
  set u := height x
  have hD : phaseNorm τ u ≠ 0 := phaseNorm_ne_zero hx h
  have hlie : ∀ a b : ℝ, ⁅a • imUnit 0, b • imUnit 0⁆ = 0 := fun a b => by
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b, sub_self]
  have hb : HasDerivAt timeBump (deriv timeBump τ) τ :=
    (timeBump_spec.1.differentiable (by simp) τ).hasDerivAt
  have hF : ∃ F', HasDerivAt (fun w => spaceCoeff τ w) F' u := ⟨_, (((hasDerivAt_const u _)).div
    ((((hasDerivAt_id u).const_mul (timeBump τ)).pow 2).const_add ((τ - 1 / 2) ^ 2) |>.const_mul 4)
    (mul_ne_zero four_ne_zero hD))⟩
  obtain ⟨F', hF⟩ := hF
  constructor
  · have h1 := (((hasDerivAt_id τ).sub_const (1 / 2)).mul hb).div
      (((((hasDerivAt_id τ).sub_const (1 / 2)).pow 2).add ((hb.mul_const u).pow 2)).const_mul 4)
      (mul_ne_zero four_ne_zero hD)
    have h2 := ((hasDerivAt_id u).const_mul ((τ - 1 / 2) * deriv timeBump τ - timeBump τ)).div
      (((((hasDerivAt_id u).const_mul (timeBump τ)).pow 2).const_add ((τ - 1 / 2) ^ 2)).const_mul 4)
      (mul_ne_zero four_ne_zero hD)
    set d₁ := (_ : ℝ) with hd₁
    have ht : deriv (fun r => (model s r).2 k x) t = (d₁ * grad x k) • imUnit 0 :=
      (((h1.comp_sub_const t s).mul_const (grad x k)).smul_const (imUnit 0)).deriv
    have hfd : frameDeriv k (model s t).1 x = _ :=
      (((h2.comp_of_eq 0 (hasDerivAt_height_frame k x) (by simp [u]))).smul_const (imUnit 0)).deriv
    rw [curvatureElectric, covDeriv, ht, hfd, model, hlie, add_zero, ← sub_smul]
    convert zero_smul ℝ (imUnit 0) using 2
    simp only [phaseNorm] at hD
    simp only [d₁, id, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
    field_simp
    ring
  · obtain ⟨e₁, e₂, g₁, g₂, hcurl⟩ := hasDerivAt_grad_frame k x
    have h1 : frameDeriv (k + 1) ((model s t).2 (k + 2)) x = _ :=
      (((hF.comp_of_eq 0 (hasDerivAt_height_frame (k + 1) x) (by simp [u])).mul g₁).smul_const
        (imUnit 0)).deriv
    have h2 : frameDeriv (k + 2) ((model s t).2 (k + 1)) x = _ :=
      (((hF.comp_of_eq 0 (hasDerivAt_height_frame (k + 2) x) (by simp [u])).mul g₂).smul_const
        (imUnit 0)).deriv
    rw [curvatureForm, h1, h2]
    simp only [model, hlie, add_zero, smul_smul, ← sub_smul, Function.comp_apply, frameCurve_zero]
    convert zero_smul ℝ (imUnit 0) using 2
    simp only [τ]
    linear_combination spaceCoeff (t - s) (height x) * hcurl

/-! ### Holonomy -/

/-- Small loops of a map of the plane to `ℂ` with a bijective differential at its zero wind once:
they are a constant times `exp (± i τ)` times a loop in the right half plane. -/
theorem exists_winding {ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} (hψ : HasFDerivAt ψ L 0) (h0 : ψ 0 = 0)
    (hL : Function.Surjective L) :
    ∃ C : ℂ, ∃ σ : ℝ, C ≠ 0 ∧ (σ = 1 ∨ σ = -1) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ τ : ℝ,
      0 < (ψ (r • !₂[Real.cos τ, Real.sin τ]) / (r * C * Complex.exp (σ * τ * Complex.I))).re := by
  set u := L !₂[(1 : ℝ), 0]
  set v := L !₂[(0 : ℝ), 1]
  set α := (u - Complex.I * v) / 2
  set β := (u + Complex.I * v) / 2
  have hlin : ∀ a b : ℝ, L !₂[a, b] = a • u + b • v := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have hw : ∀ τ : ℝ, L !₂[Real.cos τ, Real.sin τ] =
      α * Complex.exp (τ * Complex.I) + β * Complex.exp (-τ * Complex.I) := fun τ => by
    rw [hlin, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [α, β, Complex.cos_neg, Complex.sin_neg, Complex.real_smul, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring_nf
    simp [Complex.I_sq]
  have hne : ‖α‖ ≠ ‖β‖ := fun e => by
    have e' : Complex.normSq α = Complex.normSq β := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, e]
    simp [α, β, Complex.normSq_apply] at e'
    have hd : u.re * v.im - u.im * v.re = 0 := by linarith
    have key : ∀ w : ℂ, (∀ a b : ℝ, (a • u + b • v).re * w.im = (a • u + b • v).im * w.re) →
        w = 0 := fun w hw => by
      obtain ⟨y, hy⟩ := hL (Complex.I * w)
      obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, y = !₂[a, b] :=
        ⟨y 0, y 1, by ext i; fin_cases i <;> simp⟩
      have h2 := hw a b
      rw [← hlin, hy] at h2
      simp at h2
      apply Complex.ext <;> simp <;> nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
    have hu := key u fun a b => by simp; linear_combination (-b) * hd
    have hv := key v fun a b => by simp; linear_combination a * hd
    obtain ⟨y, hy⟩ := hL 1
    have : y = !₂[y 0, y 1] := by ext i; fin_cases i <;> simp
    rw [this, hlin, hu, hv] at hy
    simp at hy
  have hsmall : ∀ c > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ τ : ℝ,
      ‖ψ (r • !₂[Real.cos τ, Real.sin τ]) - r • L !₂[Real.cos τ, Real.sin τ]‖ ≤ c * r := by
    intro c hc
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hψ.isLittleO.def hc)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr hr' τ
    have hn : ‖r • !₂[Real.cos τ, Real.sin τ]‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    have := hball (y := r • !₂[Real.cos τ, Real.sin τ]) (by rw [dist_zero_right, hn]; exact hr')
    simpa [h0, hn, map_smul] using this
  have main : ∀ (C D : ℂ) (σ : ℝ), ‖D‖ < ‖C‖ →
      (∀ τ : ℝ, L !₂[Real.cos τ, Real.sin τ] =
        C * Complex.exp (σ * τ * Complex.I) + D * Complex.exp (-(σ * τ) * Complex.I)) →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ τ : ℝ,
        0 < (ψ (r • !₂[Real.cos τ, Real.sin τ]) /
          (r * C * Complex.exp (σ * τ * Complex.I))).re := by
    intro C D σ hCD hrep
    filter_upwards [hsmall ((‖C‖ - ‖D‖) / 2) (by linarith), self_mem_nhdsWithin] with r hr hr0 τ
    set Z := ψ (r • !₂[Real.cos τ, Real.sin τ])
    set E := Complex.exp (σ * τ * Complex.I)
    have hE : ‖E‖ = 1 := by simp [E, Complex.norm_exp]
    have hE' : ‖Complex.exp (-(σ * τ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
    have hd : ‖Z - r * C * E‖ < ‖(r : ℂ) * C * E‖ := by
      have h1 := hr τ
      rw [hrep τ, Complex.real_smul] at h1
      calc ‖Z - r * C * E‖ ≤
          ‖Z - r * (C * E + D * Complex.exp (-(σ * τ) * Complex.I))‖ +
            ‖(r : ℂ) * (D * Complex.exp (-(σ * τ) * Complex.I))‖ := by
            refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le _ _)
            ring
        _ ≤ (‖C‖ - ‖D‖) / 2 * r + r * ‖D‖ := by
            refine add_le_add h1 (le_of_eq ?_)
            rw [norm_mul, norm_mul, hE', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              mul_one]
        _ < r * ‖C‖ := by nlinarith [mul_pos hr0 (sub_pos.2 hCD)]
        _ = ‖(r : ℂ) * C * E‖ := by
            rw [norm_mul, norm_mul, hE, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
              mul_one]
    have hn : (r : ℂ) * C * E ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hd)
    have h1 : ‖Z / (r * C * E) - 1‖ < 1 := by
      rw [div_sub_one hn, norm_div, div_lt_one (norm_pos_iff.2 hn)]
      exact hd
    have := (Complex.abs_re_le_norm _).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at this
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨β, -1, norm_pos_iff.1 ((norm_nonneg _).trans_lt h), Or.inr rfl,
      main β α (-1) h fun τ => by rw [hw]; push_cast; ring_nf⟩
  · exact ⟨α, 1, norm_pos_iff.1 ((norm_nonneg _).trans_lt h), Or.inl rfl,
      main α β 1 h fun τ => by rw [hw]; push_cast; ring_nf⟩

/-- A connection that along a loop is a quarter of the differential of the angle of a complex
function winding once has holonomy with real part zero around it. -/
theorem re_holonomyCylinder_eq_zero {A : PairPath} {γ : ℝ → ℝ × ℍ[ℝ]} {Z Z' : ℝ → ℂ} {C : ℂ}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hC : C ≠ 0) (hZ : ∀ τ, HasDerivAt Z (Z' τ) τ)
    (hper : Z (2 * Real.pi) = Z 0) (hZ' : Continuous Z')
    (hpos : ∀ τ : ℝ, 0 < (Z τ / (C * Complex.exp (σ * τ * Complex.I))).re)
    (hA : ∀ τ, alongCurveCylinder A γ τ = ((Z' τ / Z τ).im / 4) • imUnit 0) :
    (holonomyCylinder A γ).re = 0 := by
  set e : ℝ → ℂ := fun τ => C * Complex.exp (σ * τ * Complex.I)
  set W : ℝ → ℂ := fun τ => Z τ / e τ
  have he : ∀ τ, e τ ≠ 0 := fun τ => mul_ne_zero hC (Complex.exp_ne_zero _)
  have hde : ∀ τ : ℝ, HasDerivAt e (e τ * (σ * Complex.I)) τ := fun τ => by
    have h1 := ((((hasDerivAt_id τ).ofReal_comp).const_mul (σ : ℂ)).mul_const Complex.I).cexp
    exact (h1.const_mul C).congr_deriv (by simp [e]; ring)
  have hWne : ∀ τ, W τ ≠ 0 := fun τ h => by
    have := hpos τ
    rw [show Z τ / (C * Complex.exp (σ * τ * Complex.I)) = W τ from rfl, h] at this
    simp at this
  have hZne : ∀ τ, Z τ ≠ 0 := fun τ h => hWne τ (by simp [W, h])
  set θ : ℝ → ℝ := fun τ => (σ * τ + (Complex.log (W τ)).im - (Complex.log (W 0)).im) / 4
  have hθ : ∀ τ, HasDerivAt θ ((Z' τ / Z τ).im / 4) τ := fun τ => by
    have h1 : HasDerivAt (fun r => Complex.log (W r))
        ((Z' τ * e τ - Z τ * (e τ * (σ * Complex.I))) / e τ ^ 2 / W τ) τ :=
      ((hZ τ).div (hde τ) (he τ)).clog_real (Or.inl (hpos τ))
    have h2 := ((((hasDerivAt_id τ).const_mul σ).add
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ h1)).sub_const
        (Complex.log (W 0)).im).div_const 4
    refine h2.congr_deriv ?_
    have e1 : (Z' τ * e τ - Z τ * (e τ * (σ * Complex.I))) / e τ ^ 2 / W τ =
        Z' τ / Z τ - σ * Complex.I := by
      simp only [W]
      field_simp [he τ, hZne τ]
    simp [e1]
  have hu : IsTransportCylinder A γ (2 * Real.pi)
      (fun τ => Real.cos (θ τ) • (1 : ℍ[ℝ]) - Real.sin (θ τ) • imUnit 0) := by
    refine ⟨by simp [θ], fun τ _ => ?_⟩
    refine (((hθ τ).cos.smul_const (1 : ℍ[ℝ])).sub
      ((hθ τ).sin.smul_const (imUnit 0))).congr_deriv ?_ |>.hasDerivWithinAt
    rw [hA]
    simp only [neg_mul, mul_sub, smul_mul_smul_comm, mul_one, imUnit_mul_self]
    module
  have hcont : Continuous fun τ => ‖((Z' τ / Z τ).im / 4) • imUnit 0‖ :=
    (((Complex.continuous_im.comp (hZ'.div (continuous_iff_continuousAt.2 fun τ =>
      (hZ τ).continuousAt) hZne)).div_const 4).smul continuous_const).norm
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).bddAbove_image
    hcont.continuousOn
  have h2π : 2 * Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  have h : ∃! v, ∃ u', IsTransportCylinder A γ (2 * Real.pi) u' ∧ u' (2 * Real.pi) = v :=
    ⟨_, ⟨_, hu, rfl⟩, fun v ⟨u', hu', e'⟩ => e' ▸
      eqOn_of_hasDerivWithinAt_neg_mul (α := alongCurveCylinder A γ) (K := K)
        (fun τ hτ => (hA τ).symm ▸ hK ⟨τ, Set.Ico_subset_Icc_self hτ, rfl⟩)
        hu'.2 hu.2 (hu'.1.trans hu.1.symm) h2π⟩
  rw [holonomyCylinder, dif_pos h, h.unique h.choose_spec.1 ⟨_, hu, rfl⟩]
  have hend : θ (2 * Real.pi) = σ * (Real.pi / 2) := by
    have : W (2 * Real.pi) = W 0 := by
      simp only [W, e, hper]
      congr 2
      rw [Complex.exp_eq_exp_iff_exists_int]
      rcases hσ with rfl | rfl
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨-1, by push_cast; ring⟩
    simp only [θ, this]
    ring
  rw [hend]
  rcases hσ with rfl | rfl <;> simp [show (imUnit 0).re = 0 from rfl]

/-- The model connection, with no sheet, is a singular model along the torus. -/
theorem isSingularModelAlong_model (s : ℝ) : IsSingularModelAlong (torus s) ∅ (model s) := by
  have hdom : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ sliceComplement (torus s) ∅ p.1 →
      p.2 ≠ 0 ∧ phaseNorm (p.1 - s) (height (‖p.2‖⁻¹ • p.2)) ≠ 0 := fun p hp => by
    refine ⟨fun e => ?_, phaseNorm_ne_zero hp.1 hp.2.1⟩
    have := hp.1
    simp [e] at this
  have hN : ∀ p : ℝ × ℍ[ℝ], p.2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ‖q.2‖⁻¹ • q.2) p := fun p hp =>
    ((contDiffAt_snd.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd
  refine ⟨⟨?_, fun a => ?_, fun t x => ?_⟩, fun p _ => ⟨Set.univ, fun _ _ => imUnit 0, 0, 0,
    isOpen_univ, trivial, contDiffOn_const, fun k => ⟨contDiffOn_const, contDiffOn_const⟩,
    fun t x hx _ => ⟨rfl, norm_imUnit 0, fun k => ?_, fun ⟨k, hk⟩ => by simp at hk⟩⟩,
    fun δ hδ hmeet => ⟨fun h0 htr => ?_, fun h => h.elim⟩⟩
  · refine ContDiffOn.congr (f := fun p : ℝ × ℍ[ℝ] =>
      timeCoeff (p.1 - s) (height (‖p.2‖⁻¹ • p.2)) • imUnit 0) (fun p hp => ?_) fun p hp => by
      simp only [restrict]
      rw [Set.indicator_of_mem (s := sliceComplement (torus s) ∅ p.1) hp]
      rfl
    obtain ⟨hp0, hD⟩ := hdom p hp
    exact (((contDiffAt_coeff (p := (p.1 - s, _)) hD).2.comp p ((contDiffAt_fst.sub
      contDiffAt_const).prodMk (contDiff_height.contDiffAt.comp p (hN p hp0)))).smul
        (contDiffAt_const (c := imUnit 0))).contDiffWithinAt
  · refine ContDiffOn.congr (f := fun p : ℝ × ℍ[ℝ] =>
      (spaceCoeff (p.1 - s) (height (‖p.2‖⁻¹ • p.2)) * grad (‖p.2‖⁻¹ • p.2) a) • imUnit 0)
      (fun p hp => ?_) fun p hp => by
      simp only [restrict]
      rw [Set.indicator_of_mem (s := sliceComplement (torus s) ∅ p.1) hp]
      rfl
    obtain ⟨hp0, hD⟩ := hdom p hp
    exact ((((contDiffAt_coeff (p := (p.1 - s, _)) hD).1.comp p ((contDiffAt_fst.sub
      contDiffAt_const).prodMk (contDiff_height.contDiffAt.comp p (hN p hp0)))).mul
        ((contDiff_grad a).contDiffAt.comp p (hN p hp0))).smul
          (contDiffAt_const (c := imUnit 0))).contDiffWithinAt
  · have hre : (imUnit 0).re = 0 := rfl
    by_cases hx : x ∈ sliceComplement (torus s) ∅ t <;> simp [restrict, model, hx, hre]
  · simpa using curvature_model hx.1 hx.2.1 k
  · set ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun y =>
      ⟨(δ y).1 - s - 1 / 2, timeBump ((δ y).1 - s) * height (δ y).2⟩
    obtain ⟨hn0, ht0, hh0⟩ := h0
    have hψs : ContDiff ℝ ∞ ψ := by
      have e : ψ = fun y => Complex.equivRealProdCLM.symm
          ((δ y).1 - s - 1 / 2, timeBump ((δ y).1 - s) * height (δ y).2) :=
        funext fun y => by apply Complex.ext <;> simp [ψ, Complex.equivRealProdCLM_symm_apply]
      rw [e]
      exact Complex.equivRealProdCLM.symm.contDiff.comp (((hδ.fst.sub contDiff_const).sub
        contDiff_const).prodMk ((timeBump_spec.1.comp (hδ.fst.sub contDiff_const)).mul
          (contDiff_height.comp hδ.snd)))
    have hev : ψ =ᶠ[𝓝 0] fun y => definingFn s (δ y).1 (‖(δ y).2‖⁻¹ • (δ y).2) := by
      have h1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖y‖ ≤ 1 :=
        eventually_of_mem (closedBall_mem_nhds 0 one_pos) fun y hy => by simpa using hy
      have h2 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
          (δ y).1 - s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) :=
        (hδ.fst.continuous.sub continuous_const).continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (by simp [ht0]; norm_num) (by simp [ht0]; norm_num))
      filter_upwards [h1, h2] with y hy1 hy2
      simp [ψ, definingFn, (hmeet y hy1).1, timeBump_middle hy2.1.le hy2.2.le]
    have hψ0 : ψ 0 = 0 := by apply Complex.ext <;> simp [ψ, ht0, hh0]
    have hsurj := htr Set.univ (definingFn s) trivial (isSurfaceFunctionOn_definingFn s)
    rw [← hev.fderiv_eq] at hsurj
    obtain ⟨C, σ, hC, hσ, hwind⟩ :=
      exists_winding (hψs.differentiable (by simp) 0).hasFDerivAt hψ0 hsurj
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hwind, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
      with r hr hr0 hr1
    set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => r • !₂[Real.cos τ, Real.sin τ]
    have hv : ContDiff ℝ ∞ v := by
      suffices h : ContDiff ℝ ∞ fun τ : ℝ => !₂[Real.cos τ, Real.sin τ] from h.const_smul r
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
    have hvn : ∀ τ, ‖v τ‖ = r := fun τ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    set γ : ℝ → ℝ × ℍ[ℝ] := fun τ => δ (v τ)
    have hγ : ContDiff ℝ ∞ γ := hδ.comp hv
    have hnorm : ∀ τ, ‖(γ τ).2‖ = 1 := fun τ => (hmeet _ (by rw [hvn]; exact hr1.le)).1
    symm
    refine re_holonomyCylinder_eq_zero hσ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') hC)
      (Z := fun τ => ψ (v τ)) (Z' := fun τ => deriv (fun τ => ψ (v τ)) τ)
      (fun τ => ((hψs.comp hv).differentiable (by simp) τ).hasDerivAt) (by simp [v])
      ((hψs.comp hv).continuous_deriv (by simp)) hr fun τ => ?_
    have hd : HasDerivAt γ (deriv γ τ) τ := (hγ.differentiable (by simp) τ).hasDerivAt
    have h1 : HasDerivAt (fun r => (γ r).1) (deriv γ τ).1 τ := hd.fst
    have h2 : HasDerivAt (fun r => (γ r).2) (deriv γ τ).2 τ := hd.snd
    have horth : ⟪(γ τ).2, (deriv γ τ).2⟫ = 0 := by
      have h3 := h2.norm_sq
      simp only [hnorm] at h3
      have := (hasDerivAt_const τ ((1 : ℝ) ^ 2)).unique h3
      linarith
    have h4 := hasDerivAt_height_sphere h2 (hnorm τ) horth
    have hb : HasDerivAt timeBump (deriv timeBump ((γ τ).1 - s)) ((γ τ).1 - s) :=
      (timeBump_spec.1.differentiable (by simp) _).hasDerivAt
    have hre := (h1.sub_const s).sub_const (1 / 2)
    have him := (hb.comp τ (h1.sub_const s)).mul h4
    have e : (fun τ => ψ (v τ)) = fun r => (((γ r).1 - s - 1 / 2 : ℝ) : ℂ) +
        ((timeBump ((γ r).1 - s) * height (γ r).2 : ℝ) : ℂ) * Complex.I :=
      funext fun r => by apply Complex.ext <;> simp [ψ, γ]
    have hZ : deriv (fun τ => ψ (v τ)) τ = _ := (congrArg (deriv · τ) e).trans
      (hre.ofReal_comp.add (him.ofReal_comp.mul_const Complex.I)).deriv
    rw [hZ, alongCurveCylinder, h1.deriv, alongCurve, h2.deriv]
    simp only [model, smul_smul, ← add_smul]
    congr 1
    simp [ψ, γ, Complex.div_im, Complex.normSq_apply, timeCoeff, spaceCoeff, phaseNorm]
    simp only [div_mul_eq_div_div_swap]
    ring

/-! ### The metric and the structure -/

/-- The component of the field of the structure along `e₁`, zero in the band `h² < 1/4`. -/
def fieldZero (x : ℍ[ℝ]) : ℝ := height x * Real.smoothTransition (4 * height x ^ 2 - 1)

/-- The squared length of the field, corrected off the sphere. -/
def fieldSq (x : ℍ[ℝ]) : ℝ :=
  fieldZero x ^ 2 + grad x 1 ^ 2 + grad x 2 ^ 2 + (‖x‖ ^ 2 - 1) ^ 2

/-- The length of the field. -/
def fieldLength (x : ℍ[ℝ]) : ℝ := Real.sqrt (fieldSq x)

/-- The field is smooth. -/
theorem contDiff_fieldZero : ContDiff ℝ ∞ fieldZero :=
  contDiff_height.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_height.pow 2)).sub contDiff_const))

/-- Its squared length is positive. -/
theorem fieldSq_pos (x : ℍ[ℝ]) : 0 < fieldSq x := by
  by_cases hx : ‖x‖ = 1
  · by_cases hb : 1 / 2 ≤ height x ^ 2
    · have h1 : Real.smoothTransition (4 * height x ^ 2 - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      simp only [fieldSq, fieldZero, h1, mul_one]
      nlinarith [sq_nonneg (grad x 1), sq_nonneg (grad x 2), sq_nonneg (‖x‖ ^ 2 - 1)]
    · have := grad_sq hx
      simp only [fieldSq]
      nlinarith [sq_nonneg (fieldZero x), sq_nonneg (‖x‖ ^ 2 - 1)]
  · have h0 : ‖x‖ ^ 2 - 1 ≠ 0 := fun e => hx
      ((sq_eq_sq₀ (norm_nonneg x) zero_le_one).1 (by linarith))
    simp only [fieldSq]
    nlinarith [sq_nonneg (fieldZero x), sq_nonneg (grad x 1), sq_nonneg (grad x 2),
      mul_self_pos.2 h0]

/-- The squared length and the length are smooth. -/
theorem contDiff_fieldLength : ContDiff ℝ ∞ fieldSq ∧ ContDiff ℝ ∞ fieldLength := by
  have h : ContDiff ℝ ∞ fieldSq := (((contDiff_fieldZero.pow 2).add ((contDiff_grad 1).pow 2)).add
    ((contDiff_grad 2).pow 2)).add (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)
  exact ⟨h, h.sqrt fun x => (fieldSq_pos x).ne'⟩

/-- On the sphere the square of the length is that of the field. -/
theorem fieldLength_sq {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    fieldLength x ^ 2 = fieldZero x ^ 2 + grad x 1 ^ 2 + grad x 2 ^ 2 := by
  rw [fieldLength, Real.sq_sqrt (fieldSq_pos x).le, fieldSq, hx]
  ring

/-- The matrix of the structure of the field `(p, q, r)` of length `m`. -/
def fieldJ (p q r m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -p, -q, -r; p / m ^ 2, 0, -r / m, q / m; q / m ^ 2, r / m, 0, -p / m;
    r / m ^ 2, -q / m, p / m, 0]

/-- The square of the structure is `-1`, it is positive, and it is orthogonal for the product of
`dt²` and `m²` times the round metric. -/
theorem fieldJ_spec {p q r m : ℝ} (hm : 0 < m) (h : m ^ 2 = p ^ 2 + q ^ 2 + r ^ 2) :
    fieldJ p q r m * fieldJ p q r m = -1 ∧ IsPositive (fieldJ p q r m) ∧
      (fieldJ p q r m).transpose *
          !![1, 0, 0, 0; 0, m ^ 2, 0, 0; 0, 0, m ^ 2, 0; 0, 0, 0, m ^ 2] * fieldJ p q r m =
        !![1, 0, 0, 0; 0, m ^ 2, 0, 0; 0, 0, m ^ 2, 0; 0, 0, 0, m ^ 2] := by
  have hm' := hm.ne'
  refine ⟨?_, fun w => ?_, ?_⟩
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [fieldJ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;> first | ring1 | linear_combination h
  · have e : (Matrix.of ![Pi.single 0 1, (fieldJ p q r m).mulVec (Pi.single 0 1), w,
        (fieldJ p q r m).mulVec w]).det =
        ((q * w 3 - r * w 2) ^ 2 + (r * w 1 - p * w 3) ^ 2 + (p * w 2 - q * w 1) ^ 2) / m ^ 3 := by
      simp [fieldJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct]
      field_simp
      ring
    rw [e]
    positivity
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [fieldJ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;> first | ring1 | linear_combination h | linear_combination -h

/-- The structure. -/
def torusJ : Gram4 := fun _ x => fieldJ (fieldZero x) (grad x 1) (grad x 2) (fieldLength x)

/-- The square of the differential of the defining function, as a matrix. -/
def coneMatrix (x : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, grad x 1 ^ 2, grad x 1 * grad x 2;
    0, 0, grad x 2 * grad x 1, grad x 2 ^ 2]

/-- The product part of the metric. -/
def baseMatrix (x : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, fieldSq x, 0, 0; 0, 0, fieldSq x, 0; 0, 0, 0, fieldSq x]

/-- The cut-off of the cone term. -/
def coneCutoff (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  timeBump t * Real.smoothTransition (1 - 4 * height x ^ 2)

/-- The metric of the torus at the time `1/2`. -/
def gram : Gram4 := fun t x =>
  baseMatrix x + (coneCutoff t x / (4 * ‖definingFn 0 t x‖)) • coneMatrix x

/-- Before and after the piece and outside the band the metric is the product. -/
theorem gram_outside {t : ℝ} {x : ℍ[ℝ]} (h : t ≤ 0 ∨ 1 ≤ t ∨ 1 / 4 ≤ height x ^ 2) :
    gram t x = baseMatrix x := by
  have e : coneCutoff t x = 0 := by
    rcases h with h | h | h
    · simp [coneCutoff, (timeBump_outside (Or.inl h)).1]
    · simp [coneCutoff, (timeBump_outside (Or.inr h)).1]
    · rw [coneCutoff, Real.smoothTransition.zero_of_nonpos (x := 1 - 4 * height x ^ 2)
        (by linarith), mul_zero]
  simp [gram, e]

/-- The structure is orthogonal for the metric. -/
theorem gram_orthogonal (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (t' : ℝ) :
    (torusJ t' x).transpose * gram t x * torusJ t' x = gram t x := by
  have hm : 0 < fieldLength x := Real.sqrt_pos.2 (fieldSq_pos x)
  have hsq : fieldSq x = fieldLength x ^ 2 := (Real.sq_sqrt (fieldSq_pos x).le).symm
  have hb := (fieldJ_spec hm (fieldLength_sq hx)).2.2
  rw [gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    show (torusJ t' x).transpose * baseMatrix x * torusJ t' x = baseMatrix x by
      rw [torusJ, baseMatrix, hsq]; exact hb]
  congr 1
  by_cases hc : coneCutoff t x = 0
  · simp [hc]
  congr 1
  have hp : fieldZero x = 0 := by
    rw [fieldZero, Real.smoothTransition.zero_of_nonpos ?_, mul_zero]
    by_contra hh
    exact hc (by rw [coneCutoff, Real.smoothTransition.zero_of_nonpos (x := 1 - 4 * height x ^ 2)
      (by linarith), mul_zero])
  have h := fieldLength_sq hx
  rw [hp] at h
  have hm' := hm.ne'
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [torusJ, fieldJ, coneMatrix, hp, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> first | ring1 | linear_combination h | linear_combination -h |
      linear_combination (grad x 1 ^ 2 + grad x 2 ^ 2 + fieldLength x ^ 2) * h |
      linear_combination -(grad x 1 ^ 2 + grad x 2 ^ 2 + fieldLength x ^ 2) * h

/-- The metric moved by `s` is an orbifold metric along the torus moved by `s`. -/
theorem isOrbifoldMetricAlong_gram (s : ℝ) :
    IsOrbifoldMetricAlong (torus s) fun t x => gram (t - s) x := by
  refine ⟨fun t x _ _ => ?_, fun t₀ x₀ _ => ⟨Set.univ, definingFn s, fun p =>
    p.2.1 ^ 2 + fieldSq p.1.2.1 * ∑ k, tangentComp p.1.2.1 k p.2.2.1 ^ 2 +
      coneCutoff (p.1.1 - s) p.1.2.1 * (p.2.2.2.re ^ 2 + p.2.2.2.im ^ 2), trivial,
    isSurfaceFunctionOn_definingFn s, ?_, ?_, ?_, ?_⟩⟩
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [gram, baseMatrix, coneMatrix] <;>
      first | ring1 | exact Or.inl (by ring)
  · have hx : ContDiff ℝ ∞ fun p : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) => p.1.2.1 :=
      contDiff_fst.snd.fst
    refine ((contDiff_snd.fst.pow 2).add ((contDiff_fieldLength.1.comp hx).mul
      (ContDiff.sum fun k _ => ((hx.mul contDiff_const).inner ℝ contDiff_snd.snd.fst).pow 2))).add
        (((timeBump_spec.1.comp (contDiff_fst.fst.sub contDiff_const)).mul
          (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
            ((contDiff_height.comp hx).pow 2))))).mul ?_)
    exact ((Complex.reCLM.contDiff.comp contDiff_snd.snd.snd).pow 2).add
      ((Complex.imCLM.contDiff.comp contDiff_snd.snd.snd).pow 2)
  · intro p ξ r
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, tangentComp, real_inner_smul_right,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Fin.sum_univ_three]
    ring
  · intro t x w hw hw0 c
    have hn : ‖definingFn 0 (t - s) x‖ = Complex.normSq w := by
      rw [show definingFn 0 (t - s) x = definingFn s t x by simp [definingFn], ← hw.2.2, norm_pow,
        Complex.normSq_eq_norm_sq]
    have hc : ∀ k, tangentComp x k (liftVector x c (surfaceDeriv (definingFn s) (t, x) c /
        (2 * w))).2.1 = c k.succ := fun k => tangentComp_sum hw.1 _ k
    simp only [hc]
    simp only [liftVector, surfaceDeriv_definingFn, gram, Matrix.add_apply, Matrix.smul_apply,
      hn]
    have hz : ∀ a b : ℝ, ((⟨a, b⟩ : ℂ) / (2 * w)).re ^ 2 + ((⟨a, b⟩ : ℂ) / (2 * w)).im ^ 2 =
        (a ^ 2 + b ^ 2) / (4 * Complex.normSq w) := fun a b => by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_div, map_mul, Complex.normSq_mk]
      norm_num [Complex.normSq_apply]
      ring_nf
    rw [hz]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, baseMatrix, coneMatrix,
      show grad x 0 = 0 from rfl]
    ring
  · intro t x w hw c z hz hne
    have hc : ∀ k, tangentComp x k (liftVector x c z).2.1 = c k.succ :=
      fun k => tangentComp_sum hw.1 _ k
    simp only [hc]
    show 0 < c 0 ^ 2 + fieldSq x * ∑ k : Fin 3, c k.succ ^ 2 +
      coneCutoff (t - s) x * (z.re ^ 2 + z.im ^ 2)
    have h1 : 0 ≤ coneCutoff (t - s) x * (z.re ^ 2 + z.im ^ 2) :=
      mul_nonneg (mul_nonneg (timeBump_spec.2 _) (Real.smoothTransition.nonneg _)) (by positivity)
    by_cases hc0 : c = 0
    · have hz0 := hne.resolve_left (not_not.2 hc0)
      have hw0 : w = 0 := by
        subst hc0
        have e : surfaceDeriv (definingFn s) (t, x) (0 : Fin 4 → ℝ) = 0 := by
          rw [surfaceDeriv_definingFn]
          apply Complex.ext <;> simp
        simpa [e, hz0] using hz
      obtain ⟨-, ht, hh⟩ := ((isSurfaceFunctionOn_definingFn s).2.2.1 t x hw.1 trivial).1
        (by rw [← hw.2.2, hw0]; simp)
      have he : coneCutoff (t - s) x = 1 := by
        simp only at ht hh
        rw [coneCutoff, timeBump_middle (by linarith) (by linarith), one_mul, hh]
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      have : 0 < z.re ^ 2 + z.im ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply]
        exact Complex.normSq_pos.2 hz0
      subst hc0
      simp [he]
      linarith
    · obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hc0
      have hk := fieldSq_pos x
      revert hμ
      refine Fin.cases (fun hμ => ?_) (fun k hμ => ?_) μ
      · have : 0 < c 0 ^ 2 := by simpa using sq_pos_of_ne_zero hμ
        have : 0 ≤ fieldSq x * ∑ k : Fin 3, c k.succ ^ 2 := by positivity
        linarith
      · have : 0 < ∑ l : Fin 3, c l.succ ^ 2 := Finset.sum_pos' (fun l _ => sq_nonneg _)
          ⟨k, Finset.mem_univ k, by simpa using sq_pos_of_ne_zero hμ⟩
        have := mul_pos hk this
        nlinarith [sq_nonneg (c 0)]

/-- The entries of the structure are smooth. -/
theorem contDiff_torusJ (μ ν : Fin 4) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => torusJ 0 x μ ν := by
  have hm : ∀ x, fieldLength x ≠ 0 := fun x => (Real.sqrt_pos.2 (fieldSq_pos x)).ne'
  have hL := contDiff_fieldLength.2
  fin_cases μ <;> fin_cases ν <;> simp [torusJ, fieldJ] <;>
    first
      | exact contDiff_const
      | exact contDiff_fieldZero.neg
      | exact (contDiff_grad _).neg
      | exact contDiff_fieldZero.div (hL.pow 2) fun x => pow_ne_zero 2 (hm x)
      | exact (contDiff_grad _).div (hL.pow 2) fun x => pow_ne_zero 2 (hm x)
      | exact (contDiff_grad _).div hL hm
      | exact contDiff_fieldZero.div hL hm
      | exact (contDiff_grad _).neg.div hL hm
      | exact contDiff_fieldZero.neg.div hL hm

/-- The structure is almost complex, and the torus moved by `s` is a complex curve. -/
theorem isAlmostComplex_structure (s : ℝ) : IsAlmostComplex (torus s) torusJ := by
  have hζ := isSurfaceFunctionOn_definingFn s
  have hn : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ‖p.2‖⁻¹ • p.2) {p | p.2 ≠ 0} := fun p hp =>
    ((contDiffAt_snd.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd
      |>.contDiffWithinAt
  refine IsSurface.isAlmostComplex ⟨fun p hp => hp.1, fun t x _ => ⟨_, _, Set.mem_univ _, hζ⟩⟩
    (fun μ ν => (contDiff_torusJ μ ν).comp_contDiffOn hn)
    (fun t x hx => (fieldJ_spec (Real.sqrt_pos.2 (fieldSq_pos x)) (fieldLength_sq hx)).1)
    (fun t x hx => (fieldJ_spec (Real.sqrt_pos.2 (fieldSq_pos x)) (fieldLength_sq hx)).2.1)
    fun ⟨t, x⟩ ⟨hx, _, h0⟩ => ⟨_, _, Set.mem_univ _, hζ, fun c hc => ?_⟩
  have h := fieldLength_sq hx
  have hp : fieldZero x = 0 := by rw [fieldZero, h0, zero_mul]
  have hm : fieldLength x ≠ 0 := (Real.sqrt_pos.2 (fieldSq_pos x)).ne'
  have h1 : surfaceDeriv (definingFn s) (t, x) ((torusJ t x).mulVec c) =
      Complex.I * surfaceDeriv (definingFn s) (t, x) c := by
    rw [surfaceDeriv_definingFn, surfaceDeriv_definingFn]
    apply Complex.ext <;> simp [torusJ, fieldJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three, show grad x 0 = 0 from rfl, hp]
    · ring
    · field_simp
      rw [hp] at h
      linear_combination -c 0 * h
  rw [h1, hc, mul_zero]

end MovingTorus

end SingularInstanton
