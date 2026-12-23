/-
A closed curve in the flat three-torus that touches a torus, on which it is odd.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusData
import Canon.Lemmas.InstantonFloer.Admissible.TurnedFibres
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ThreeTorus

/-!
# A curve that touches a torus

The closed curve `(sin t, 0, t - sin t) / 2π` in `ℝ³ / ℤ³` meets the torus where the third coordinate
vanishes in one point, where it is tangent to it.  It still runs once through the torus: it crosses
the parallel tori, and those to which it is transverse an odd number of times.

## Main definitions and results

* `Supplements.touchingCircle`: the curve.
* `Supplements.not_isTransverseCurve_touchingCircle`: it is not transverse to the torus.
* `Supplements.exists_odd_touchingCircle`: it is odd on a parallel torus.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Supplements

open InstantonFloer.Admissible FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open InstantonFloer.Admissible.TorusModel (crossTorus)
open Manifold (FlatTorus circleDescent)
open Manifold.FlatTorus (torusPhase proj proj_surjective isLocalDiffeomorph_proj)

/-- The line `(sin t, 0, t - sin t) / 2π` of `ℝ³`. -/
def touchingLine (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin t / (2 * Real.pi), 0, (t - Real.sin t) / (2 * Real.pi)]

/-- The closed curve of this line in the flat torus. -/
def touchingCircle : Circle → FlatTorus 3 :=
  circleDescent fun t => proj (touchingLine t)

theorem contDiff_touchingLine : ContDiff ℝ ∞ touchingLine := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  exacts [Real.contDiff_sin.div_const _, contDiff_const,
    (contDiff_id.sub Real.contDiff_sin).div_const _]

theorem periodic_touchingLine : Function.Periodic (fun t => proj (touchingLine t)) (2 * Real.pi) :=
  fun t => by
    have h : touchingLine (t + 2 * Real.pi) = touchingLine t + EuclideanSpace.single 2 (1 : ℝ) := by
      ext i
      fin_cases i
      · simp [touchingLine]
      · simp [touchingLine]
      · simp only [touchingLine, Real.sin_add_two_pi]
        simp
        field_simp
        ring
    simp only [h, Manifold.FlatTorus.proj_add_single_one]

theorem touchingCircle_exp (t : ℝ) : touchingCircle (Circle.exp t) = proj (touchingLine t) :=
  Manifold.circleDescent_exp periodic_touchingLine t

theorem contMDiff_touchingCircle : ContMDiff (𝓡 1) (𝓡 3) ∞ touchingCircle := by
  refine ((Manifold.isLocalDiffeomorph_circleExp (n := ∞)).contMDiff_comp_iff
    Circle.exp_surjective).1 ?_
  rw [show touchingCircle ∘ Circle.exp = proj ∘ touchingLine from funext touchingCircle_exp]
  exact (Manifold.FlatTorus.contMDiff_proj ∞).comp contDiff_touchingLine.contMDiff

theorem contMDiff_torusCoordinate (i : Fin 3) : ContMDiff (𝓡 3) (𝓡 1) ∞ (torusCoordinate i) := by
  refine ((isLocalDiffeomorph_proj ∞).contMDiff_comp_iff proj_surjective).1 ?_
  rw [show torusCoordinate i ∘ proj = Circle.exp ∘ fun x => 2 * Real.pi * x i from
    funext (torusCoordinate_proj i)]
  exact contMDiff_circleExp.comp (contDiff_const.mul
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).contMDiff

/-- The sum of the first and the third coordinate runs once around the circle on the curve. -/
theorem torusCoordinate_mul_touchingCircle (ζ : Circle) :
    torusCoordinate 0 (touchingCircle ζ) * torusCoordinate 2 (touchingCircle ζ) = ζ := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  rw [touchingCircle_exp, torusCoordinate_proj, torusCoordinate_proj, ← Circle.exp_add]
  congr 1
  simp only [touchingLine]
  simp
  field_simp
  ring

/-- The map to the circle whose fibre is the torus, on the curve. -/
theorem map_touchingCircle (ζ : Circle) :
    crossTorus.map (touchingCircle ζ) = ζ * Complex.exp (-(ζ : ℂ).im * Complex.I) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  have h : (Circle.exp t : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [touchingCircle_exp, h, Circle.coe_exp, ← Complex.exp_add]
  refine (Manifold.FlatTorus.torusPhase_proj _ _).trans ?_
  congr 1
  simp [Pi.single_apply, touchingLine]
  field_simp
  ring

theorem isCircleMap_crossTorus : IsCircleMap crossTorus.map :=
  ⟨GaugeAnalysis.TwistedTorus.contMDiff_thirdPhase, fun m => Manifold.FlatTorus.norm_torusPhase _ m⟩

/-- The curve is a closed curve: it is transverse to the fibres of some map to the circle. -/
theorem isTransverseCurve_touchingCircle : IsTransverseCurve (𝓡 3)
    (fun y => ((torusCoordinate 0 y * torusCoordinate 2 y : Circle) : ℂ)) (range touchingCircle) :=
  have h := (contMDiff_torusCoordinate 0).mul (contMDiff_torusCoordinate 2)
  isTransverseCurve_range contMDiff_touchingCircle h torusCoordinate_mul_touchingCircle h (b := 1)
    (n := 1) (fun h => absurd h one_ne_zero) fun ζ => by
      rw [torusCoordinate_mul_touchingCircle, one_mul, zpow_one]

/-- **The curve touches the torus**: it is not transverse to it. -/
theorem not_isTransverseCurve_touchingCircle :
    ¬IsTransverseCurve (𝓡 3) crossTorus.map (range touchingCircle) := by
  rintro ⟨n, c, -, -, hw, hc⟩
  have h1 : touchingCircle 1 ∈ ⋃ k, range (c k) := hw ▸ mem_range_self _
  obtain ⟨k, ζ, hk⟩ := mem_iUnion.1 h1
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  have h2 : crossTorus.map (c k (Circle.exp t)) = 1 := by
    rw [hk, map_touchingCircle]
    simp
  refine (hc k t).2 h2 ((angularForm_circle_eq isCircleMap_crossTorus.1 (c k) h2).trans ?_)
  let u : ℝ → ℂ := fun s => ((torusCoordinate 0 (c k (Circle.exp s)) *
    torusCoordinate 2 (c k (Circle.exp s)) : Circle) : ℂ)
  have h3 : ∀ s, crossTorus.map (c k (Circle.exp s)) = u s * Complex.exp (-(u s).im * Complex.I) :=
    fun s => by
      have h4 : c k (Circle.exp s) ∈ range touchingCircle :=
        hw ▸ mem_iUnion.2 ⟨k, mem_range_self _⟩
      obtain ⟨ζ, hζ⟩ := h4
      have h5 : u s = ζ :=
        congrArg (fun z : Circle => (z : ℂ)) (hζ ▸ torusCoordinate_mul_touchingCircle ζ)
      rw [h5, ← hζ, map_touchingCircle]
  have h5 : u t = 1 :=
    congrArg (fun z : Circle => (z : ℂ)) (hk ▸ torusCoordinate_mul_touchingCircle 1)
  have h6 : DifferentiableAt ℝ u t := by
    have h7 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ u := Manifold.contMDiff_circle_coe.comp
      (((contMDiff_torusCoordinate 0).mul (contMDiff_torusCoordinate 2)).comp
        ((c k).contMDiff.comp contMDiff_circleExp))
    exact h7.contDiff.differentiable (by simp) t
  have h8 := h6.hasDerivAt
  have h9 : HasDerivAt (fun s => (u s).im) (deriv u t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h8
  have h10 := h8.mul ((h9.ofReal_comp.neg.mul_const Complex.I).cexp)
  rw [funext h3]
  refine (congrArg (fun v : ℂ => (2 * Real.pi)⁻¹ * v.im) h10.deriv).trans ?_
  simp [h5]

/-- **The curve is odd on the torus**: a parallel torus is crossed transversely in an odd number of
points. -/
theorem exists_odd_touchingCircle : ∃ z : Circle,
    IsTransverseCurve (𝓡 3) (fun y => z * crossTorus.map y) (range touchingCircle) ∧
      Odd (range touchingCircle ∩ {y | z * crossTorus.map y = 1}).ncard := by
  obtain ⟨z, hz⟩ :=
    exists_isTransverseCurve_turn isTransverseCurve_touchingCircle isCircleMap_crossTorus
  refine ⟨z, hz, ?_⟩
  have hc : IsCircles (range touchingCircle)
      fun _ : Fin 1 => (⟨touchingCircle, contMDiff_touchingCircle⟩ : C^∞⟮𝓡 1, Circle; 𝓡 3, _⟯) :=
    have h := (contMDiff_torusCoordinate 0).mul (contMDiff_torusCoordinate 2)
    ⟨fun _ => Function.LeftInverse.isEmbedding
      (f := fun y => torusCoordinate 0 y * torusCoordinate 2 y) torusCoordinate_mul_touchingCircle
      h.continuous contMDiff_touchingCircle.continuous,
      fun k l hkl => absurd (Subsingleton.elim k l) hkl, (iUnion_const _).symm, fun _ =>
        mfderiv_circle_ne_zero contMDiff_touchingCircle h torusCoordinate_mul_touchingCircle⟩
  refine (hc.odd_ncard_iff (isCircleMap_turn isCircleMap_crossTorus z) hz (m := 1)
    fun _ => hasDegree_turn ⟨fun t => t - Real.sin (2 * Real.pi * t) / (2 * Real.pi), by fun_prop,
      fun t => ?_, fun t => ?_⟩ z).2 (by simp)
  · simp only [mul_add, mul_one, Real.sin_add_two_pi]
    simp
    ring
  · have h : (Circle.exp (2 * Real.pi * t) : ℂ).im = Real.sin (2 * Real.pi * t) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine (map_touchingCircle _).trans ?_
    rw [h, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

end Supplements
