/-
A density on the plane whose lattice translates sum to one.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisLoop
import Canon.Lemmas.InstantonFloer.Closed.LoopSobolev
import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Averages along the axis loops of the flat torus

The density `4 χ (2 y₀) χ (2 y₁)`, `χ` a bump whose integer translates sum to one, is supported
in the open disc and has integral one, and the averages of a function over the loops of one axis
for this density are its integral over the torus.

## Main definitions

* `GaugeAnalysis.TorusTrajectory.axisDensity`.

## Main results

* `GaugeAnalysis.TorusTrajectory.integral_axisLoopMap`: the average is the integral over the torus.
-/

open scoped Manifold ContDiff
open MeasureTheory Set
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj haar)

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- A bump on the line, supported in `[-1, 1]`, whose translates by the integers sum to one. -/
def unitBump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

/-- The bump is smooth. -/
theorem contDiff_unitBump : ContDiff ℝ ∞ unitBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

/-- The bump vanishes at distance at least one from the origin. -/
theorem unitBump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : unitBump t = 0 := by
  rw [unitBump, sub_eq_zero]
  rcases le_abs.1 ht with h | h
  · rw [Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le (by linarith)]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- The bump is non-negative. -/
theorem unitBump_nonneg (t : ℝ) : 0 ≤ unitBump t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

/-- **A periodic function averages to its mean.** -/
theorem integral_unitBump_mul {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1) :
    ∫ t, unitBump t * f t = ∫ t in (0 : ℝ)..1, f t := by
  have hc : Continuous fun t => unitBump t * f t := contDiff_unitBump.continuous.mul hf
  have hS : Continuous fun t => Real.smoothTransition t * f t :=
    Real.smoothTransition.continuous.mul hf
  have h0 : ∫ t, unitBump t * f t = ∫ t in (-1 : ℝ)..1, unitBump t * f t := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rw [unitBump_eq_zero (le_abs.2 (ht.symm.imp le_of_lt fun h => by linarith)), zero_mul]
  have h1 : ∫ t in (-1 : ℝ)..1, Real.smoothTransition (t + 1) * f t =
      ∫ t in (0 : ℝ)..2, Real.smoothTransition t * f t := by
    have h := intervalIntegral.integral_comp_add_right
      (fun t => Real.smoothTransition t * f t) (1 : ℝ) (a := -1) (b := 1)
    simp only [hp _] at h
    rw [h]
    norm_num
  have h2 : ∫ t in (1 : ℝ)..2, Real.smoothTransition t * f t = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_congr (g := f) fun t ht => ?_]
    · have := hp.intervalIntegral_add_eq 1 0
      norm_num at this
      exact this
    · rw [uIcc_of_le (by norm_num)] at ht
      simp [Real.smoothTransition.one_of_one_le ht.1]
  have h3 : ∫ t in (-1 : ℝ)..0, Real.smoothTransition t * f t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by norm_num)] at ht
    simp [Real.smoothTransition.zero_of_nonpos ht.2]
  rw [h0]
  simp only [unitBump, sub_mul]
  have hS1 : Continuous fun t => Real.smoothTransition (t + 1) * f t :=
    (Real.smoothTransition.continuous.comp (by fun_prop)).mul hf
  rw [intervalIntegral.integral_sub (hS1.intervalIntegrable _ _) (hS.intervalIntegrable _ _), h1,
    ← intervalIntegral.integral_add_adjacent_intervals (hS.intervalIntegrable 0 1)
      (hS.intervalIntegrable 1 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hS.intervalIntegrable (-1) 0)
      (hS.intervalIntegrable 0 1), h2, h3]
  ring

/-- The density on the plane. -/
def axisDensity (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * (unitBump (2 * y 0) * unitBump (2 * y 1))

/-- The density is smooth. -/
theorem contDiff_axisDensity : ContDiff ℝ ∞ axisDensity := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_const.mul ((contDiff_unitBump.comp (contDiff_const.mul (hp 0))).mul
    (contDiff_unitBump.comp (contDiff_const.mul (hp 1))))

/-- The density is non-negative. -/
theorem axisDensity_nonneg (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ axisDensity y :=
  mul_nonneg (by norm_num) (mul_nonneg (unitBump_nonneg _) (unitBump_nonneg _))

/-- The density is supported inside the disc. -/
theorem axisDensity_eq_zero {y : EuclideanSpace ℝ (Fin 2)} (hy : 3 / 4 ≤ ‖y‖) :
    axisDensity y = 0 := by
  by_contra h
  have hi : ∀ i, |2 * y i| < 1 := fun i => not_le.1 fun hle => h <| by
    rw [axisDensity]
    fin_cases i
    · rw [unitBump_eq_zero (t := 2 * y 0) hle, zero_mul, mul_zero]
    · rw [unitBump_eq_zero (t := 2 * y 1) hle, mul_zero, mul_zero]
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  obtain ⟨a0, b0⟩ := abs_lt.1 (hi 0)
  obtain ⟨a1, b1⟩ := abs_lt.1 (hi 1)
  nlinarith [norm_nonneg y]

/-- The integral against the density as a repeated integral. -/
theorem integral_axisDensity_mul {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG : Continuous G) :
    ∫ y, axisDensity y * G y =
      ∫ u, unitBump u * ∫ v, unitBump v * G !₂[u / 2, v / 2] := by
  set F : ℝ × ℝ → ℝ := fun z =>
    unitBump (2 * z.1) * (unitBump (2 * z.2) * (4 * G !₂[z.1, z.2])) with hF
  have hP := InstantonFloer.Closed.LoopSobolev.measurePreserving_toPlane
  have hc : Continuous fun y => axisDensity y * G y := contDiff_axisDensity.continuous.mul hG
  have hcF : Continuous F :=
    (contDiff_unitBump.continuous.comp (by fun_prop)).mul
      ((contDiff_unitBump.continuous.comp (by fun_prop)).mul
        (continuous_const.mul (hG.comp (by fun_prop))))
  have hsF : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1)))
      fun z hz => ?_
    rw [mem_Icc, Prod.le_def, Prod.le_def, not_and_or, not_and_or, not_and_or] at hz
    simp only [not_le] at hz
    rcases hz with (h | h) | h | h
    all_goals first
      | (simp [F, unitBump_eq_zero (t := 2 * z.1) (le_abs.2 (Or.inl (by linarith)))])
      | (simp [F, unitBump_eq_zero (t := 2 * z.1) (le_abs.2 (Or.inr (by linarith)))])
      | (simp [F, unitBump_eq_zero (t := 2 * z.2) (le_abs.2 (Or.inl (by linarith)))])
      | (simp [F, unitBump_eq_zero (t := 2 * z.2) (le_abs.2 (Or.inr (by linarith)))])
  rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hc.aestronglyMeasurable]
  have hval : ∀ z : ℝ × ℝ, axisDensity !₂[z.1, z.2] * G !₂[z.1, z.2] = F z := fun z => by
    simp [axisDensity, F]
    ring
  simp only [hval]
  rw [Measure.volume_eq_prod, integral_prod _ (hcF.integrable_of_hasCompactSupport hsF)]
  have hin : ∀ u, ∫ v, unitBump (2 * v) * (4 * G !₂[u, v]) =
      2 * ∫ v, unitBump v * G !₂[u, v / 2] := fun u => by
    have h := Measure.integral_comp_mul_left (fun v => unitBump v * G !₂[u, v / 2]) (2 : ℝ)
    simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), smul_eq_mul] at h
    rw [show (fun v => unitBump (2 * v) * (4 * G !₂[u, v])) =
        fun v => 4 * (unitBump (2 * v) * G !₂[u, v]) from funext fun v => by ring,
      integral_const_mul, h, abs_of_pos (by norm_num)]
    ring
  simp only [hF, integral_const_mul, hin]
  have h := Measure.integral_comp_mul_left
    (fun u => unitBump u * ∫ v, unitBump v * G !₂[u / 2, v / 2]) (2 : ℝ)
  simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), smul_eq_mul] at h
  rw [show (fun u => unitBump (2 * u) * (2 * ∫ v, unitBump v * G !₂[u, v / 2])) =
      fun u => 2 * (unitBump (2 * u) * ∫ v, unitBump v * G !₂[u, v / 2]) from
      funext fun u => by ring, integral_const_mul, h, abs_of_pos (by norm_num)]
  ring

/-- The density has integral one. -/
theorem integral_axisDensity : ∫ y, axisDensity y = 1 := by
  have h := integral_axisDensity_mul (G := fun _ => 1) continuous_const
  have h1 := integral_unitBump_mul (f := fun _ : ℝ => (1 : ℝ)) continuous_const fun _ => rfl
  simp only [mul_one, intervalIntegral.integral_const, sub_zero, one_smul] at h h1
  rw [h]
  simp [h1]

/-- The point with coordinates `t`, `u`, `v` along and across the axis `a`. -/
def boxPoint (a : Fin 3) (t u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint a (t, !₂[u / 2, v / 2])

/-- Its coordinates. -/
theorem boxPoint_apply (a : Fin 3) (t u v : ℝ) :
    boxPoint a t u v a = t ∧ boxPoint a t u v (a + 1) = u ∧ boxPoint a t u v (a + 2) = v := by
  obtain ⟨h0, h1, h2⟩ := axisPoint_apply a t !₂[u / 2, v / 2]
  refine ⟨h0, h1.trans ?_, h2.trans ?_⟩ <;> simp <;> ring

/-- The coordinates along and across an axis determine a point. -/
theorem eq_of_axis_coords {a : Fin 3} {x y : EuclideanSpace ℝ (Fin 3)} (h0 : x a = y a)
    (h1 : x (a + 1) = y (a + 1)) (h2 : x (a + 2) = y (a + 2)) : x = y := by
  ext i
  have hi : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 := by decide
  rcases hi a i with rfl | rfl | rfl <;> assumption

/-- The point is additive in its coordinates. -/
theorem boxPoint_add (a : Fin 3) (b c d t u v : ℝ) :
    boxPoint a b c d + boxPoint a t u v = boxPoint a (b + t) (c + u) (d + v) := by
  obtain ⟨e0, e1, e2⟩ := boxPoint_apply a b c d
  obtain ⟨f0, f1, f2⟩ := boxPoint_apply a t u v
  obtain ⟨g0, g1, g2⟩ := boxPoint_apply a (b + t) (c + u) (d + v)
  refine eq_of_axis_coords (a := a) ?_ ?_ ?_ <;>
    simp only [PiLp.add_apply, e0, e1, e2, f0, f1, f2, g0, g1, g2]

/-- A unit step in one of the coordinates does not move the point on the torus. -/
theorem proj_boxPoint_add_one (a : Fin 3) (w : EuclideanSpace ℝ (Fin 3)) (t u v : ℝ) :
    proj (w + boxPoint a (t + 1) u v) = proj (w + boxPoint a t u v) ∧
      proj (w + boxPoint a t (u + 1) v) = proj (w + boxPoint a t u v) ∧
      proj (w + boxPoint a t u (v + 1)) = proj (w + boxPoint a t u v) := by
  obtain ⟨e0, e1, e2⟩ := boxPoint_apply a t u v
  have key : ∀ (i : Fin 3) (t' u' v' : ℝ),
      t' = t + (if i = a then 1 else 0) → u' = u + (if i = a + 1 then 1 else 0) →
      v' = v + (if i = a + 2 then 1 else 0) →
      proj (w + boxPoint a t' u' v') = proj (w + boxPoint a t u v) := fun i t' u' v' h0 h1 h2 => by
    subst h0 h1 h2
    obtain ⟨g0, g1, g2⟩ := boxPoint_apply a (t + if i = a then 1 else 0)
      (u + if i = a + 1 then 1 else 0) (v + if i = a + 2 then 1 else 0)
    have : boxPoint a (t + if i = a then 1 else 0) (u + if i = a + 1 then 1 else 0)
        (v + if i = a + 2 then 1 else 0) =
        boxPoint a t u v + EuclideanSpace.single i (1 : ℝ) := by
      refine eq_of_axis_coords (a := a) ?_ ?_ ?_ <;>
        simp only [PiLp.add_apply, e0, e1, e2, g0, g1, g2] <;> simp [@eq_comm _ i]
    rw [this, ← add_assoc, Manifold.FlatTorus.proj_add_single_one]
  refine ⟨key a _ _ _ ?_ ?_ ?_, key (a + 1) _ _ _ ?_ ?_ ?_, key (a + 2) _ _ _ ?_ ?_ ?_⟩ <;>
    fin_cases a <;> simp

/-- The integral over the box from the point `w`. -/
def boxIntegral (a : Fin 3) (f : FlatTorus 3 → ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (proj (w + boxPoint a t u v))

/-- All boxes have one integral. -/
theorem boxIntegral_eq (a : Fin 3) (f : FlatTorus 3 → ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    boxIntegral a f w = boxIntegral a f 0 := by
  have hsh : ∀ {g : ℝ → ℝ}, Function.Periodic g 1 → ∀ c : ℝ,
      ∫ t in (0 : ℝ)..1, g (c + t) = ∫ t in (0 : ℝ)..1, g t := fun {g} hg c => by
    rw [intervalIntegral.integral_comp_add_left g c, add_zero]
    simpa using hg.intervalIntegral_add_eq c 0
  have hw : w = 0 + boxPoint a (w a) (w (a + 1)) (w (a + 2)) := by
    obtain ⟨g0, g1, g2⟩ := boxPoint_apply a (w a) (w (a + 1)) (w (a + 2))
    refine eq_of_axis_coords (a := a) ?_ ?_ ?_ <;> simp only [zero_add, g0, g1, g2]
  conv_lhs => rw [hw]
  simp only [boxIntegral, add_assoc (0 : EuclideanSpace ℝ (Fin 3)), boxPoint_add]
  set p := proj_boxPoint_add_one a (0 : EuclideanSpace ℝ (Fin 3))
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans (hsh
    (g := fun t => ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (proj (0 + boxPoint a t u v)))
    (fun t => by simp only [(p t _ _).1]) (w a))
  refine (intervalIntegral.integral_congr fun u _ => ?_).trans (hsh
    (g := fun u => ∫ v in (0 : ℝ)..1, f (proj (0 + boxPoint a (w a + t) u v)))
    (fun u => by simp only [(p _ u _).2.1]) (w (a + 1)))
  exact hsh (g := fun v => f (proj (0 + boxPoint a (w a + t) (w (a + 1) + u) v)))
    (fun v => by simp only [(p _ _ v).2.2]) (w (a + 2))

/-- The box integral is the integral over the torus. -/
theorem integral_haar_eq_boxIntegral (a : Fin 3) {f : FlatTorus 3 → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂haar 3 = boxIntegral a f 0 := by
  have hconst : ∀ x : FlatTorus 3, ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      f (x + proj (boxPoint a t u v)) = boxIntegral a f 0 := fun x => by
    obtain ⟨w, rfl⟩ := Manifold.FlatTorus.proj_surjective x
    simp only [← Manifold.FlatTorus.proj_add]
    exact boxIntegral_eq a f w
  have hP : Continuous fun q : (ℝ × ℝ) × ℝ => boxPoint a q.1.1 q.1.2 q.2 := by
    unfold boxPoint; fun_prop
  have hK : Continuous fun p : ((FlatTorus 3 × ℝ) × ℝ) × ℝ =>
      f (p.1.1.1 + proj (boxPoint a p.1.1.2 p.1.2 p.2)) :=
    hf.comp ((by fun_prop : Continuous fun p : ((FlatTorus 3 × ℝ) × ℝ) × ℝ => p.1.1.1).add
      (Manifold.FlatTorus.continuous_proj.comp (hP.comp
        (f := fun p : ((FlatTorus 3 × ℝ) × ℝ) × ℝ => ((p.1.1.2, p.1.2), p.2)) (by fun_prop))))
  have hswap : ∀ {g : FlatTorus 3 → ℝ → ℝ}, Continuous (Function.uncurry g) →
      ∫ x, (∫ t in (0 : ℝ)..1, g x t) ∂haar 3 = ∫ t in (0 : ℝ)..1, ∫ x, g x t ∂haar 3 := by
    intro g hg
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap ?_
    have : IntegrableOn (Function.uncurry g) (univ ×ˢ Icc (0 : ℝ) 1) ((haar 3).prod volume) :=
      hg.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
    have h2 := this.mono_set (prod_mono_right Ioc_subset_Icc_self)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  have hc2 : Continuous fun p : (FlatTorus 3 × ℝ) × ℝ =>
      ∫ v in (0 : ℝ)..1, f (p.1.1 + proj (boxPoint a p.1.2 p.2 v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 1
  have hc1 : Continuous fun p : FlatTorus 3 × ℝ =>
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (p.1 + proj (boxPoint a p.2 u v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 1
  calc ∫ x, f x ∂haar 3 = ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        ∫ x, f (x + proj (boxPoint a t u v)) ∂haar 3 := by
        have : ∀ t u v, ∫ x, f (x + proj (boxPoint a t u v)) ∂haar 3 = ∫ x, f x ∂haar 3 :=
          fun t u v => by
          simp only [add_comm _ (proj (boxPoint a t u v))]
          exact Manifold.FlatTorus.integral_add_left_haar f _
        simp [this]
    _ = ∫ x, (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        f (x + proj (boxPoint a t u v))) ∂haar 3 := by
        rw [hswap (g := fun x t => ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          f (x + proj (boxPoint a t u v))) hc1]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hswap (g := fun x u => ∫ v in (0 : ℝ)..1, f (x + proj (boxPoint a t u v)))
          (hc2.comp (f := fun p : FlatTorus 3 × ℝ => ((p.1, t), p.2)) (by fun_prop))]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [hswap (g := fun x v => f (x + proj (boxPoint a t u v)))
          (hK.comp (f := fun p : FlatTorus 3 × ℝ => (((p.1, t), u), p.2)) (by fun_prop))]
    _ = boxIntegral a f 0 := by simp [hconst]

/-- **The average along the loops of an axis is the integral over the torus.** -/
theorem integral_axisLoopMap (a : Fin 3) {f : FlatTorus 3 → ℝ} (hf : Continuous f) :
    ∫ y, axisDensity y * ∫ τ in (0 : ℝ)..2 * Real.pi, f (axisLoopMap a (τ, y)) =
      2 * Real.pi * ∫ x, f x ∂haar 3 := by
  have hloop : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ => f (axisLoopMap a (p.2, p.1)) :=
    hf.comp ((contMDiff_axisLoopMap a).continuous.comp (by fun_prop))
  rw [integral_axisDensity_mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hloop _ _),
    integral_haar_eq_boxIntegral a hf]
  set F : ℝ → ℝ → ℝ → ℝ := fun t u v => f (proj (0 + boxPoint a t u v)) with hF
  have hin : ∀ u v, ∫ τ in (0 : ℝ)..2 * Real.pi, f (axisLoopMap a (τ, !₂[u / 2, v / 2])) =
      2 * Real.pi * ∫ t in (0 : ℝ)..1, F t u v := fun u v => by
    have h := intervalIntegral.integral_comp_div (fun t => F t u v)
      Real.two_pi_pos.ne' (a := 0) (b := 2 * Real.pi)
    rw [zero_div, div_self Real.two_pi_pos.ne', smul_eq_mul] at h
    simp only [hF, zero_add] at h ⊢
    exact h
  simp only [hin, mul_left_comm _ (2 * Real.pi), integral_const_mul]
  congr 1
  have hP : Continuous fun q : (ℝ × ℝ) × ℝ => boxPoint a q.2 q.1.1 q.1.2 := by
    unfold boxPoint; fun_prop
  have hK0 : Continuous fun q : (ℝ × ℝ) × ℝ => F q.2 q.1.1 q.1.2 :=
    hf.comp (Manifold.FlatTorus.continuous_proj.comp (continuous_const.add hP))
  have hg2 : Continuous fun q : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F t q.1 q.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK0 0 1
  have hper := proj_boxPoint_add_one a (0 : EuclideanSpace ℝ (Fin 3))
  have hv : ∀ u, ∫ v, unitBump v * ∫ t in (0 : ℝ)..1, F t u v =
      ∫ v in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F t u v := fun u =>
    integral_unitBump_mul (hg2.comp (f := fun v : ℝ => (u, v)) (by fun_prop)) fun v => by
      simp only [hF, (hper _ u v).2.2]
  simp only [hv]
  have hg1 : Continuous fun u : ℝ => ∫ v in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F t u v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg2 0 1
  rw [integral_unitBump_mul hg1 fun u => by simp only [hF, (hper _ u _).2.1]]
  have hsw : ∀ {g : ℝ → ℝ → ℝ}, Continuous (Function.uncurry g) →
      ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g u t =
        ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g u t := fun {g} hg => by
    simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    refine integral_integral_swap ?_
    have h := (hg.continuousOn.integrableOn_compact (μ := volume)
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
        ).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  refine (intervalIntegral.integral_congr fun u _ => ?_).trans
    ((hsw (g := fun u t => ∫ v in (0 : ℝ)..1, F t u v) ?_).trans rfl)
  · exact hsw (g := fun v t => F t u v)
      (hK0.comp (f := fun q : ℝ × ℝ => ((u, q.1), q.2)) (by fun_prop))
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) v => F q.2 q.1 v)
      (hK0.comp (f := fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.2), q.1.2)) (by fun_prop)) 0 1

end GaugeAnalysis.TorusTrajectory

end
