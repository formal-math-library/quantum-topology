/-
Lemmas only: the opposite waves of a band family and their witnesses.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerApplications.Signs.Finger.Arc
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# Opposite waves

The circle of a wave in the parameter of its band, the two waves of a finger as graphs of the
tangency, and small opposite waves: they stay in the strip, differ, and keep a witness.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.eventually_waves`: small opposite waves.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve wave waveGraph periodic_wave)
open FarFloer.Based (BasedDiagram)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- The circle of a wave in the parameter of its band. -/
theorem bandCurve_exp {K : Set D.Surface} (hG : IsBandFamily K G) (v : ℝ × ℝ) (i : Fin D.d)
    (t : ℝ) : bandCurve G v i (Circle.exp t) = G i (t, wave v t) :=
  Manifold.circleDescent_exp (γ := waveGraph G v i)
    (fun s => by simp only [waveGraph, periodic_wave _ s, (hG.isBand i).periodic]) t

/-- The waves of a finger are the graphs of its tangency. -/
theorem range_bandCurve_sine {K : Set D.Surface} (hG : IsBandFamily K G) (a k : ℝ) (i : Fin D.d) :
    range (bandCurve G (k * a, 0) i) =
      range (FarFloer.Signs.bandGraph G (fun _ u => a * Real.sin u) k i) :=
  (hG.range_bandCurve _ i).trans (congrArg range (funext fun u => by
    simp [FarFloer.Signs.bandGraph, wave, mul_assoc]))

/-- **Small opposite waves** stay well inside the strip, differ, and keep a witness of the
cores. -/
theorem eventually_waves (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G) {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ |c * a| + |(0 : ℝ)| < 1 ∧ |-(c * a)| + |(0 : ℝ)| < 1 ∧
      |c * a - -(c * a)| + |(0 : ℝ) - 0| < 1 - (|-(c * a)| + |(0 : ℝ)|) ∧
      |-(c * a) - c * a| + |(0 : ℝ) - 0| < 1 - (|c * a| + |(0 : ℝ)|) ∧
      ((-(c * a), 0) : ℝ × ℝ) ≠ (c * a, 0) ∧
      IsCircleWitness (range D.w) Q D.lower (bandCurve G (-(c * a), 0)) ∧
      IsCircleWitness (range D.w) Q D.lower (bandCurve G (c * a, 0)) := by
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| * 3 < 1 :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun c : ℝ => |c * a| * 3) (by fun_prop) 0 0
      (by simp)).eventually_lt_const one_pos)
  filter_upwards [hsmall, self_mem_nhdsWithin] with c hca (hc0 : 0 < c)
  have habs := abs_nonneg (c * a)
  have htwo : |c * a - -(c * a)| = 2 * |c * a| := by
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
  have h₁ : |c * a| + |(0 : ℝ)| < 1 := by rw [abs_zero]; linarith
  have h₂ : |-(c * a)| + |(0 : ℝ)| < 1 := by rwa [abs_neg]
  refine ⟨hc0, h₁, h₂, ?_, ?_, fun e => mul_ne_zero hc0.ne' ha (by linarith [congrArg Prod.fst e]),
    ?_, ?_⟩
  · simp only [htwo, abs_neg, sub_zero, abs_zero, add_zero]
    linarith
  · simp only [abs_sub_comm (-(c * a)), htwo, sub_zero, abs_zero, add_zero]
    linarith
  · exact hwit.move ((finite_range D.w).union hQ).isClosed subset_rfl
      (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) h₂)
  · exact hwit.move ((finite_range D.w).union hQ).isClosed subset_rfl
      (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) h₁)

end FloerTheory.BorderedUniqueness.Finger

end
