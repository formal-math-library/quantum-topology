/-
Links that wind about the vertical axis and their projections.
-/
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Diagram.WitnessTools
import Canon.Lemmas.Knot.Cobordism.GeneralPosition

/-!
# Winding links

A winding link is given by, for each component, a number of turns about the vertical axis, which
may be negative, and the radius and height along it.  The component runs at constant angular
speed.  Two of its points lie over each other exactly when their angles agree modulo full turns
and their radii agree; they cross transversally exactly when the radii change at different rates
in the angle.

## Main definitions

* `Lasagna.CableBraid.Winding n`: the data, with `curve`, `link` for embedded data.
* `Lasagna.CableBraid.Winding.Meets`: two points over each other.
* `Lasagna.CableBraid.Winding.IsGeneric`: transversality and no triple points.

## Main results

* `Lasagna.CableBraid.Winding.exists_isProjectionOf_link_iff`: general position is `IsGeneric`.
-/

open scoped Manifold ContDiff
open Diagram Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid

/-- The data of a link winding about the vertical axis. -/
structure Winding (n : ℕ) where
  /-- The turns of a component about the axis. -/
  turns : Fin n → ℤ
  /-- The distance from the axis. -/
  radius : Fin n → ℝ → ℝ
  /-- The height. -/
  height : Fin n → ℝ → ℝ
  /-- Every component turns. -/
  turns_ne : ∀ i, turns i ≠ 0
  /-- The axis is avoided. -/
  radius_pos : ∀ i t, 0 < radius i t
  /-- The radii are smooth. -/
  contDiff_radius : ∀ i, ContDiff ℝ ∞ (radius i)
  /-- The heights are smooth. -/
  contDiff_height : ∀ i, ContDiff ℝ ∞ (height i)
  /-- The radii are periodic. -/
  periodic_radius : ∀ i, Function.Periodic (radius i) (2 * Real.pi)
  /-- The heights are periodic. -/
  periodic_height : ∀ i, Function.Periodic (height i) (2 * Real.pi)

namespace Winding

variable {n : ℕ} (W : Winding n)

/-- The curve of a component. -/
def curve (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (W.radius i t, W.height i t) (W.turns i * t)

/-- Two parameters are at one angle. -/
def SameFibre (i j : Fin n) (s t : ℝ) : Prop :=
  ∃ k : ℤ, (W.turns i : ℝ) * s - W.turns j * t = k * (2 * Real.pi)

/-- Two different points of the components lie over each other. -/
def Meets (i j : Fin n) (s t : ℝ) : Prop :=
  W.SameFibre i j s t ∧ W.radius i s = W.radius j t ∧ ¬ SameParam i j s t

/-- The points over each other are at different heights. -/
def IsEmbedded : Prop :=
  ∀ i j s t, W.Meets i j s t → W.height i s ≠ W.height j t

/-- The difference of the rates of change of the radii in the angle, times the turns. -/
def slope (i j : Fin n) (s t : ℝ) : ℝ :=
  deriv (W.radius i) s * W.turns j - deriv (W.radius j) t * W.turns i

/-- The points over each other cross transversally and no three lie over each other. -/
def IsGeneric : Prop :=
  (∀ i j s t, W.Meets i j s t → W.slope i j s t ≠ 0) ∧
    ∀ i j k s t u, W.Meets i j s t → W.Meets j k t u → SameParam i k s u

variable {W}

theorem periodic_curve (i : Fin n) : Function.Periodic (W.curve i) (2 * Real.pi) := fun t => by
  simp only [curve, W.periodic_radius i t, W.periodic_height i t]
  rw [show (W.turns i : ℝ) * (t + 2 * Real.pi) =
    W.turns i * t + W.turns i * (2 * Real.pi) by ring, cyl_add_int_mul_two_pi]

theorem contDiff_curve (i : Fin n) : ContDiff ℝ ∞ (W.curve i) := by
  have ha : ContDiff ℝ ∞ fun t : ℝ => (W.turns i : ℝ) * t := contDiff_const.mul contDiff_id
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [curve, cyl] using (W.contDiff_radius i).mul (Real.contDiff_cos.comp ha)
  · simpa [curve, cyl] using (W.contDiff_radius i).mul (Real.contDiff_sin.comp ha)
  · simpa [curve, cyl] using W.contDiff_height i

theorem vertProj_curve_eq_iff {i j : Fin n} {s t : ℝ} :
    vertProj (W.curve i s) = vertProj (W.curve j t) ↔
      W.radius i s = W.radius j t ∧ W.SameFibre i j s t :=
  vertProj_cyl_eq_iff (W.radius_pos i s) (W.radius_pos j t)

/-- The velocity of a projected component, seen along the radius and across it. -/
theorem deriv_vertProj_curve (i : Fin n) (t : ℝ) :
    deriv (fun t => vertProj (W.curve i t)) t =
      !₂[deriv (W.radius i) t * Real.cos (W.turns i * t) -
          W.radius i t * W.turns i * Real.sin (W.turns i * t),
        deriv (W.radius i) t * Real.sin (W.turns i * t) +
          W.radius i t * W.turns i * Real.cos (W.turns i * t)] := by
  have hr := ((W.contDiff_radius i).differentiable (by simp) t).hasDerivAt
  have ha := (hasDerivAt_id t).const_mul (W.turns i : ℝ)
  have h0 := hr.mul ha.cos
  have h1 := hr.mul ha.sin
  rw [show (fun t => vertProj (W.curve i t)) = Diagram.Witness.planeCurve
      (fun t => W.radius i t * Real.cos (W.turns i * t))
      (fun t => W.radius i t * Real.sin (W.turns i * t)) from funext fun t => by
    ext k; fin_cases k <;> simp [vertProj, curve, cyl, Diagram.Witness.planeCurve]]
  refine (Diagram.Witness.deriv_planeCurve h0 h1).trans ?_
  ext k
  fin_cases k <;> simp <;> ring

theorem deriv_vertProj_curve_ne_zero (i : Fin n) (t : ℝ) :
    deriv (fun t => vertProj (W.curve i t)) t ≠ 0 := by
  intro h
  rw [deriv_vertProj_curve] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp at h0 h1
  have : W.radius i t * W.turns i = 0 := by
    linear_combination Real.cos (W.turns i * t) * h1 - Real.sin (W.turns i * t) * h0 -
      W.radius i t * W.turns i * Real.sin_sq_add_cos_sq (W.turns i * t)
  exact mul_ne_zero (W.radius_pos i t).ne' (Int.cast_ne_zero.2 (W.turns_ne i)) this

/-- At points over each other the determinant of the velocities is the slope times the radius. -/
theorem planeDet_deriv {i j : Fin n} {s t : ℝ} (hf : W.SameFibre i j s t)
    (hr : W.radius i s = W.radius j t) :
    planeDet (deriv (fun t => vertProj (W.curve i t)) s)
        (deriv (fun t => vertProj (W.curve j t)) t) = W.radius i s * W.slope i j s t := by
  obtain ⟨k, hk⟩ := hf
  have e : (W.turns i : ℝ) * s = W.turns j * t + k * (2 * Real.pi) := by linarith
  simp only [planeDet, deriv_vertProj_curve, slope, e, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, hr]
  simp
  linear_combination W.radius j t * (deriv (W.radius i) s * W.turns j -
    deriv (W.radius j) t * W.turns i) * Real.sin_sq_add_cos_sq (W.turns j * t)

variable (W)

/-- The link of embedded data. -/
def link (h : W.IsEmbedded) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n where
  toFun := W.curve
  contMDiff' i := (contDiff_curve i).contMDiff
  periodic' := periodic_curve
  mfderiv_ne_zero' i t he := by
    refine deriv_vertProj_curve_ne_zero (W := W) i t ?_
    have hd : deriv (W.curve i) t = 0 := by
      rw [mfderiv_eq_fderiv] at he
      exact congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => f 1) he
    rw [deriv_vertProj_comp ((contDiff_curve i).differentiable (by simp) t), hd]
    simp [← vertProjL_apply]
  injective' i j s t e := by
    by_contra hne
    obtain ⟨hr, hf⟩ := (W.vertProj_curve_eq_iff).1 (congrArg vertProj e)
    exact h i j s t ⟨hf, hr, hne⟩ (by simpa [curve, cyl] using congrArg (fun p => p 2) e)

theorem link_apply (h : W.IsEmbedded) (i : Fin n) (t : ℝ) : W.link h i t = W.curve i t := rfl

/-- **General position of a winding link.** -/
theorem exists_isProjectionOf_link_iff (h : W.IsEmbedded) :
    (∃ D : PlaneDiagram n, D.IsProjectionOf (W.link h)) ↔ W.IsGeneric := by
  rw [Diagram.exists_isProjectionOf_iff (W.link h) (fun i t => vertProj (W.curve i t))
    fun _ _ => rfl]
  constructor
  · rintro ⟨-, ht, h3⟩
    refine ⟨fun i j s t hm e => ht i j s t ((W.vertProj_curve_eq_iff).2 ⟨hm.2.1, hm.1⟩) hm.2.2
      (by rw [planeDet_deriv hm.1 hm.2.1, e, mul_zero]), fun i j k s t u hm hm' => ?_⟩
    rcases h3 i j k s t u ((W.vertProj_curve_eq_iff).2 ⟨hm.2.1, hm.1⟩)
      ((W.vertProj_curve_eq_iff).2 ⟨hm'.2.1, hm'.1⟩) with h | h | h
    · exact absurd h hm.2.2
    · exact absurd h hm'.2.2
    · exact h
  · rintro ⟨ht, h3⟩
    refine ⟨deriv_vertProj_curve_ne_zero, fun i j s t e hne => ?_, fun i j k s t u e e' => ?_⟩
    · obtain ⟨hr, hf⟩ := (W.vertProj_curve_eq_iff).1 e
      rw [planeDet_deriv hf hr]
      exact mul_ne_zero (W.radius_pos i s).ne' (ht i j s t ⟨hf, hr, hne⟩)
    · obtain ⟨hr, hf⟩ := (W.vertProj_curve_eq_iff).1 e
      obtain ⟨hr', hf'⟩ := (W.vertProj_curve_eq_iff).1 e'
      by_cases h1 : SameParam i j s t
      · exact Or.inl h1
      by_cases h2 : SameParam j k t u
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (h3 i j k s t u ⟨hf, hr, h1⟩ ⟨hf', hr', h2⟩))

end Winding

end Lasagna.CableBraid

end
