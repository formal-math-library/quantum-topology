/-
Products of orbifolds with bounded intervals.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Products with bounded intervals

The line is diffeomorphic to each bounded interval.  So the product of an orbifold with a bundle and
a bounded interval agrees with the product with the line.

## Main results

* `FurtherProofs.Orbifold.deriv_univUnitBall_pos`: a diffeomorphism onto a bounded interval.
* `FurtherProofs.Orbifold.MetricBundle.exists_agreesAlong_interval`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

/-- The diffeomorphism from the line onto the interval between `-1` and `1` increases. -/
theorem deriv_univUnitBall_pos (t : ℝ) :
    0 < deriv (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) t := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h3 := (hasDerivAt_id t).div (h2.sqrt h1.ne') (Real.sqrt_pos.2 h1).ne'
  have h4 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 h1
  have h5 : ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) : ℝ → ℝ) =
      fun t => t / √(1 + t ^ 2) := funext fun t => by
    rw [OpenPartialHomeomorph.univUnitBall_apply]
    simp [div_eq_inv_mul]
  rw [h5]
  refine lt_of_lt_of_eq (div_pos (sub_pos.2 ?_) (by positivity)) h3.deriv.symm
  rw [id_eq, one_mul, mul_div_mul_left _ _ two_ne_zero, ← mul_div_assoc, div_lt_iff₀ h4,
    Real.mul_self_sqrt h1.le]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The product with a bounded interval** agrees with the product with the line. -/
theorem MetricBundle.exists_agreesAlong_interval (F : MetricBundle T V) {c d : ℝ} (h : c < d) :
    ∃ k : OpenPartialHomeomorph (ℝ × X) (ℝ × X), k.source = univ ∧ k.target = Ioo c d ×ˢ univ ∧
      F.cylinder.AgreesAlong F.cylinder k := by
  have h0 : 0 < (d - c) / 2 := by linarith
  set τ : OpenPartialHomeomorph ℝ ℝ := .univBall ((c + d) / 2) ((d - c) / 2) with hτ
  have h1 : (τ : ℝ → ℝ) = fun t => (d - c) / 2 * (OpenPartialHomeomorph.univUnitBall t : ℝ) +
      (c + d) / 2 := by
    rw [hτ, OpenPartialHomeomorph.univBall, dif_pos h0]
    rfl
  refine ⟨τ.prod (.refl X), ?_, ?_, (AgreesAlong.refl F).prod
    OpenPartialHomeomorph.contDiff_univBall.contDiffOn ?_ fun t _ => ?_⟩
  · rw [OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.univBall_source]
    exact univ_prod_univ
  · rw [OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.univBall_target _ h0,
      Real.ball_eq_Ioo]
    ring_nf
    rfl
  · rw [OpenPartialHomeomorph.univBall_target _ h0]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm
  · rw [h1]
    have h2 : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall : ℝ → ℝ) t :=
      OpenPartialHomeomorph.contDiff_univUnitBall.differentiable one_ne_zero t
    rw [deriv_add_const, deriv_const_mul _ h2]
    exact mul_pos h0 (deriv_univUnitBall_pos t)

end FurtherProofs.Orbifold
