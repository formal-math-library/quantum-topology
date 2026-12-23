/-
The ball of a presented framed Heegaard diagram holds the singularity of index two.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanStart

/-!
# The ball around the singularity of index two

The first vector field of a presented framing is the left-invariant field in the ball of a chart.
The fans of the two handlebodies start in this ball, at the two points where the field is vertical,
and there it is normal to the Heegaard surface. A framed diagram has only one pair of such points
besides the base points of its circles, so there are no others.

## Main results

* `Kuperberg.isSingularBall_of_isPresentedIn`: the zeros of the combing outside the ball are base
  points.
-/

open Set FurtherProofs.KuperbergFramed
open Kuperberg.IsPresentedFraming (IsFan IsPresentedIn IsSingularBall)
open scoped Manifold ContDiff

namespace Kuperberg

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The ball of a presented framing holds the singularity of index `2`** of the framed diagram:
the combing has no zeros outside the ball but the base points of the circles. -/
theorem isSingularBall_of_isPresentedIn {X : Type*} {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}
    (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hP : IsPresentedIn o F H₁ H₂ α β χ) : IsSingularBall F H₁ H₂ α β χ := by
  obtain ⟨hF, -, h, hh, rfl, rfl, hreg, -, -, -, -, -, -, -, -, -, χ', hχ', -, hzeros⟩ := hc
  obtain ⟨hχ, -, hpres, hsgn, hoff, hmodel, ⟨Θ, hΘ⟩, Θ', hΘ'⟩ := hP
  obtain ⟨q, q', -, -, -, -, hpair⟩ := hχ'.2.2.2
  have hbij : ∀ v, Function.Bijective (mfderiv (𝓡 3) I χ v) := fun v => by
    obtain ⟨A, hA, -⟩ := hpres v
    exact funext hA ▸ A.bijective
  -- the two points of the ball where the fans start are the pair of zeros
  have key : ∀ {σ : ℝ} {H S : Set M} {γ : Fin g → Circle → M} {Θ : EuclideanSpace ℝ (Fin 3) → M},
      σ = 1 ∨ σ = -1 → (∀ p, h p = 0 → p ∈ H ∩ S) → (∀ v, ‖v‖ ≤ 1 → ∀ j, χ v ≠ γ j 1) →
      IsFan F H S γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ →
      χ !₂[0, σ / 2, 0] ∈ χ '' Metric.closedBall 0 1 ∧ χ !₂[0, σ / 2, 0] ∈ ({q 0, q' 0} : Set M) ∧
        0 < σ * frameGradient F h (χ !₂[0, σ / 2, 0]) 0 := fun {σ _ _ _ _} hσ hHS hγ hΘ => by
    have hv : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
      rcases hσ with rfl | rfl <;> norm_num [Matrix.cons_val_two]
    obtain ⟨hz, hpos⟩ := isCombingZero_of_isFan hF hσ hχ hbij hh hreg hsgn hHS hγ (hmodel _ hv) hΘ
    have h0 : h (χ !₂[0, σ / 2, 0]) = 0 :=
      le_antisymm ((hsgn _).1.2 (by simp)) ((hsgn _).2.2 (by simp))
    refine ⟨⟨_, mem_closedBall_zero_iff.2 hv, rfl⟩, ?_, hpos⟩
    rcases hzeros _ h0 hz with ⟨i, hi⟩ | ⟨j, hj⟩ | hq
    exacts [absurd hi (hoff _ hv i 1).1, absurd hj (hoff _ hv j 1).2, hpair.subset ⟨hq, hz⟩]
  obtain ⟨h1, h2, h3⟩ := key (.inl rfl) (fun p hp => ⟨hp.ge, hp.le⟩)
    (fun v hv j => (hoff v hv j 1).2) hΘ
  obtain ⟨h4, h5, h6⟩ := key (σ := -1) (.inr rfl) (fun p hp => ⟨hp.le, hp.ge⟩)
    (fun v hv i => (hoff v hv i 1).1) (by rwa [neg_div])
  refine ⟨h, hh, rfl, rfl, hreg, fun p hp hpz =>
    (hzeros p hp hpz).imp_right (Or.imp_right fun hq => ?_)⟩
  have hne : χ !₂[0, 1 / 2, 0] ≠ χ !₂[0, -1 / 2, 0] := fun e => by
    rw [e] at h3
    linarith
  rcases hpair.subset ⟨hq, hpz⟩ with rfl | rfl <;> rcases h2 with h2 | h2 <;>
    rcases h5 with h5 | h5
  all_goals first | exact h2 ▸ h1 | exact h5 ▸ h4 | exact absurd (h2.trans h5.symm) hne

end Kuperberg
