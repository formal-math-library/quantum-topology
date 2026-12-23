/-
The side from which a path reaches a point of a circle.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# The side of an arrival

A path reaches a point of a closed curve from the left, or from the right, when in some orientation
preserving drawing about the point in which the curve runs along the real axis in the positive
direction the path is above, or below, the axis shortly before its end.

## Main definitions

* `FloerTheory.AbsoluteGrading.ArrivesSide`: the path arrives from the side of the sign `σ`.

## Main results

* `FloerTheory.AbsoluteGrading.ArrivesSide.reverse`: the reversed curve sees the other side.
-/

noncomputable section

open Set Filter FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- In a drawing about `c (exp b)` that takes the curve to the real axis, increasing, the
imaginary part of the path is of the sign `σ` shortly before the time one. -/
def ArrivesSide (σ : ℝ) (γ : ℝ → S) (c : Circle → S) (b : ℝ) : Prop :=
  ∃ (O : Set S) (ψ : S → ℂ), IsOpen O ∧ c (Circle.exp b) ∈ O ∧ InjOn ψ O ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ O ∧ IsOrientationPreservingOn ψ O ∧
    (∀ᶠ θ in 𝓝 b, (ψ (c (Circle.exp θ))).im = 0) ∧
    0 < deriv (fun θ => (ψ (c (Circle.exp θ))).re) b ∧
    ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < σ * (ψ (γ t)).im

/-- **Reversing the curve** exchanges the sides. -/
theorem ArrivesSide.reverse {σ : ℝ} {γ : ℝ → S} {c : Circle → S} {b : ℝ}
    (h : ArrivesSide σ γ c b) : ArrivesSide (-σ) γ (fun t => c t⁻¹) (-b) := by
  obtain ⟨O, ψ, hO, hb, hinj, hψ, hop, haxis, hpos, hside⟩ := h
  refine ⟨O, fun p => -ψ p, hO, ?_, fun p hp q hq e => hinj hp hq (neg_injective e), hψ.neg,
    fun p hp => ?_, ?_, ?_, hside.mono fun t ht => ?_⟩
  · simpa [← Circle.exp_neg] using hb
  · have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p => -ψ p) p =
        -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p) := mfderiv_neg
    refine lt_of_lt_of_eq (hop p hp) ?_
    rw [e]
    have d : ∀ L : ℂ →L[ℝ] ℂ, (-L).det = L.det := fun L => by
      show LinearMap.det (-(L : ℂ →ₗ[ℝ] ℂ)) = _
      rw [← neg_one_smul ℝ (L : ℂ →ₗ[ℝ] ℂ), LinearMap.det_smul, Complex.finrank_real_complex]
      norm_num
    exact (d _).symm
  · have ht : Tendsto (fun θ : ℝ => -θ) (𝓝 (-b)) (𝓝 b) := by
      simpa using (continuous_neg.tendsto (-b) : Tendsto (fun θ : ℝ => -θ) _ _)
    filter_upwards [ht.eventually haxis] with θ hθ
    simpa [← Circle.exp_neg] using hθ
  · have e : (fun θ : ℝ => (-ψ (c (Circle.exp θ)⁻¹)).re) =
        fun θ => -(fun θ' : ℝ => (ψ (c (Circle.exp θ'))).re) (-θ) :=
      funext fun θ => by simp [← Circle.exp_neg]
    rw [e, deriv.fun_neg, deriv_comp_neg (fun θ' : ℝ => (ψ (c (Circle.exp θ'))).re), neg_neg,
      neg_neg]
    exact hpos
  · simpa using ht

end FloerTheory.AbsoluteGrading
