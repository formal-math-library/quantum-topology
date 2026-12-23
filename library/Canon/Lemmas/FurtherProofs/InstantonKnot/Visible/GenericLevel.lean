/-
The fibres of a map to the circle near a given one are transverse to a closed curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transverse fibres

A closed curve is transverse to almost all fibres of a map to the circle, by Sard's lemma for the
angle of the map along its circles.

## Main results

* `FurtherProofs.InstantonKnot.IsCircles.exists_isTransverseCurve`
-/

noncomputable section

open Set Topology Complex MeasureTheory
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {w : Set N}
  {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {E : N → ℂ}

/-- **Transverse fibres.**  A small turn of a map to the circle makes a closed curve transverse to
its fibre over `1`. -/
theorem IsCircles.exists_isTransverseCurve (hc : IsCircles w c) (hE : IsCircleMap E) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ α ∈ Ioo 0 ε, IsTransverseCurve (𝓡 3) (fun y => exp (-α * I) * E y) w := by
  choose m hm using fun k => exists_hasDegree_circle hE (c k)
  choose θ hθ _ hθE hd using fun k => exists_contDiff_angle hE (hm k)
  have h1 : ∀ k, volume (θ k '' {t | deriv (θ k) t = 0}) = 0 := fun k =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := 0)
      (fun t (ht : deriv (θ k) t = 0) => by
        have := ((hθ k).differentiable (by simp) t).hasDerivAt.hasFDerivAt
        rw [ht] at this
        simpa using this.hasFDerivWithinAt) fun t _ => by simp [ContinuousLinearMap.det]
  have h2 : ∀ᵐ x : ℝ, ∀ k, ∀ j : ℤ, x + j ∉ θ k '' {t | deriv (θ k) t = 0} :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1
      ((measure_preimage_add_right volume (j : ℝ) _).trans (h1 k))
  obtain ⟨β, hβ, hβε⟩ := (Measure.dense_of_ae h2).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (by positivity : 0 < ε / (2 * Real.pi)))
  refine ⟨2 * Real.pi * β, ⟨mul_pos Real.two_pi_pos hβε.1, (lt_div_iff₀' Real.two_pi_pos).1 hβε.2⟩,
    n, c, hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion,
    fun k t => ⟨hc.mfderiv_ne_zero k t, fun ht => ?_⟩⟩
  have h3 : Manifold.angularForm (𝓡 3) (fun y => exp (-((2 * Real.pi * β : ℝ) : ℂ) * I) * E y)
      (c k (Circle.exp t)) = Manifold.angularForm (𝓡 3) E (c k (Circle.exp t)) := by
    refine (Manifold.angularForm_mul (𝓡 3) (F₁ := fun _ => exp (-((2 * Real.pi * β : ℝ) : ℂ) * I))
      mdifferentiableAt_const (hE.contMDiff.mdifferentiable (by simp) _) ?_
      (hE.norm_eq_one _)).trans ?_
    · rw [← ofReal_neg, norm_exp_ofReal_mul_I]
    · rw [CircleLattice.angularForm_const, Pi.zero_apply, zero_add]
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * Real.pi * s :=
    ⟨(2 * Real.pi)⁻¹ * t, (mul_inv_cancel_left₀ Real.two_pi_pos.ne' t).symm⟩
  rw [h3, hd]
  refine mul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') fun h4 => ?_
  obtain ⟨j, hj⟩ := CircleLattice.turn_eq_turn_iff.1 (show CircleLattice.turn (θ k s) =
    CircleLattice.turn β by
      simp only [hθE, neg_mul, exp_neg] at ht
      rw [inv_mul_eq_one₀ (exp_ne_zero _)] at ht
      rw [CircleLattice.turn, CircleLattice.turn, ← ht]
      push_cast
      rfl)
  exact hβ k j ⟨s, h4, by linarith⟩

end FurtherProofs.InstantonKnot
