/-
The bounds of the adjoint system by duality.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Duality.Cutoff
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Duality.Density
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Duality.Orthogonal
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Gain

/-!
# The bounds by duality

A field orthogonal to the weighted images of the test fields is a solution of the adjoint system;
by the gain it is finite at the weight `1` in the normal coordinate, and the bound there makes it
zero.  So the images are dense, and the bound of the system gives that of its adjoint.

## Main results

* `KapustinWitten.KnotEstimate.System.HasBound.adjoint`: the bound.
-/

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The bound by duality.** -/
theorem HasBound.adjoint [FiniteDimensional ℝ F] {S : System F} {μ ν : ℝ} (hν : 1 ≤ ν)
    (hν' : ν < 3 / 2) (h : S.HasBound μ ν) (h' : S.adjointSystem.HasBound (1 - μ) 1) :
    S.adjointSystem.HasBound (1 - μ) (1 - ν) := by
  refine h.adjoint_of_dense fun k hk => ?_
  obtain ⟨v, hv, heq, hvk⟩ := S.exists_solution_of_orthogonal k hk
  have h2 : ContDiffOn ℝ 2 v {z | 0 < z 3} := hv.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have h0 : ∀ a b : ℝ, weightMass a b (S.adjointSystem.op v) = 0 := fun a b => by
    rw [weightMass, setLIntegral_congr_fun (g := fun _ => 0) isOpen_upperFour.measurableSet
      fun z hz => by simp [heq z hz], lintegral_zero]
  have step : ∀ {ν₀ ν₁ : ℝ}, -(1 / 2) < ν₀ → ν₀ ≤ ν₁ → ν₁ - 1 ≤ ν₀ → ν₁ < 3 / 2 →
      weightMass (1 - μ) ν₀ v ≠ ⊤ → weightMass (1 - μ) ν₁ v ≠ ⊤ := fun h₀ h₁ h₂ h₃ hfin => by
    obtain ⟨C, hC⟩ := S.adjointSystem.exists_gain (1 - μ) h₀ h₁ h₃
    refine ne_top_of_le_ne_top ?_ (hC v h2 hfin)
    rw [h0, zero_add]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top hfin (weightMass_mono _ h₂ _))
  have h1 : weightMass (1 - μ) (1 - ν) v ≠ ⊤ := by
    have hk2 := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable k)).1
      (Lp.memLp k)).lintegral_lt_top.ne
    refine ne_of_eq_of_ne (lintegral_congr_ae ?_) hk2
    refine ((ae_restrict_mem isOpen_upperFour.measurableSet).and hvk).mono fun z ⟨hz, hzk⟩ => ?_
    beta_reduce
    rw [hzk, norm_smul, Real.norm_of_nonneg (axisWeight_pos _ _ hz).le, ← mul_assoc,
      axisWeight_mul_axisWeight (by ring) (by ring) hz, one_mul]
  have h3 : weightMass (1 - μ) 1 v ≠ ⊤ :=
    step (ν₀ := 2 - ν) (by linarith) (by linarith) (by linarith) (by norm_num)
      (step (ν₀ := 1 - ν) (by linarith) (by linarith) (by linarith) (by linarith) h1)
  refine Lp.ext (Filter.EventuallyEq.trans (g := fun _ => (0 : F))
    (((ae_restrict_mem isOpen_upperFour.measurableSet).and hvk).mono fun z ⟨hz, hzk⟩ => ?_)
    (Lp.coeFn_zero F 2 _).symm)
  rw [h'.eq_zero hv heq h3 hz, eq_comm, smul_eq_zero] at hzk
  exact hzk.resolve_left (axisWeight_pos _ _ hz).ne'

end KapustinWitten.KnotEstimate.System

end
