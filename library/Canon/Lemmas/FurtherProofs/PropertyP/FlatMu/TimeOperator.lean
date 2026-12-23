/-
Multiplication of paths in a Hilbert space by functions of the time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PathModel

/-!
# Multiplication by functions of the time

On the square integrable paths in a Hilbert space, bounded functions of the time and bounded
operators act by multiplication.

## Main definitions

* `FurtherProofs.PropertyP.timeSmul 𝓗 hθ`: multiplication by the function `θ` of the time.
* `FurtherProofs.PropertyP.timeOperator hθ K`: multiplication by `θ` and the operator `K`.
-/

open scoped RealInnerProductSpace ENNReal ContDiff
open Set MeasureTheory Filter
open FarTopology.InstantonClosed (symmOps)

noncomputable section

namespace FurtherProofs.PropertyP

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {K : 𝓗 →L[ℝ] 𝓗} {ρ θ : ℝ → ℝ}

/-- Multiplication of square integrable paths by a bounded function of the time. -/
def timeSmul (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] (hθ : MemLp θ ∞ volume) :
    Lp 𝓗 2 (volume : Measure ℝ) →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ) :=
  fieldMulL volume (fun t => θ t • ContinuousLinearMap.id ℝ 𝓗)
    ((ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ 𝓗)).comp_memLp' hθ)

theorem coeFn_timeSmul (hθ : MemLp θ ∞ volume) {f : Lp 𝓗 2 (volume : Measure ℝ)} {u : ℝ → 𝓗}
    (hf : f =ᵐ[volume] u) : timeSmul 𝓗 hθ f =ᵐ[volume] fun t => θ t • u t := by
  filter_upwards [coeFn_fieldMulL ((ContinuousLinearMap.toSpanSingleton ℝ
    (ContinuousLinearMap.id ℝ 𝓗)).comp_memLp' hθ) f, hf] with t h1 h2
  exact h1.trans (congrArg (θ t • ·) h2)

/-- Multiplication by a bounded function of the time and an operator. -/
def timeOperator (hθ : MemLp θ ∞ volume) (K : 𝓗 →L[ℝ] 𝓗) :
    Lp 𝓗 2 (volume : Measure ℝ) →L[ℝ] Lp 𝓗 2 (volume : Measure ℝ) :=
  K.compLpL 2 volume ∘L timeSmul 𝓗 hθ

theorem coeFn_timeOperator (hθ : MemLp θ ∞ volume) (K : 𝓗 →L[ℝ] 𝓗)
    {f : Lp 𝓗 2 (volume : Measure ℝ)} {u : ℝ → 𝓗} (hf : f =ᵐ[volume] u) :
    timeOperator hθ K f =ᵐ[volume] fun t => θ t • K (u t) := by
  filter_upwards [K.coeFn_compLpL (timeSmul 𝓗 hθ f), coeFn_timeSmul hθ hf] with t h1 h2
  exact h1.trans ((congrArg K h2).trans (map_smul K _ _))

/-- It is symmetric if the operator is. -/
theorem timeOperator_mem_symmOps (hθ : MemLp θ ∞ volume) (hK : K ∈ symmOps 𝓗) :
    timeOperator hθ K ∈ symmOps _ := fun f g => by
  rw [inner_eq_integral_of_ae_eq (coeFn_timeOperator hθ K (ae_eq_refl f)) (ae_eq_refl g),
    inner_eq_integral_of_ae_eq (ae_eq_refl f) (coeFn_timeOperator hθ K (ae_eq_refl g))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  exact (real_inner_smul_left _ _ _).trans ((congrArg (θ t * ·) (hK (f t) (g t))).trans
    (real_inner_smul_right _ _ _).symm)

namespace IsTurn

variable (hρ : IsTurn ρ)
include hρ

theorem abs_le_one (t : ℝ) : |ρ t| ≤ 1 := by
  have h1 := hρ.antitone (min_le_left t (-5))
  have h2 := hρ.antitone (le_max_left t 5)
  rw [hρ.eq_one (min_le_right t (-5))] at h1
  rw [hρ.eq_neg_one (le_max_right t 5)] at h2
  exact abs_le.2 ⟨h2, h1⟩

theorem memLp : MemLp ρ ∞ volume :=
  memLp_top_of_bound hρ.contDiff.continuous.aestronglyMeasurable 1
    (.of_forall fun t => hρ.abs_le_one t)

theorem memLp_deriv : MemLp (deriv ρ) ∞ volume := by
  have h1 : Continuous (deriv ρ) := hρ.contDiff.continuous_deriv (by simp)
  have h2 : HasCompactSupport (deriv ρ) :=
    HasCompactSupport.intro isCompact_Icc fun t ht => hρ.deriv_eq_zero ht
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous h1
  exact memLp_top_of_bound h1.aestronglyMeasurable C (.of_forall hC)

end IsTurn

theorem timeOperator_add_smul (hθ : MemLp θ ∞ volume) (r s : ℝ) (K L : 𝓗 →L[ℝ] 𝓗) :
    timeOperator hθ (r • K + s • L) = r • timeOperator hθ K + s • timeOperator hθ L := by
  simp only [timeOperator, ContinuousLinearMap.add_compLpL, ContinuousLinearMap.smul_compLpL,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]

/-- The quadratic form with the derivative of the function of the time. -/
theorem IsTurn.inner_timeOperator_nonneg (hρ : IsTurn ρ) (hK : ∀ x, ⟪K x, x⟫ ≤ 0)
    (f : Lp 𝓗 2 (volume : Measure ℝ)) : 0 ≤ ⟪timeOperator hρ.memLp_deriv K f, f⟫ := by
  rw [inner_eq_integral_of_ae_eq (coeFn_timeOperator hρ.memLp_deriv K (ae_eq_refl f))
    (ae_eq_refl f)]
  refine integral_nonneg fun t => ?_
  rw [real_inner_smul_left]
  exact mul_nonneg_of_nonpos_of_nonpos hρ.antitone.deriv_nonpos (hK (f t))

end FurtherProofs.PropertyP
