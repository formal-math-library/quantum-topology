/-
The derivatives of the smooth cuts of the line to one period.
-/
import Canon.Lemmas.GaugeAnalysis.WebTimeCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Derivs

/-!
# Bounds of the cuts of the line

The derivatives of the smooth cuts of the line to one period are bounded by powers of the inverses
of their widths.

## Main results

* `FurtherProofs.InstantonKnot.hasBoundedDerivs_smoothTransition`.
* `FurtherProofs.InstantonKnot.hasUniformDerivs_timeCut`.
-/

open scoped ContDiff NNReal
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivatives of the smooth transition are bounded. -/
theorem hasBoundedDerivs_smoothTransition (n : ℕ) : HasBoundedDerivs n Real.smoothTransition := by
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine (HasBoundedDerivs.succ (f' := fderiv ℝ Real.smoothTransition) (fun x =>
    (h1.differentiable (by simp) x).hasFDerivAt) (C := 1) (fun x => ?_)
      (.of_hasCompactSupport (h1.fderiv_right le_rfl)
        (.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_))).mono n.le_succ
  · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    obtain hx | hx := hx
    · have h2 : Real.smoothTransition =ᶠ[nhds x] fun _ => 0 :=
        (eventually_lt_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
      simpa using h2.fderiv_eq (𝕜 := ℝ)
    · have h2 : Real.smoothTransition =ᶠ[nhds x] fun _ => 1 :=
        (eventually_gt_nhds hx).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
      simpa using h2.fderiv_eq (𝕜 := ℝ)

variable {Λ : Type*} {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {n : ℕ}

/-- Translates of one function. -/
theorem HasBoundedDerivs.uniform_add {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : HasBoundedDerivs n f) (c : Λ → X) :
    HasUniformDerivs D n fun α x => f (x + c α) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨_, const_mem_growth C, fun α => ⟨hC.contDiff.comp (contDiff_id.add contDiff_const),
    fun {m} hm x => ?_⟩⟩
  rw [iteratedFDeriv_comp_add_right]
  exact hC.nnnorm_le hm _

/-- The cuts of the line to one period. -/
theorem hasUniformDerivs_timeCut {w : Λ → ℝ} (hw : ∃ C ∈ D, ∀ α, ‖(w α)⁻¹‖₊ ≤ C α) (a : ℝ) :
    HasUniformDerivs D n fun α t => GaugeAnalysis.timeCut (w α) (t + a) := by
  have h1 (b : ℝ) : HasUniformDerivs D n fun α t =>
      Real.smoothTransition ((2 * w α)⁻¹ * t + (b + w α) / (2 * w α)) := by
    refine .comp_clm (L := fun α => (2 * w α)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ((hasBoundedDerivs_smoothTransition n).uniform_add fun α => (b + w α) / (2 * w α)) ?_
    obtain ⟨C, hC, h⟩ := hw
    refine ⟨C, hC, fun α => le_trans ?_ (h α)⟩
    rw [nnnorm_smul, mul_inv, nnnorm_mul]
    have h2 : ‖(2 : ℝ)⁻¹‖₊ ≤ 1 := by
      rw [nnnorm_inv, Real.nnnorm_ofNat]
      exact inv_le_one_of_one_le₀ one_le_two
    have h3 : ‖ContinuousLinearMap.id ℝ ℝ‖₊ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (mul_le_of_le_one_right' h3).trans (mul_le_of_le_one_left' h2)
  convert (h1 a).add (h1 (a - 2 * Real.pi)).neg using 3 with α t
  simp only [GaugeAnalysis.timeCut, sub_eq_add_neg]
  congr 3 <;> ring

end FurtherProofs.InstantonKnot
