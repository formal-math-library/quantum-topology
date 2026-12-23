/-
Circles in a level surface that are the middle of a smooth annulus.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Two-sided circles in a level surface

A circle in the zero surface of a function on a three-manifold is two-sided if it is the middle of a
smooth annulus in the surface.  This depends on the surface near the circle alone.

## Main definitions

* `FurtherProofs.ContactClass.IsTwoSidedCircle h γ`: `γ` is such a circle in `h = 0`.

## Main results

* `FurtherProofs.ContactClass.IsTwoSidedCircle.congr`: change of the surface off the circle.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The curve `γ` is the middle of a smooth annulus in the surface `h = 0`. -/
def IsTwoSidedCircle (h : M → ℝ) (γ : Circle → M) : Prop :=
  ∃ (r R : ℝ) (A : ℂ → M), 0 < r ∧ r < 1 ∧ 1 < R ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ A {z | ‖z‖ ∈ Ioo r R} ∧ InjOn A {z | ‖z‖ ∈ Ioo r R} ∧
    (∀ z : ℂ, ‖z‖ ∈ Ioo r R → h (A z) = 0 ∧ ∃ P : M → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (A z) ∧ ∀ᶠ v in 𝓝 z, P (A v) = v) ∧
    ∀ u : Circle, A u = γ u

/-- A two-sided circle stays so if the surface is changed within a closed set off the circle. -/
theorem IsTwoSidedCircle.congr {h h₁ : M → ℝ} {γ : Circle → M} (hγ : IsTwoSidedCircle h γ)
    {C : Set M} (hC : IsClosed C) (hγC : ∀ u, γ u ∉ C) (hh : ∀ x ∉ C, h x = 0 → h₁ x = 0) :
    IsTwoSidedCircle h₁ γ := by
  obtain ⟨r, R, A, hr, hr1, hR, hA, hinj, hA0, hAγ⟩ := hγ
  have ho : IsOpen ({z : ℂ | ‖z‖ ∈ Ioo r R} ∩ A ⁻¹' Cᶜ) :=
    hA.continuousOn.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_norm) hC.isOpen_compl
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open ho
    fun z hz => by
      obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
      exact ⟨mem_ofPred.2 (Circle.norm_coe u ▸ ⟨hr1, hR⟩), by simpa [hAγ] using hγC u⟩
  have key : ∀ z : ℂ, ‖z‖ ∈ Ioo (max r (1 - δ)) (min R (1 + δ)) → ‖z‖ ∈ Ioo r R ∧ A z ∉ C :=
    fun z hz => hsub <| mem_thickening_iff.2 <| by
      have hz0 : 0 < ‖z‖ := hr.trans ((le_max_left _ _).trans_lt hz.1)
      refine ⟨‖z‖⁻¹ • z, by simp [hz0.ne'], ?_⟩
      rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, ← abs_of_pos hz0, ← abs_mul, abs_of_pos hz0, sub_mul, one_mul,
        inv_mul_cancel₀ hz0.ne', abs_lt]
      exact ⟨by linarith [(le_max_right r (1 - δ)).trans_lt hz.1],
        by linarith [hz.2.trans_le (min_le_right R (1 + δ))]⟩
  have hsub' : {z : ℂ | ‖z‖ ∈ Ioo (max r (1 - δ)) (min R (1 + δ))} ⊆ {z | ‖z‖ ∈ Ioo r R} :=
    fun z hz => (key z hz).1
  exact ⟨_, _, A, lt_max_of_lt_left hr, max_lt hr1 (by linarith), lt_min hR (by linarith),
    hA.mono hsub', hinj.mono hsub', fun z hz => ⟨hh _ (key z hz).2 (hA0 z (key z hz).1).1,
      (hA0 z (key z hz).1).2⟩, hAγ⟩

end FurtherProofs.ContactClass

end
