/-
Properties of holomorphic families of lines.
-/
import Canon.Lemmas.Links3.Complex.FubiniStudyForm
import Canon.Lemmas.Links3.Complex.SmoothDdc
import Canon.Published3.Complex.HolomorphicLine

/-!
# Holomorphic families of lines

## Main results

* `Published3.HolomorphicLine.curvatureForm_eq`: the curvature form is given by every holomorphic
  function whose values span the lines.
* `Published3.HolomorphicLine.isSmoothForm_curvatureForm`,
  `Published3.HolomorphicLine.extDeriv_curvatureForm`: the curvature form is smooth and closed.
* `Published3.HolomorphicLine.isHolomorphicLine_iff_coordinates`: the family is holomorphic when the
  quotients of the homogeneous coordinates are holomorphic.
-/

open Manifold Filter
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

noncomputable section

namespace Published3.HolomorphicLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

theorem eq_mk_of_submodule_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℙ ℂ V} {v : V}
    (h : L.submodule = Submodule.span ℂ {v}) :
    L = Projectivization.mk ℂ v (ComplexForm.ne_zero_of_submodule_eq h) :=
  Projectivization.submodule_injective (h.trans (Projectivization.submodule_mk _ _).symm)

section Curvature

variable [IsManifold 𝓘(ℂ, E) ω X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {L : X → ℙ ℂ V} (hL : IsHolomorphicLine E L)

/-- **The curvature form is the Fubini–Study form of every holomorphic function whose values span
the lines.** -/
theorem curvatureForm_eq {v : X → V} {x : X} (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x)
    (h : ∀ᶠ y in 𝓝 x, (L y).submodule = Submodule.span ℂ {v y}) :
    hL.curvatureForm x = fubiniStudyForm E v x := by
  obtain ⟨hw, hw'⟩ := (hL x).choose_spec
  refine ComplexForm.fubiniStudyForm_eq hv hw (ComplexForm.ne_zero_of_submodule_eq h.self_of_nhds)
    (ComplexForm.ne_zero_of_submodule_eq hw'.self_of_nhds) ?_
  filter_upwards [h, hw'] with y hy hy'
  rw [← hy, hy']
  exact Submodule.mem_span_singleton_self _

/-- Near every point the curvature form is the Fubini–Study form of one holomorphic function. -/
theorem exists_curvatureForm_eq (x : X) : ∃ v : X → V, v x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v y) ∧
      ∀ᶠ y in 𝓝 x, hL.curvatureForm y = fubiniStudyForm E v y := by
  obtain ⟨v, hv, h⟩ := hL x
  have hv' := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hv
  refine ⟨v, ComplexForm.ne_zero_of_submodule_eq h.self_of_nhds, hv', ?_⟩
  filter_upwards [hv', eventually_eventually_nhds.2 h] with y hy hy'
  exact curvatureForm_eq hL hy hy'

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem eventually_contMDiffAt_log {v : X → V} {x : X} (h0 : v x ≠ 0)
    (hv : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (‖v y‖ ^ 2)) y := by
  filter_upwards [hv, hv.self_of_nhds.continuousAt.eventually_ne h0] with y hy hy'
  exact ComplexForm.contMDiffAt_log_norm_sq (ComplexForm.contMDiffAt_real hy) hy'

/-- **The curvature form is smooth.** -/
theorem isSmoothForm_curvatureForm : IsSmoothForm 𝓘(ℝ, E) hL.curvatureForm := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨v, h0, hv, h⟩ := exists_curvatureForm_eq hL x
  have h₁ := formInChart_eventuallyEq_of_eventuallyEq (I := 𝓘(ℝ, E)) x (mem_extChartAt_target x)
    ((extChartAt_to_inv (I := 𝓘(ℝ, E)) x).symm ▸ h)
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ h₁ (h₁.self_of_nhdsWithin (Set.mem_range_self _))
  change ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, E) x
    ((4 * Real.pi)⁻¹ • ddc E fun y => Real.log (‖v y‖ ^ 2))) _ _
  rw [formInChart_smul]
  exact (ComplexForm.contDiffWithinAt_ddc (eventually_contMDiffAt_log h0 hv)).const_smul
    (4 * Real.pi)⁻¹

/-- **The curvature form is closed.** -/
theorem extDeriv_curvatureForm : extDeriv 𝓘(ℝ, E) hL.curvatureForm = 0 := by
  funext x
  obtain ⟨v, h0, hv, h⟩ := exists_curvatureForm_eq hL x
  refine (extDeriv_congr_of_eventuallyEq h).trans ?_
  change extDeriv 𝓘(ℝ, E) ((4 * Real.pi)⁻¹ • ddc E fun y => Real.log (‖v y‖ ^ 2)) x = 0
  rw [Manifold.extDeriv_smul, Pi.smul_apply,
    ComplexForm.extDeriv_ddc (eventually_contMDiffAt_log h0 hv), smul_zero]

end Curvature

section Coordinates

/-- **In homogeneous coordinates** a family of lines is holomorphic when the quotients of the
coordinates are holomorphic functions. -/
theorem isHolomorphicLine_iff_coordinates {n : ℕ} (L : X → ℙ ℂ (Fin n → ℂ)) :
    IsHolomorphicLine E L ↔ ∀ x i j, (L x).rep i ≠ 0 →
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => (L y).rep j / (L y).rep i) x := by
  refine ⟨fun h x i j hi => ?_, fun h x => ?_⟩
  · obtain ⟨v, hv, h⟩ := h x
    have h₁ : ∀ᶠ y in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧ c • v y = (L y).rep := by
      filter_upwards [h] with y hy
      have h₂ : (L y).rep ∈ Submodule.span ℂ {v y} := by
        rw [← hy, Projectivization.submodule_eq]
        exact Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h₂
      exact ⟨c, fun h0 => (L y).rep_nonzero (by rw [← hc, h0, zero_smul]), hc⟩
    have h₃ : v x i ≠ 0 := by
      obtain ⟨c, -, hc⟩ := h₁.self_of_nhds
      rw [← hc] at hi
      exact right_ne_zero_of_mul hi
    have h₄ : ∀ j, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => v y j) x := fun j =>
      (contDiff_apply ℂ ℂ j).contMDiff.contMDiffAt.comp x hv
    refine ((contDiffAt_fst.div contDiffAt_snd h₃ : ContDiffAt ℂ ω (fun p : ℂ × ℂ => p.1 / p.2)
      (v x j, v x i)).contMDiffAt.comp x ((h₄ j).prodMk_space (h₄ i))).congr_of_eventuallyEq ?_
    filter_upwards [h₁] with y ⟨c, hc0, hc⟩
    rw [← hc]
    exact mul_div_mul_left _ _ hc0
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (L x).rep_nonzero
    refine ⟨fun y j => (L y).rep j / (L y).rep i, contMDiffAt_pi_space.2 fun j => h x i j hi, ?_⟩
    have h₁ : ∀ᶠ y in 𝓝 x, (L y).rep i / (L y).rep i ≠ 0 :=
      (h x i i hi).continuousAt.eventually_ne (by rw [div_self hi]; exact one_ne_zero)
    filter_upwards [h₁] with y hy
    have h₂ : (L y).rep i ≠ 0 := fun h0 => hy (by rw [h0, div_zero])
    have h₃ : (fun j => (L y).rep j / (L y).rep i) = ((L y).rep i)⁻¹ • (L y).rep :=
      funext fun j => div_eq_inv_mul _ _
    rw [h₃, Projectivization.submodule_eq,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero h₂))]

end Coordinates

end Published3.HolomorphicLine

end
