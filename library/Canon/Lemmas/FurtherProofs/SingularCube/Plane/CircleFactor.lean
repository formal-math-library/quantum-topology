/-
Equations of circles which are one far away.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Circles

/-!
# Equations of circles

A circle in the plane with nothing inside has an equation which is one off a given neighbourhood of
its cell.  Multiplied with such a function, a function of curves becomes one of the curves together
with the circle, and it increases or decreases.

## Main definition

* `FurtherProofs.SingularCube.IsCircleFactor O C ρ`: the function `ρ` is such an equation.

## Main results

* `FurtherProofs.SingularCube.IsPicture.exists_isCircleFactor`
* `FurtherProofs.SingularCube.IsCircleFactor.isPicture_mul`
-/

open Set Filter Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The zeros of `ρ` are the circle `C`, and they are simple.  Off a part of `O` it is one. -/
structure IsCircleFactor (O C : Set ℂ) (ρ : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  eq_zero_iff (z : ℂ) : ρ z = 0 ↔ z ∈ C
  fderiv_ne_zero {z : ℂ} : z ∈ C → fderiv ℝ ρ z ≠ 0
  eventuallyEq : ρ =ᶠ[cocompact ℂ] 1
  tsupport_subset : tsupport (ρ - 1) ⊆ O
  le_one (z : ℂ) : ρ z ≤ 1

variable {o f : ℂ → ℝ} {C O : Set ℂ}

/-- A function without zeros on a connected set has one sign there. -/
theorem forall_pos_or_forall_neg (hf : Continuous f) (hO : IsPreconnected O)
    (h : Disjoint O (f ⁻¹' {0})) : (∀ z ∈ O, 0 < f z) ∨ ∀ z ∈ O, f z < 0 := by
  by_contra! ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩
  obtain ⟨x, hx, hx'⟩ := hO.intermediate_value hy hz hf.continuousOn ⟨hy', hz'⟩
  exact h.le_bot ⟨hx, hx'⟩

/-- **A circle with nothing inside has an equation** which is one far away. -/
theorem IsPicture.exists_isCircleFactor (hf : IsPicture o f) (hC : IsCircleOf (f ⁻¹' {0}) C)
    (hO : IsOpen O) (hO' : IsPreconnected O) (hCO : cell C ⊆ O)
    (hfO : Disjoint O (f ⁻¹' {0} \ C)) : ∃ ρ, IsCircleFactor O C ρ := by
  have h1 : Disjoint (inside C) (f ⁻¹' {0}) := disjoint_left.2 fun z hz hz' =>
    hfO.le_bot ⟨hCO (.inl hz), hz', fun h => (disjoint_inside C).le_bot ⟨hz, h⟩⟩
  obtain ⟨φ, hg, hgC, hφO, hφs⟩ := hf.exists_remove hC h1 hO.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hCO)
  have hφO : tsupport φ ⊆ O := disjoint_compl_right_iff_subset.1 hφO
  have hφ : ContDiff ℝ ∞ φ := by simpa using hg.contDiff.sub hf.contDiff
  set g := f + φ with hgf
  have hgO : Disjoint O (g ⁻¹' {0}) := hgC ▸ hfO
  have hg0 {z} (hz : z ∈ O) : g z ≠ 0 := fun h => hgO.le_bot ⟨hz, h⟩
  have hφ0 {z} (hz : z ∉ O) : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφO h)
  have hCO' : C ⊆ O := (subset_cell C).trans hCO
  have h0 (z) : 1 - φ z / g z = 0 ↔ z ∈ C := by
    by_cases hz : g z = 0
    · rw [hz, div_zero, sub_zero]
      exact iff_of_false one_ne_zero fun h => hg0 (hCO' h) hz
    · rw [one_sub_div hz, hgf, Pi.add_apply, add_sub_cancel_right, div_eq_zero_iff]
      exact ⟨fun h => by_contra fun hzC => hz (hgC.superset ⟨h.resolve_right hz, hzC⟩),
        fun h => .inl (hC.subset h)⟩
  have hts : Function.support ((fun z => 1 - φ z / g z) - 1) ⊆ Function.support φ :=
    fun z hz h => hz (by simp [h])
  refine ⟨fun z => 1 - φ z / g z, ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h0, fun {z} hz h2 => ?_,
    ?_, (closure_mono hts).trans hφO, fun z => ?_⟩⟩
  · by_cases hz : z ∈ O
    · exact contDiffAt_const.sub (hφ.contDiffAt.div hg.contDiff.contDiffAt (hg0 hz))
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hz (hφO h)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_div, sub_zero]
  · have hgz := hg0 (hCO' hz)
    have h3 : f =ᶠ[𝓝 z] fun y => (1 - φ y / g y) * g y := by
      filter_upwards [hg.contDiff.continuous.continuousAt.eventually_ne hgz] with y hy
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hy, hgf, Pi.add_apply, add_sub_cancel_right]
    have h4 : DifferentiableAt ℝ (fun y => 1 - φ y / g y) z :=
      (contDiffAt_const.sub (hφ.contDiffAt.div hg.contDiff.contDiffAt hgz)).differentiableAt
        (by simp)
    refine hf.fderiv_ne_zero (hC.subset hz) ?_
    rw [h3.fderiv_eq, fderiv_fun_mul h4 (hg.contDiff.differentiable (by simp) z), h2, (h0 z).2 hz,
      zero_smul, smul_zero, add_zero]
  · filter_upwards [hf.eventuallyEq, hg.eventuallyEq] with z hz hz'
    have h2 : φ z = 0 := by
      rw [← hz] at hz'
      simpa [hgf] using hz'
    simp [h2]
  · rw [sub_le_self_iff]
    by_cases hz : z ∈ O
    · obtain ⟨p, hp⟩ := hC.isJordanCurve.nonempty
      have h2 : g p = φ p := by simp [hgf, show f p = 0 from hC.subset hp]
      have hpO := hCO' hp
      rcases hφs with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
        rcases forall_pos_or_forall_neg hg.contDiff.continuous hO' hgO with h4 | h4
      · exact ((h2 ▸ h4 p hpO).not_ge (h3 p)).elim
      · exact div_nonneg_of_nonpos (h3 z) (h4 z hz).le
      · exact div_nonneg (h3 z) (h4 z hz).le
      · exact ((h2 ▸ h4 p hpO).not_ge (h3 p)).elim
    · rw [hφ0 hz, zero_div]

namespace IsCircleFactor

variable {ρ : ℂ → ℝ} (hρ : IsCircleFactor O C ρ) (hC : IsJordanCurve C)
  (hO : IsPreconnected O) (hCO : C ⊆ O)
include hρ

/-- The zeros of a product. -/
theorem mul_preimage_zero (f : ℂ → ℝ) : (f * ρ) ⁻¹' {0} = f ⁻¹' {0} ∪ C := by
  ext z
  simp [hρ.eq_zero_iff]

include hC hCO in
/-- **The curves with one more circle.** -/
theorem isPicture_mul (hf : IsPicture o f) (hfO : Disjoint O (f ⁻¹' {0})) :
    IsPicture o (f * ρ) where
  contDiff := hf.contDiff.mul hρ.contDiff
  fderiv_ne_zero {z} hz := by
    rw [fderiv_mul (hf.contDiff.differentiable (by simp) z)
      (hρ.contDiff.differentiable (by simp) z)]
    rcases (hρ.mul_preimage_zero f).subset hz with h | h
    · have h1 : f z = 0 := h
      rw [h1, zero_smul, zero_add]
      exact smul_ne_zero (fun h2 => hfO.le_bot ⟨hCO ((hρ.eq_zero_iff z).1 h2), h⟩)
        (hf.fderiv_ne_zero h)
    · rw [(hρ.eq_zero_iff z).2 h, zero_smul, add_zero]
      exact smul_ne_zero (fun h2 => hfO.le_bot ⟨hCO h, h2⟩) (hρ.fderiv_ne_zero h)
  eventuallyEq := by
    filter_upwards [hf.eventuallyEq, hρ.eventuallyEq] with z hz hz'
    rw [Pi.mul_apply, hz', Pi.one_apply, mul_one, hz]
  finite := by
    have h1 : (f ⁻¹' {0} ∪ C) \ C = f ⁻¹' {0} := by
      rw [union_sdiff_right, (hfO.mono_left hCO).symm.sdiff_eq_left]
    have h2 : IsCircleOf (f ⁻¹' {0} ∪ C) C := ⟨hC, subset_union_right, by
      rw [h1]
      exact isClosed_singleton.preimage hf.contDiff.continuous⟩
    rw [hρ.mul_preimage_zero]
    refine (hf.finite.insert C).subset fun D hD => or_iff_not_imp_left.2 fun hDC => ?_
    rw [mem_ofPred, ← h1]
    exact h2.sdiff_iff.2 ⟨hD, hDC⟩

include hO in
/-- The product increases or decreases. -/
theorem mul_le_or_le_mul (hf : IsPicture o f) (hfO : Disjoint O (f ⁻¹' {0})) :
    f * ρ ≤ f ∨ f ≤ f * ρ := by
  have h1 (z) (hz : z ∉ O) : ρ z = 1 := sub_eq_zero.1
    (image_eq_zero_of_notMem_tsupport fun h => hz (hρ.tsupport_subset h) : (ρ - 1) z = 0)
  refine (forall_pos_or_forall_neg hf.contDiff.continuous hO hfO).imp (fun h z => ?_) fun h z => ?_
  all_goals
    rw [Pi.mul_apply]
    by_cases hz : z ∈ O
    · nlinarith [h z hz, hρ.le_one z]
    · rw [h1 z hz, mul_one]

end IsCircleFactor

end FurtherProofs.SingularCube
