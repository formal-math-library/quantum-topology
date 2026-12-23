/-
Parallel frames of flat connections on a whole sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Extension

/-!
# Frames on a whole sheet

A flat connection on a sheet has a parallel frame on the cross.  If the holonomies commute in the
right way the frame extends to the sheet.

## Main definitions

* `FurtherProofs.PropertyP.IsGlobalFrame q α h g`: a frame on the sheet with the holonomies `h`.

## Main results

* `FurtherProofs.PropertyP.exists_isGlobalFrame`: existence.
-/

open scoped ContDiff Quaternion Topology
open Set Complex

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- The function `g` is a parallel frame on the sheet, and the translations by the units of time and
of the plane change it by the holonomies `h`. -/
structure IsGlobalFrame (q : Fin 3 → ℍ[ℝ]) (α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) (h : Fin 3 → ℍ[ℝ])
    (g : ℝ × ℂ → ℍ[ℝ]) : Prop where
  isFrameAlong : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) α sheet g
  add_time (x : ℝ × ℂ) : x ∈ sheet → g (x + (1, 0)) = q 0 * g x * h 0
  add_one (x : ℝ × ℂ) : x ∈ sheet → g (x + (0, 1)) = q 1 * g x * h 1
  add_I (x : ℝ × ℂ) : x ∈ sheet → g (x + (0, I)) = q 2 * g x * h 2

/-- The multiplication from both sides by quaternions other than zero. -/
def mulEquiv {p r : ℍ[ℝ]} (hp : p ≠ 0) (hr : r ≠ 0) : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p r)
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p⁻¹ r⁻¹)
    (fun v => by simp [mul_assoc, hp, hr]) fun v => by simp [mul_assoc, hp, hr]

theorem mulEquiv_apply {p r : ℍ[ℝ]} (hp : p ≠ 0) (hr : r ≠ 0) (v : ℍ[ℝ]) :
    mulEquiv hp hr v = p * v * r := rfl

variable {q h : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]}

/-- A translation of the sheet preserves the equation of parallel frames. -/
theorem fderiv_translate_iff {p r : ℍ[ℝ]} (hp : p ≠ 0) (hr : r ≠ 0) {τ x : ℝ × ℂ}
    (hd : DifferentiableAt ℝ g x) (hg : ∀ᶠ y in 𝓝 x, g (y + τ) = p * g y * r)
    (hα : ∀ v, α (x + τ) v = p * α x v * p⁻¹) :
    (∀ v, fderiv ℝ g (x + τ) v = -(α (x + τ) v * g (x + τ))) ↔
      ∀ v, fderiv ℝ g x v = -(α x v * g x) := by
  have h1 : ∀ v, fderiv ℝ g (x + τ) v = mulEquiv hp hr (fderiv ℝ g x v) := fun v => by
    rw [← fderiv_comp_add_right, Filter.EventuallyEq.fderiv_eq hg]
    exact DFunLike.congr_fun ((mulEquiv hp hr).toContinuousLinearMap.hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv v
  refine forall_congr' fun v => ?_
  have h2 : -(α (x + τ) v * g (x + τ)) = mulEquiv hp hr (-(α x v * g x)) := by
    rw [hα, hg.self_of_nhds, mulEquiv_apply]
    simp [mul_assoc, hp]
  rw [h1, h2, (mulEquiv hp hr).injective.eq_iff]

/-- **Frames extend to the sheet** if the translations commute on their values. -/
theorem exists_isGlobalFrame (hα : IsSheetConnection q α)
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) α cross g) (hh : ∀ i, ‖h i‖ = 1)
    (h0 : ∀ x ∈ cross, g (x + (1, 0)) = q 0 * g x * h 0)
    (h1 : ∀ x ∈ horizontal, g (x + (0, 1)) = q 1 * g x * h 1)
    (h2 : ∀ x ∈ vertical, g (x + (0, I)) = q 2 * g x * h 2)
    (hc : ∀ i j v, q i * (q j * v * h j) * h i = q j * (q i * v * h i) * h j) :
    ∃ g', IsGlobalFrame q α h g' ∧ EqOn g' g cross := by
  have hq0 : ∀ i, q i ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [hα.norm_eq_one i])
  have hh0 : ∀ i, h i ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [hh i])
  let a : Fin 3 → ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] := fun i => mulEquiv (hq0 i) (hh0 i)
  have hab : ∀ i j, Commute (a i) (a j) := fun i j => ContinuousLinearEquiv.ext (funext (hc i j))
  let f : ℝ × ℂ → ℍ[ℝ] := sheetExtension (a 1) (a 2) g
  have hf : ContDiffOn ℝ ∞ f sheet := contDiffOn_sheetExtension (hab 1 2) h1 h2 hg.contDiffOn
  have hfg : EqOn f g cross := fun x hx => sheetExtension_eq h1 h2 hx
  have hf1 : ∀ x, f (x + (0, 1)) = a 1 (f x) := fun x => by
    simpa [latticeVector_eq] using sheetExtension_add (f := g) (hab 1 2) x 1 0
  have hf2 : ∀ x, f (x + (0, I)) = a 2 (f x) := fun x => by
    simpa [latticeVector_eq] using sheetExtension_add (f := g) (hab 1 2) x 0 1
  have hf0 : ∀ x ∈ sheet, f (x + (1, 0)) = a 0 (f x) := fun x hx => by
    set n := ⌊x.2.re⌋
    set k := ⌊x.2.im⌋
    have h3 : x - latticeVector 0 n k ∈ cross := sub_latticeVector_mem_cross hx
    have h4 : x - latticeVector 0 n k + (1, 0) ∈ cross := by
      simpa [cross, horizontal, vertical] using h3
    have h5 : ∀ y, f (y + latticeVector 0 n k) = (a 1 ^ n * a 2 ^ k) (f y) := fun y =>
      sheetExtension_add (hab 1 2) y n k
    have h6 := (((hab 0 1).zpow_right n).mul_right ((hab 0 2).zpow_right k)).eq
    calc f (x + (1, 0)) = f (x - latticeVector 0 n k + (1, 0) + latticeVector 0 n k) := by
          congr 1; abel
      _ = (a 1 ^ n * a 2 ^ k) (a 0 (f (x - latticeVector 0 n k))) := by
          rw [h5, hfg h4, h0 _ h3, hfg h3]; rfl
      _ = a 0 ((a 1 ^ n * a 2 ^ k) (f (x - latticeVector 0 n k))) := (DFunLike.congr_fun h6 _).symm
      _ = a 0 (f x) := by rw [← h5, sub_add_cancel]
  have hd : ∀ x ∈ sheet, DifferentiableAt ℝ f x := fun x hx =>
    (hf.contDiffAt (isOpen_sheet.mem_nhds hx)).differentiableAt (by simp)
  have hev : ∀ (i : Fin 3) (τ : ℝ × ℂ), (∀ y ∈ sheet, f (y + τ) = a i (f y)) →
      (∀ x v, x ∈ sheet → α (x + τ) v = q i * α x v * (q i)⁻¹) → ∀ x ∈ sheet,
      (∀ v, fderiv ℝ f (x + τ) v = -(α (x + τ) v * f (x + τ))) =
        ∀ v, fderiv ℝ f x v = -(α x v * f x) := fun i τ hτ hατ x hx =>
    propext (fderiv_translate_iff (hq0 i) (hh0 i) (hd x hx)
      ((isOpen_sheet.eventually_mem hx).mono hτ) fun v => hατ x v hx)
  have hn : ∀ (i : Fin 3) v, ‖a i v‖ = ‖v‖ := fun i v => by
    show ‖q i * v * h i‖ = ‖v‖
    rw [norm_mul, norm_mul, hα.norm_eq_one, hh, one_mul, mul_one]
  -- the point in the cross
  have hx' : ∀ x : ℝ × ℂ, x = x - latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋ +
      latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋ := fun x => (sub_add_cancel _ _).symm
  refine ⟨f, ⟨⟨hf, fun x hx => ?_, fun x v hx => ?_⟩, hf0, fun x _ => hf1 x, fun x _ => hf2 x⟩, hfg⟩
  · have h3 := sub_latticeVector_mem_cross hx
    have h4 := apply_add_latticeVector (f := fun x => ‖f x‖) (σ := 1)
      (fun x hx => by rw [hf0 x hx, hn]; rfl) (fun x hx => by rw [hf1, hn]; rfl)
      (fun x hx => by rw [hf2, hn]; rfl) (cross_subset_sheet h3) 0 ⌊x.2.re⌋ ⌊x.2.im⌋
    rw [← hx'] at h4
    rw [h4, hfg h3, hg.norm_eq_one _ h3]
    simp
  · have h3 := sub_latticeVector_mem_cross hx
    have h4 := apply_add_latticeVector (f := fun x => ∀ v, fderiv ℝ f x v = -(α x v * f x)) (σ := 1)
      (hev 0 _ hf0 hα.add_time) (hev 1 _ (fun x _ => hf1 x) hα.add_one)
      (hev 2 _ (fun x _ => hf2 x) hα.add_I) (cross_subset_sheet h3) 0 ⌊x.2.re⌋ ⌊x.2.im⌋
    rw [← hx'] at h4
    have h5 : f =ᶠ[𝓝 (x - latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋)] g :=
      hfg.eventuallyEq_of_mem (isOpen_cross.mem_nhds h3)
    simp only [Pi.one_apply, one_zpow, mul_one, Equiv.Perm.one_apply, h5.fderiv_eq,
      h5.self_of_nhds] at h4
    exact h4.mpr (fun v => hg.fderiv_eq _ v h3) v

end FurtherProofs.PropertyP
