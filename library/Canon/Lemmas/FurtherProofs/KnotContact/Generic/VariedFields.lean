/-
The fields of a family of almost complex structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Universal
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedStructure

/-!
# The fields of a family of structures

The fields `W` and `∑ t i μ i` of a family of almost complex structures are smooth off the zero
section and uniformly bounded at all scales, and the sums are linear in the coefficients.

## Main results

* `KnotContact.IsVariedFamily.contDiffOn_base`, `KnotContact.IsVariedFamily.contDiffOn_combine`:
  the fields are smooth.
* `KnotContact.IsVariedFamily.exists_norm_rescale_le`,
  `KnotContact.IsVariedFamily.exists_norm_rescale_combine_le`: the bounds.
* `KnotContact.IsVariedFamily.combine_add`: the sums are linear.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (fibreScaling)

variable {J W : Phase → Phase →L[ℝ] Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase} {x : Phase}

/-- A field is recovered from the one seen after scaling. -/
theorem eq_rescale (W : Phase → Phase →L[ℝ] Phase) {c : ℝ} (hc : c ≠ 0) (x : Phase) :
    W x = (fibreScaling c).comp ((rescale c W (scaleFibre c⁻¹ x)).comp (fibreScaling c⁻¹)) := by
  have h : ∀ y, fibreScaling c (fibreScaling c⁻¹ y) = y := scaleFibre_inv hc
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [rescale, ContinuousLinearMap.comp_apply, h, scaleFibre_inv hc]

/-- A series of fields is scaled term by term. -/
theorem rescale_combine {c : ℝ} (hc : c ≠ 0) (t : Parameters) (x : Phase) :
    rescale c (combine μ t) x = combine (fun i => rescale c (μ i)) t x := by
  obtain ⟨e, he, he'⟩ := exists_equiv_scaleFibre (inv_ne_zero hc)
  rw [inv_inv] at he'
  have h1 (A : Phase →L[ℝ] Phase) : e.arrowCongr e A =
      (fibreScaling c⁻¹).comp (A.comp (fibreScaling c)) :=
    ContinuousLinearMap.ext fun v => (he _).trans (congrArg (fun v => scaleFibre c⁻¹ (A v)) (he' v))
  refine (h1 _).symm.trans ((e.arrowCongr e).map_tsum.trans (tsum_congr fun i => ?_))
  rw [map_smul, h1]
  rfl

namespace IsVariedFamily

/-- The points whose covectors have a size near one form an open set. -/
theorem isOpen_shell : IsOpen {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} :=
  (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)

private theorem scaleFibre_mem_shell (hx : x.2 ≠ 0) :
    scaleFibre ‖x.2‖⁻¹ x ∈ {x : Phase | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
  have h1 : ‖(scaleFibre ‖x.2‖⁻¹ x).2‖ = 1 := norm_smul_inv_norm hx
  rw [mem_ofPred_eq, h1]
  norm_num

/-- A field that is smooth at all scales where the covector has size near one is smooth off the zero
section. -/
private theorem contDiffOn_of_rescale {W : Phase → Phase →L[ℝ] Phase}
    (hW : ∀ c > 0, ContDiffOn ℝ ∞ (rescale c W) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}) :
    ContDiffOn ℝ ∞ W {x | x.2 ≠ 0} := fun x hx => by
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h1 := (hW _ hc).contDiffAt (isOpen_shell.mem_nhds (scaleFibre_mem_shell hx))
  have h2 : ContDiffAt ℝ ∞ (fun y => (fibreScaling ‖x.2‖).comp
      ((rescale ‖x.2‖ W (scaleFibre ‖x.2‖⁻¹ y)).comp (fibreScaling ‖x.2‖⁻¹))) x :=
    contDiffAt_const.clm_comp ((h1.comp x (fibreScaling ‖x.2‖⁻¹).contDiff.contDiffAt).clm_comp
      contDiffAt_const)
  exact (h2.congr_of_eventuallyEq (.of_forall fun y => eq_rescale W hc.ne' y)).contDiffWithinAt

variable (h : IsVariedFamily J W μ)
include h

/-- The fields are uniformly bounded at all scales. -/
theorem exists_norm_rescale_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c > 0, ∀ x : Phase, 1 / 2 < ‖x.2‖ → ‖x.2‖ < 2 →
    ‖rescale c W x‖ ≤ C ∧ ∀ i, ‖rescale c (μ i) x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.bound.exists_norm_le
  exact ⟨C, hC0, fun c hc x h1 h2 => ⟨hC (none, ⟨c, hc⟩) x ⟨h1, h2⟩,
    fun i => hC (some i, ⟨c, hc⟩) x ⟨h1, h2⟩⟩⟩

/-- The fields `μ i` are bounded at each point off the zero section. -/
theorem exists_norm_le (hx : x.2 ≠ 0) : ∃ C : ℝ, ∀ i, ‖μ i x‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := h.exists_norm_rescale_le
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hy := scaleFibre_mem_shell hx
  refine ⟨‖fibreScaling ‖x.2‖‖ * (C * ‖fibreScaling ‖x.2‖⁻¹‖), fun i => ?_⟩
  rw [eq_rescale (μ i) hc.ne' x]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hC _ hc _ hy.1 hy.2).2 i) (norm_nonneg _))) (norm_nonneg _))

/-- The sums converge off the zero section. -/
theorem summable (t : Parameters) (hx : x.2 ≠ 0) : Summable fun i => t i • μ i x := by
  obtain ⟨C, hC⟩ := h.exists_norm_le hx
  refine .of_norm_bounded ((summable_norm_lp t).mul_right C) fun i => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)

/-- The sums depend linearly on the coefficients. -/
theorem combine_add (s t : Parameters) (hx : x.2 ≠ 0) :
    combine μ (s + t) x = combine μ s x + combine μ t x := by
  rw [combine, combine, combine, ← (h.summable s hx).tsum_add (h.summable t hx)]
  exact tsum_congr fun i => add_smul (s i : ℝ) (t i) (μ i x)

/-- The sums are uniformly bounded at all scales. -/
theorem exists_norm_rescale_combine_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Parameters), ∀ c > 0, ∀ x : Phase,
    1 / 2 < ‖x.2‖ → ‖x.2‖ < 2 → ‖rescale c (combine μ t) x‖ ≤ C * ‖t‖ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_rescale_le
  refine ⟨C, hC0, fun t c hc x h1 h2 => ?_⟩
  rw [rescale_combine hc.ne', ← tsum_norm_lp, ← tsum_mul_left]
  refine tsum_of_norm_bounded ((summable_norm_lp t).mul_left C).hasSum fun i => ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC c hc x h1 h2).2 i) (norm_nonneg _)

/-- The fields are smooth off the zero section. -/
theorem contDiffOn_base : ContDiffOn ℝ ∞ W {x | x.2 ≠ 0} :=
  contDiffOn_of_rescale fun c hc => h.bound.1 (none, ⟨c, hc⟩)

/-- The sums are smooth off the zero section. -/
theorem contDiffOn_combine (t : Parameters) : ContDiffOn ℝ ∞ (combine μ t) {x | x.2 ≠ 0} :=
  contDiffOn_of_rescale fun c hc => by
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDerivWithin_tsum_le
      (h.bound.comp_index fun i : ℕ => (some i, (⟨c, hc⟩ : Ioi (0 : ℝ)))) isOpen_shell 0
    exact (hC t).1.congr fun x _ => rescale_combine hc.ne' t x

end IsVariedFamily

end KnotContact

end
