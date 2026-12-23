/-
Functions which carry one connection to another one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame

/-!
# Intertwiners

A function `u` with values in the quaternions intertwines the connections `α` and `β` in coordinates
if `du = -α u + u β`.  If its values are unit quaternions, `β` is the transform of `α` by `u`; if
`β = 0` they are parallel frames of `α`.

## Main definitions

* `FurtherProofs.PropertyP.IsIntertwiner α β W u`.

## Main results

* `FurtherProofs.PropertyP.IsFrameAlong.isIntertwiner`: intertwiners from frames.
* `FurtherProofs.PropertyP.IsIntertwiner.gaugeForm_eq`: the transform.
-/

open scoped ContDiff Quaternion Topology
open Set FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α β : F → F →L[ℝ] ℍ[ℝ]} {W : Set F} {u v : F → ℍ[ℝ]}

variable (α β W u) in
/-- The function `u` carries the connection `α` to `β`. -/
structure IsIntertwiner : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u W
  fderiv_eq (x w : F) : x ∈ W → fderiv ℝ u x w = u x * β x w - α x w * u x

/-- Functions which agree on the set. -/
theorem IsIntertwiner.congr (hu : IsIntertwiner α β W u) (hW : IsOpen W) (h : EqOn v u W) :
    IsIntertwiner α β W v :=
  ⟨hu.contDiffOn.congr h, fun x w hx => by
    rw [(h.eventuallyEq_of_mem (hW.mem_nhds hx)).fderiv_eq, hu.fderiv_eq x w hx, h hx]⟩

/-- **Intertwiners from parallel frames.** -/
theorem IsFrameAlong.isIntertwiner {g g' : F → ℍ[ℝ]} (hW : IsOpen W)
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g)
    (hg' : IsFrameAlong (ContinuousLinearMap.id ℝ F) β W g') (hβ : ∀ x ∈ W, ∀ w, (β x w).re = 0) :
    IsIntertwiner α β W fun x => g x * star (g' x) := by
  refine ⟨hg.contDiffOn.mul (conjugation.contDiff.comp_contDiffOn hg'.contDiffOn),
    fun x w hx => ?_⟩
  have h1 : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hg.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt g' (fderiv ℝ g' x) x :=
    ((hg'.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun x => g x * star (g' x)) _ x :=
    h1.mul' (conjugation.hasFDerivAt.comp x h2)
  have h4 := hg.fderiv_eq x w hx
  have h5 := hg'.fderiv_eq x w hx
  have h6 : star (β x w) = -β x w := Quaternion.star_eq_neg.2 (hβ x hx w)
  rw [ContinuousLinearMap.id_apply] at h4 h5
  rw [h3.fderiv]
  simp only [h4, h5, h6, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    conjugation_apply, star_neg, star_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_eq_mul, neg_mul, mul_neg, neg_neg, mul_assoc]
  abel

/-- **The transform of a connection by an intertwiner.** -/
theorem IsIntertwiner.gaugeForm_eq (hu : IsIntertwiner α β W u) {x : F} (hx : x ∈ W)
    (h : u x ≠ 0) : gaugeForm u α x = β x := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [gaugeForm_apply, hu.fderiv_eq x w hx, mul_sub, mul_assoc, inv_mul_cancel_left₀ h]
  abel

end FurtherProofs.PropertyP
