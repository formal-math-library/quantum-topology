import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack
import Canon.Lemmas.Links2.Proofs.StringLink.SlabTangle

/-!
# Stacks of tangles in a slab

The proofs stack one tangle in a slab on another at any height.  The tangles are string links over
the plane without the points under the fixed lines.  The isotopy class of the stack is the product
of the classes of the two tangles in the official monoid of string links, with the lower tangle as
the first factor, whatever the height.

## Main results

* `Published2.Links.SlabTangle.mk_stackAt`, `Published2.Links.SlabTangle.mk_stackOn`: the class of
  the stack is the product of the classes.
* `Published2.Links.SlabTangle.equiv_stackAt`: the stack itself, as a string link.
-/

open Set Clasper

namespace Published2.Links.SlabTangle

variable {n h : ℕ}

/-- An arc of a squeezed tangle is an arc of the squeezed string link. -/
theorem squeezeArc_eq (γ : Canon.SlabTangle n h) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hcr : c + r ≤ 1) (i : Fin n) (t : ℝ) : Canon.SlabTangle.squeezeArc c r (γ.toFun i) t =
      point (((equiv γ).rescale c r hc hr hcr).strand i t)
        (((equiv γ).rescale c r hc hr hcr).height i t) := by
  ext j
  fin_cases j
  exacts [rfl, rfl, add_comm _ _]

/-- The stack of two tangles at a height, `Canon.SlabTangle.stackAt`, is the official stack of the
string links, `Clasper.VerticalStringLink.stack`, with the lower tangle as the first factor. -/
theorem equiv_stackAt {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (γ γ' : Canon.SlabTangle n h) :
    equiv (Canon.SlabTangle.stackAt c hc γ γ') =
      VerticalStringLink.stack c hc.1 hc.2 (equiv γ') (equiv γ) := by
  refine equiv.eq_symm_apply.1 (eq_of_eqOn fun i t _ => ?_)
  have hc' : 0 < 1 - c := by linarith [hc.2]
  change Canon.SlabTangle.stackAtArc c (γ.toFun i) (γ'.toFun i) t = point (ite _ _ _) (ite _ _ _)
  rw [Canon.SlabTangle.stackAtArc]
  rcases lt_trichotomy t c with ht | rfl | ht
  · rw [if_pos ht, if_pos ht.le, if_pos ht.le, squeezeArc_eq]
  · rw [if_neg (lt_irrefl _), if_pos le_rfl, if_pos le_rfl, ← squeezeArc_eq,
      Canon.SlabTangle.squeezeArc_of_notMem γ hc' i (by simp),
      Canon.SlabTangle.squeezeArc_of_notMem γ' hc.1 i (by simp)]
  · rw [if_neg ht.not_gt, if_neg ht.not_ge, if_neg ht.not_ge, squeezeArc_eq]

/-- The isotopy class of the stack of two tangles at any height, `Canon.SlabTangle.stackAt`, is the
product of their classes in the official monoid of string links, `Clasper.StringLinkClass.monoid`,
with the lower tangle as the first factor. -/
theorem mk_stackAt {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (γ γ' : Canon.SlabTangle n h) :
    StringLinkClass.mk (equiv (Canon.SlabTangle.stackAt c hc γ γ')) =
      StringLinkClass.mk (equiv γ') * StringLinkClass.mk (equiv γ) := by
  rw [equiv_stackAt, StringLinkClass.mk_mul_mk]
  exact StringLinkClass.mk_eq_mk (VerticalStringLink.isotopic_stack_stack _ _ _ _ _ _)

/-- The isotopy class of one tangle stacked on another, `Canon.SlabTangle.stackOn`, is the product
of their classes in the official monoid of string links, `Clasper.StringLinkClass.monoid`, with the
lower tangle as the first factor. -/
theorem mk_stackOn (γ γ' : Canon.SlabTangle n h) : StringLinkClass.mk (equiv (γ.stackOn γ')) =
    StringLinkClass.mk (equiv γ') * StringLinkClass.mk (equiv γ) :=
  mk_stackAt _ γ γ'

end Published2.Links.SlabTangle
