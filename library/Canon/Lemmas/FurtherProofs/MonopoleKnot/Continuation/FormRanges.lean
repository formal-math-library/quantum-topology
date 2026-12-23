/-
Ranges of self-dual forms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearForms

/-!
# Ranges of self-dual forms

Equations become regular by small self-dual forms.  The forms may be taken from each convex set that
contains small multiples of all forms with support in a given set.  Such sets have intersections of
the same kind, and the small forms are one of them.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsFormRange.inter`: intersections.
* `FurtherProofs.MonopoleKnot.SpincBundle.isFormRange_norm_le`: the small forms.
-/

open Manifold Set Topology
open scoped ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace IsFormRange

variable {S : SpincBundle T} {K : Set M} {B B' : Set (M → PairSpace)} (h : S.IsFormRange K B)
include h

/-- The common forms of two ranges are a range of forms. -/
theorem inter (h' : S.IsFormRange K B') : S.IsFormRange K (B ∩ B') where
  convex := h.convex.inter h'.convex
  isForm hη := h.isForm hη.1
  tsupport_subset hη := h.tsupport_subset hη.1
  eventually_smul_mem hη hs := (h.eventually_smul_mem hη hs).and (h'.eventually_smul_mem hη hs)

/-- The halves of the forms in a range are a range of forms. -/
theorem two_smul : S.IsFormRange K {η | (2 : ℝ) • η ∈ B} where
  convex := h.convex.is_linear_preimage (IsLinearMap.isLinearMap_smul (2 : ℝ))
  isForm {η} hη := by
    have h1 := (h.isForm hη).const_smul (1 / 2)
    rwa [smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul] at h1
  tsupport_subset {η} hη := (closure_mono fun x (hx : η x ≠ 0) =>
    (smul_ne_zero (two_ne_zero (α := ℝ)) hx : ((2 : ℝ) • η) x ≠ 0)).trans (h.tsupport_subset hη)
  eventually_smul_mem {η} hη hs :=
    (h.eventually_smul_mem (hη.const_smul 2) ((closure_mono
      (Function.support_const_smul_subset 2 η)).trans hs)).mono fun c hc =>
        show (2 : ℝ) • c • η ∈ B from smul_comm c (2 : ℝ) η ▸ hc

end IsFormRange

/-- The small forms with support in a set are a range of forms. -/
theorem isFormRange_norm_le (S : SpincBundle T) (K : Set M) {ρ : ℝ} (hρ : 0 < ρ) :
    S.IsFormRange K {η | S.IsForm η ∧ tsupport η ⊆ K ∧ ∀ x, ‖η x‖ ≤ ρ} where
  convex η hη ζ hζ a b ha hb hab :=
    ⟨(hη.1.const_smul a).add (hζ.1.const_smul b), (tsupport_add _ _).trans (union_subset
      ((closure_mono (Function.support_const_smul_subset a η)).trans hη.2.1)
      ((closure_mono (Function.support_const_smul_subset b ζ)).trans hζ.2.1)), fun x =>
        mem_closedBall_zero_iff.1 (convex_closedBall (0 : PairSpace) ρ
          (mem_closedBall_zero_iff.2 (hη.2.2 x)) (mem_closedBall_zero_iff.2 (hζ.2.2 x)) ha hb hab)⟩
  isForm hη := hη.1
  tsupport_subset hη := hη.2.1
  eventually_smul_mem {η} hη hs := (hη.eventually_norm_smul_le hρ).mono fun c hc =>
    ⟨hη.const_smul c, (closure_mono (Function.support_const_smul_subset c η)).trans hs, hc⟩

end SpincBundle

end FurtherProofs.MonopoleKnot
