import Canon.Lemmas.Knot.SeifertAlgorithm.CupModel
import Canon.Published3.Analysis.DomainDefiningFunction

/-!
# Defining functions of a Jordan curve and of its inside

A defining function of a Jordan curve, in the sense of the surfaces of Seifert's algorithm, is a
defining function of the domain inside the curve that is smooth on the whole plane.
-/

open scoped ContDiff

namespace Published3.Links.CupDefining

open Knot.SeifertAlgorithm

/-- On an open set `W` around the closed cell of the Jordan curve `J`, the function `g` is a
defining function of `J` if and only if it is smooth on the whole plane and a defining function of
the domain inside `J`. -/
theorem isDefining_iff {J W : Set ℂ} (hJ : Jordan.IsJordanCurve J) (g : ℂ → ℝ) :
    Cup.IsDefining J W g ↔
      ContDiff ℝ ∞ g ∧ IsDomainDefiningFunction (Jordan.inside J) W g := by
  have hcl : closure (Jordan.inside J) = Jordan.cell J := hJ.closure_inside
  have hfr := hJ.frontier_inside
  constructor
  · intro h
    refine ⟨h.contDiff, h.isOpen, hcl ▸ h.cell_subset, h.contDiff.contDiffOn, fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · exact ⟨fun hneg => by_contra fun hx' => (h.nonneg x hx hx').not_gt hneg, h.neg x⟩
    · rw [hfr]
      exact h.eq_zero_iff x hx
    · rw [hfr] at hx
      exact h.fderiv_ne_zero x hx
  · rintro ⟨hg, h⟩
    refine ⟨h.isOpen, hcl ▸ h.closure_subset, hg, fun z hz => ?_, fun z hz => ?_,
      fun z hz hz' => ?_, fun z hz => ?_⟩
    · rw [h.zero_iff z hz, hfr]
    · exact (h.neg_iff z (h.closure_subset (subset_closure hz))).2 hz
    · exact not_lt.1 fun hneg => hz' ((h.neg_iff z hz).1 hneg)
    · exact h.fderiv_ne_zero z (hfr.symm ▸ hz)

end Published3.Links.CupDefining
