/-
Smooth changes of the parameter of a coupon.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceLift
import Canon.Other.Proofs.Lemmas.Analysis.SquareIsotopy.Basic

/-!
# Smooth changes of parameter give the same coupon

Two squares of a space are one coupon when a homeomorphism of the unit square, keeping the two
bases and their directions, takes one to the other.  A smooth change of parameter of the square
that fixes the corners is such a homeomorphism.

## Main results

* `Published2.Links.RibbonGraph.isSameCoupon_of_isSquareDiffeo`
-/

open Set Function
open RibbonGraphB (unitSquare IsSameCoupon)
open RibbonSkein.OtherBridge (unitSquare_eq)

namespace Published2.Links.RibbonGraph

/-- **Changes of parameter of the square** give the same coupon. -/
theorem isSameCoupon_of_isSquareDiffeo {P : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ × ℝ}
    (h : Canon.IsSquareDiffeo P ρ) {X : Type*} (w : ℝ × ℝ → X) :
    IsSameCoupon (fun q : unitSquare => w q) fun q => w (ρ q) := by
  have hb : BijOn ρ unitSquare unitSquare := unitSquare_eq ▸ h.bijOn
  have hc : Continuous (BijOn.equiv ρ hb) :=
    (h.smooth.continuous.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hcont : ∀ c : ℝ, Continuous fun x => (ρ (x, c)).1 := fun c =>
    h.smooth.continuous.fst.comp (by fun_prop : Continuous fun x : ℝ => (x, c))
  have hside : ∀ {c : ℝ}, c = 0 ∨ c = 1 → ∀ q ∈ unitSquare, ((ρ q).2 = c ↔ q.2 = c) := by
    intro c hc01 q hq
    refine ⟨fun he => ?_, fun he => he ▸ h.side_horizontal (he.symm ▸ hc01) hq.1⟩
    have hcorner : ∀ x : ℝ, x = 0 ∨ x = 1 → ρ (x, c) = (x, c) := fun x hx =>
      h.fixed (.inl (by rcases hx with rfl | rfl <;> rcases hc01 with rfl | rfl <;> simp))
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one (hcont c).continuousOn
      (show (ρ q).1 ∈ Icc (ρ (0, c)).1 (ρ (1, c)).1 by
        rw [hcorner 0 (.inl rfl), hcorner 1 (.inr rfl)]
        exact (hb.mapsTo hq).1)
    have hmem : (t, c) ∈ unitSquare := ⟨ht, by rcases hc01 with rfl | rfl <;> simp⟩
    exact (congrArg Prod.snd (hb.injOn hq hmem (Prod.ext hte.symm
      (he.trans (h.side_horizontal hc01 ht).symm))))
  refine ⟨hc.homeoOfEquivCompactToT2, fun q => rfl, fun q => ⟨hside (.inl rfl) q q.2,
    hside (.inr rfl) q q.2⟩, ?_⟩
  rintro ⟨⟨x, c⟩, hq⟩ ⟨⟨x', _⟩, hq'⟩ rfl hc01 hx
  have hmono : StrictMonoOn (fun x => (ρ (x, c)).1) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun x hx => ?_
    · exact (hcont c).continuousOn
    · exact (h.deriv_side_pos hc01 (interior_subset hx)).1
  exact hmono.monotoneOn hq.1 hq'.1 hx

end Published2.Links.RibbonGraph
