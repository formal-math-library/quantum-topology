/-
Relative 2-handlebodies built from isotopic framed tangles in one box are 2-equivalent.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.BuiltImage
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.RibbonIsotopy
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Widths

/-!
# Isotopic framed tangles build 2-equivalent handlebodies

A framed tangle and a width determine the relative 2-handlebody in standard form, the width is
changed by an isotopy of the framed link, and an isotopy of the framed tangle with fixed end points
is followed by an isotopy of the front face.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.twoEquivalent_of_fixedEndIsotopic`
-/

open Set Function Filter Topology Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {a c s m t : ℕ} {k : ℕ → ℕ} {S S' : FramedTangleB a c} {W W' : Handlebody s t}

/-- A relative 2-handlebody in standard form is determined by the framed tangle and the width. -/
theorem IsBuiltFrom.eq_of_width {ε : ℝ} (h : W.IsBuiltFrom m k S) (h' : W'.IsBuiltFrom m k S)
    (htr : W.trace = (W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε))
    (htr' : W'.trace = (W'.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W'.height ε)) : W = W' := by
  obtain ⟨⟨v, _, H, _, _⟩, L⟩ := W
  obtain ⟨⟨v', _, H', _, _⟩, L'⟩ := W'
  obtain rfl : v = v' := h.height_eq.trans h'.height_eq.symm
  obtain rfl : H = H' := h.handles_eq.trans h'.handles_eq.symm
  congr 1
  exact FramedLink.ext (Region.trace_injective _ (htr.trans htr'.symm))

/-- **Isotopic framed tangles in one box build 2-equivalent relative 2-handlebodies.** -/
theorem IsBuiltFrom.twoEquivalent_of_fixedEndIsotopic (h : W.IsBuiltFrom m k S)
    (h' : W'.IsBuiltFrom m k S') (hS : S.FixedEndIsotopic S') : W.TwoEquivalent W' := by
  have hin := FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic hS h.isPlaced.hasVerticalEnds
    h'.isPlaced.hasVerticalEnds h.isPlaced.hasBlackboardEnds h'.isPlaced.hasBlackboardEnds
  obtain ⟨ε₀, hε₀, F, hF, hrest, himage⟩ := exists_isFaceIsotopy_ribbon hin s t
  obtain ⟨ε, ⟨V, hV, hVS, -, htr⟩, ⟨V', hV', hVS', hthin, htr'⟩, hε⟩ :=
    (h.eventually_exists_isIsotopic.and (h'.eventually_exists_isIsotopic.and
      (Ioc_mem_nhdsGT hε₀))).exists
  obtain ⟨V'', hi, hb, htr''⟩ := hVS.exists_isIsotopic htr (by rwa [hVS.height_eq])
    (fun φ hφ b v hv => by
      rw [hVS.handles_eq] at hφ
      obtain ⟨i, -, rfl⟩ := hφ
      refine hrest 1 _ (Or.inl ?_)
      rw [standardFoot_apply_two]
      linarith [abs_le.1 (abs_apply_two_le hv)])
    (fun p hp => hrest 1 p (Or.inl hp.1))
    (fun p hp => hrest 1 p (Or.inr (by linarith [hp.1, hVS.height_eq])))
    h'.isPlaced hin.2.1.symm hthin (himage ε hε.2)
  obtain rfl := hb.eq_of_width hVS' htr'' htr'
  have hrel : ∀ {X Y : Handlebody s t}, X.IsIsotopic Y → X.TwoEquivalent Y :=
    fun h => .rel _ _ (Or.inl h)
  exact ((hrel hV).trans _ _ _ (hrel hi)).trans _ _ _ (.symm _ _ (hrel hV'))

end FurtherNotions.RelativeHandlebody.Handlebody

end
