/-
Replacements inside a ball, carried into the 3-sphere.
-/
import Canon.Lemmas.Knot.TrivalentGraph.OfAmbient

/-!
# Replacements inside a ball, carried into the 3-sphere

The library's `RibbonTrivalentGraph.ReplacesIn` says that a ribbon graph in a space `X` arises
from another by a replacement inside the image of a box.  An open embedding of `X` into the
3-sphere carries such a replacement to one between the graphs carried into the 3-sphere by
`Knot.KTG.ofAmbient`, and back.  The statement in the 3-sphere is written out in terms of the
discs, bands and closed bands of the two graphs.
-/

open Set Metric Topology

namespace Knot.KTG

variable {X : Type*} [TopologicalSpace X]

/-- A replacement inside a box between two ribbon graphs in a space `X` is the same as the
replacement inside the image of the box between the two graphs carried into the 3-sphere by an
open embedding `f` of `X`: the chart is followed by `f`, the figures are the same, and the
ribbon and the discs of the carried graphs are the images of the given ones. -/
theorem replacesIn_ofAmbient_iff (Γ Γ' : RibbonTrivalentGraph X)
    {f : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : IsOpenEmbedding f)
    (hp : IsLocallyPlanar (f '' Γ.ribbon)) (hp' : IsLocallyPlanar (f '' Γ'.ribbon))
    (hs : PiecesImmersed Γ f) (hs' : PiecesImmersed Γ' f)
    (e : (ℝ × ℝ) × ℝ → X) (P D P' D' : Set (ℝ × ℝ)) :
    (IsOpenEmbedding (f ∘ e) ∧
      ((⋃ v, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).disc v)) ∪
          (⋃ i, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).band i)) ∪
          ⋃ j, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).ring j)) ∩
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) = (f ∘ e) '' (P ×ˢ {0}) ∧
      (⋃ v, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).disc v)) ∩
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) = (f ∘ e) '' (D ×ˢ {0}) ∧
      ((⋃ v, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').disc v)) ∪
          (⋃ i, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').band i)) ∪
          ⋃ j, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').ring j)) ∩
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) = (f ∘ e) '' (P' ×ˢ {0}) ∧
      (⋃ v, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').disc v)) ∩
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) = (f ∘ e) '' (D' ×ˢ {0}) ∧
      ((⋃ v, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).disc v)) ∪
          (⋃ i, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).band i)) ∪
          ⋃ j, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).ring j)) \
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
        ((⋃ v, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').disc v)) ∪
          (⋃ i, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').band i)) ∪
          ⋃ j, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').ring j)) \
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) ∧
      (⋃ v, range ((ofAmbient Γ f hf.continuous hf.injective hp hs).disc v)) \
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
        (⋃ v, range ((ofAmbient Γ' f hf.continuous hf.injective hp' hs').disc v)) \
        (f ∘ e) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1)) ↔
      RibbonTrivalentGraph.ReplacesIn e P D P' D' Γ Γ' := by
  have hinj := hf.injective.image_injective
  rw [ribbon_ofAmbient, ribbon_ofAmbient, iUnion_range_ofAmbient_disc,
    iUnion_range_ofAmbient_disc]
  simp only [image_comp, ← image_inter hf.injective, ← image_sdiff hf.injective, hinj.eq_iff]
  rw [IsOpenEmbedding.of_comp_iff e hf]
  rfl

end Knot.KTG
