/-
Subsets of a gluing of three bordisms.
-/
import Canon.Lemmas.Bordism.GluingAssoc

/-!
# Subsets of a gluing of three bordisms

A gluing of three bordisms can be made in two orders.  Subsets of the three bordisms have the same
union in both.

## Main results

* `FurtherNotions.PointAction.image_gluing_assoc`
-/

open BordismB Function Set

namespace FurtherNotions.PointAction

/-- **Sets in a gluing of three bordisms.**  The union of sets of three bordisms in the gluing of
the first two with the third is that in the gluing of the first with the last two. -/
theorem image_gluing_assoc {M N P' Q : ClosedOrientedManifold 2} {W₁ : BordismB M N}
    {W₂ : BordismB N P'} {W₃ : BordismB P' Q} {X₁₂ : BordismB M P'} {X₂₃ : BordismB N Q}
    {Z : BordismB M Q} {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
    {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier} {k₁₂ : X₁₂.carrier → Z.carrier}
    {k₃ : W₃.carrier → Z.carrier} (h₁₂ : BordismB.IsGluing W₁ W₂ X₁₂ i₁ i₂)
    (h₂₃ : BordismB.IsGluing W₂ W₃ X₂₃ l₂ l₃) (h : BordismB.IsGluing X₁₂ W₃ Z k₁₂ k₃)
    (C₁ : Set W₁.carrier) (C₂ : Set W₂.carrier) (C₃ : Set W₃.carrier) :
    k₁₂ '' (i₁ '' C₁ ∪ i₂ '' C₂) ∪ k₃ '' C₃ =
      (k₁₂ ∘ i₁) '' C₁ ∪ h₂₃.desc (k₁₂ ∘ i₂) k₃ '' (l₃ '' C₃ ∪ l₂ '' C₂) := by
  have h₂ : h₂₃.desc (k₁₂ ∘ i₂) k₃ '' (l₂ '' C₂) = k₁₂ '' (i₂ '' C₂) := by
    rw [image_image, image_image]
    exact image_congr fun w _ => h₂₃.desc_left _ _ w
  have h₃ : h₂₃.desc (k₁₂ ∘ i₂) k₃ '' (l₃ '' C₃) = k₃ '' C₃ := by
    rw [image_image]
    exact image_congr fun w _ => h₂₃.desc_right (BordismB.IsGluing.assoc_compat h₁₂ h) w
  rw [image_union, image_union, h₂, h₃, image_comp]
  ac_rfl

end FurtherNotions.PointAction
