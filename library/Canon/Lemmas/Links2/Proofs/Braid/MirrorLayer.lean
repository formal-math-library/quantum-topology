import Canon.Lemmas.Links2.Proofs.Braid.Layers
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.BlockStrands
import Canon.Published2.Braid.Rotation

/-!
# Layers turned about a vertical axis

A layer of strands is turned by `Canon.BraidWord.Layer.mirror`. On the braids of lists of layers
this is the rotation of braids about the vertical axis.

## Main results

* `Published2.Links.Braid.layersBraid_map_mirror`
-/

namespace Published2.Links.Braid

open Canon.BraidWord (Layer)

/-- **The half turns about a vertical axis agree.** For every list of layers the braid of the layers
turned by `Canon.BraidWord.Layer.mirror` is the rotation `Published2.Braid.rotation` of the braid of
the layers. -/
theorem layersBraid_map_mirror {m : ℕ} (w : List (Layer m)) :
    layersBraid (w.map Layer.mirror) = Published2.Braid.rotation m (layersBraid w) := by
  have h : ∀ l : Layer m, layerBraid l.mirror = Published2.Braid.rotation m (layerBraid l) := by
    rintro (_ | ⟨i, c⟩)
    · exact (map_one _).symm
    · have hσ : Published2.Braid.rotation m (_root_.Braid.BraidGroup.σ i) =
          _root_.Braid.BraidGroup.σ i.rev := _root_.Braid.BraidGroup.lift_σ _ _ _ i
      simp only [Layer.mirror, layerBraid]
      split_ifs
      · exact hσ.symm
      · rw [map_inv, hσ]
  simp [layersBraid, map_list_prod, Function.comp_def, h]

end Published2.Links.Braid
