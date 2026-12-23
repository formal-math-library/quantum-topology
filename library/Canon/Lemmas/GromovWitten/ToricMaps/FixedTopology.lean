/-
The topology of the space of fixed maps.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FixedSpace

/-!
# The topology of the space of fixed maps

The space of the stable maps to a toric threefold that the torus fixes has only one Hausdorff
topology for which the gluing maps are continuous.

## Main results

* `GromovWitten.ToricMaps.FixedSpace.isHomeomorph_of_continuous_glue`: a bijection from the space of
  fixed maps to a Hausdorff space is a homeomorphism when its composites with the gluing maps are
  continuous.
-/

namespace GromovWitten.ToricMaps

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

/-- `GromovWitten.ToricMaps.FixedSpace` **has only one Hausdorff topology for which gluing is
continuous**: a bijection from it to a Hausdorff space is a homeomorphism when its composites with
the gluing maps are continuous. -/
theorem FixedSpace.isHomeomorph_of_continuous_glue {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (e : FixedSpace X g n β ≃ Y) (h : ∀ Γ : NumberedGraph X g n β, Continuous (e ∘ Γ.glue)) :
    IsHomeomorph e := by
  have he : Continuous e :=
    continuous_iSup_dom.2 fun Γ => continuous_coinduced_dom.2 (h Γ)
  exact he.homeoOfEquivCompactToT2.isHomeomorph

end GromovWitten.ToricMaps
