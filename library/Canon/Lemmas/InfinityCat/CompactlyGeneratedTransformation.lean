import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Transformations out of compactly generated infinity-categories

A transformation between functors preserving small colimits out of a compactly generated
infinity-category is invertible as soon as it is so at compact objects.

See more: Lurie, *Higher topos theory*, Proposition 5.5.1.9.

## Main results

* `InfinityCat.IsCompactlyGenerated.isInvertibleTransformation`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

variable {K X : SSet.{u}}

/-- A transformation between functors preserving small colimits out of a compactly generated
infinity-category is invertible if it is so at every compact object. -/
theorem IsCompactlyGenerated.isInvertibleTransformation (hK : IsCompactlyGenerated.{w} K)
    [Quasicategory X] (H : K ⊗ Δ[1] ⟶ X) (h₀ : PreservesSmallColimits.{w} (ι₀ ≫ H))
    (h₁ : PreservesSmallColimits.{w} (ι₁ ≫ H))
    (hH : ∀ s : K _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ s →
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ H)))) :
    IsInvertibleTransformation H := fun x => by
  obtain ⟨_, -, -, S, -, hS, hgen⟩ := hK
  obtain ⟨J, hJ, p, c, -, hp, hc, rfl⟩ := hgen x
  have hh := isColimitCocone_of_sset hc
  refine IsColimitCocone.isInvertibleEdge_component H hh.1 ?_ ?_ fun k => ?_
  · exact (preservesSmallColimits_iff _).1 h₀ J hJ _ _ hh
  · exact (preservesSmallColimits_iff _).1 h₁ J hJ _ _ hh
  · exact hH _ (hS _ (by rw [ι₀_coconeCylinder]; exact hp k))

end InfinityCat
