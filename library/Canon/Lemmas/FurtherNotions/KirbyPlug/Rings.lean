/-
Ribbon categories with rings: dotted circles round bundles of strands.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.OpenEnd

/-!
# Rings in a ribbon category

In the calculus of Kirby diagrams a dotted circle round a bundle of strands says that the bundle
runs over a 1-handle.  `FurtherNotions.KirbyPlug.Rings θ` records, for a ribbon category with twist `θ`,
how these circles behave: they slide along every morphism and over maxima and minima, strands pass
freely from the front of a bundle in a ring to its back, a full twist of the bundle disappears, and
a second ring slides off.

## Main definitions

* `FurtherNotions.KirbyPlug.Rings θ`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **Rings** in a ribbon category with twist `θ`: an endomorphism `ring X` of every object `X`,
drawn as a dotted circle round the strands `X`, with the properties of a 1-handle over which these
strands run. -/
structure Rings (θ : 𝟭 C ≅ 𝟭 C) where
  /-- The ring round a bundle of strands. -/
  ring (X : C) : X ⟶ X
  naturality {X Y : C} (f : X ⟶ Y) : f ≫ ring Y = ring X ≫ f
  coevaluation (X : C) : η_ X Xᘁ ≫ ring X ▷ Xᘁ = η_ X Xᘁ ≫ X ◁ ring Xᘁ
  isTransparent (X : C) : IsTransparent (ring X)
  comp_twist (X : C) : ring X ≫ θ.hom.app X = ring X
  comp_ring (X Y : C) : X ◁ ring Y ≫ ring (X ⊗ Y) = ring X ⊗ₘ ring Y

/-- A ring slides along a morphism with an open end at a ring. -/
theorem Rings.open_comp [Preadditive C] {θ : 𝟭 C ≅ 𝟭 C} (R : Rings θ) {P X Y : C}
    (x : Open (R.ring P) X Y) : x.comp (R.ring Y) = Open.pre (R.ring X) x := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  rw [Open.mk_comp, Open.pre_mk, Open.mk_eq_mk, R.naturality, reassoc_of% (R.comp_ring X P),
    MonoidalCategory.tensorHom_def', Category.assoc]

end FurtherNotions.KirbyPlug
