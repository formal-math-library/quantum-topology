import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Support
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The category of constructible complexes

We define the category of constructible complexes of `ℓ`-adic sheaves on a scheme and the
restriction to it of the functors that keep constructible complexes.

## Main definitions

* `ConstructibleComplex`: the category of constructible complexes.
* `KeepsConstructible`: functors that keep constructible complexes.
* `restrictConstructible`: the restriction of such a functor.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

/-- The category of constructible complexes of `ℓ`-adic sheaves. -/
abbrev ConstructibleComplex (X : Scheme.{u}) :=
  ObjectProperty.FullSubcategory (AdicComplex.IsConstructible (ℓ := ℓ) (X := X))

variable {ℓ}

/-- The constant sheaf is constructible. -/
theorem isConstructible_constant : (AdicComplex.constant ℓ X).IsConstructible :=
  isConstructible_single (isConstructible_of_iso unitIsoFree.symm (isConstructible_free _)) 0

/-- A functor keeps constructible complexes. -/
class KeepsConstructible (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y) : Prop where
  isConstructible {K : AdicComplex ℓ X} : K.IsConstructible → (F.obj K).IsConstructible

instance (f : Y ⟶ X) : KeepsConstructible (AdicComplex.pullback ℓ f) := ⟨fun hK ↦ hK.pullback f⟩

instance (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] :
    KeepsConstructible (AdicComplex.extendByZero ℓ j) :=
  ⟨isConstructible_extendByZero j⟩

instance [TopologicalSpace.NoetherianSpace Y] (i : X ⟶ Y) [IsClosedImmersion i] :
    KeepsConstructible (AdicComplex.pushforward ℓ i) :=
  ⟨isConstructible_pushforward_of_isClosedImmersion i⟩

instance (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y) (G : AdicComplex ℓ Y ⥤ AdicComplex ℓ Z)
    [KeepsConstructible F] [KeepsConstructible G] : KeepsConstructible (F ⋙ G) :=
  ⟨fun hK ↦ KeepsConstructible.isConstructible (F := G)
    (KeepsConstructible.isConstructible (F := F) hK)⟩

instance : KeepsConstructible (𝟭 (AdicComplex ℓ X)) := ⟨id⟩

/-- The restriction of a functor to constructible complexes. -/
noncomputable def restrictConstructible (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y)
    [KeepsConstructible F] : ConstructibleComplex ℓ X ⥤ ConstructibleComplex ℓ Y :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F) fun K ↦ KeepsConstructible.isConstructible K.2

/-- A natural transformation that is invertible on constructible complexes is an isomorphism of the
restrictions to constructible complexes. -/
noncomputable def restrictConstructibleIso {F G : AdicComplex ℓ X ⥤ AdicComplex ℓ Y}
    [KeepsConstructible F] [KeepsConstructible G] (α : F ⟶ G)
    (h : ∀ K : AdicComplex ℓ X, K.IsConstructible → IsIso (α.app K)) :
    restrictConstructible F ≅ restrictConstructible G :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _
    (have := h K.1 K.2; (asIso (α.app K.1) : F.obj K.1 ≅ G.obj K.1)))
      fun f ↦ ObjectProperty.hom_ext _ (α.naturality f.hom)

/-- The restriction of a composition is the composition of the restrictions. -/
noncomputable def restrictConstructibleComp (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y)
    (G : AdicComplex ℓ Y ⥤ AdicComplex ℓ Z) [KeepsConstructible F] [KeepsConstructible G] :
    restrictConstructible (F ⋙ G) ≅ restrictConstructible F ⋙ restrictConstructible G :=
  Iso.refl _

/-- An adjunction of functors that keep constructible complexes restricts to constructible
complexes. -/
noncomputable def restrictConstructibleAdjunction {F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y}
    {G : AdicComplex ℓ Y ⥤ AdicComplex ℓ X} (adj : F ⊣ G) [KeepsConstructible F]
    [KeepsConstructible G] : restrictConstructible F ⊣ restrictConstructible G :=
  adj.restrictFullyFaithful (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

instance (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y) [KeepsConstructible F] [F.Additive] :
    (restrictConstructible F).Additive :=
  inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F) _).Additive

instance (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y) [KeepsConstructible F]
    [F.Linear (PadicAlgCl ℓ)] : (restrictConstructible F).Linear (PadicAlgCl ℓ) :=
  linear_lift ..

section Triangulated

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
  (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y) [KeepsConstructible F] [F.CommShift ℤ]

noncomputable instance : (restrictConstructible F).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F) _).CommShift ℤ)

instance [F.IsTriangulated] : (restrictConstructible F).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F) _).IsTriangulated

end Triangulated

end ComparisonTheorems.GeometricCanonicalBasis
