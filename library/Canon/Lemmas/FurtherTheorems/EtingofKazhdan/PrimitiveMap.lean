/-
Morphisms of co-Poisson bimonoids and of the Lie bialgebras of their primitive elements.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveLie

/-!
# Morphisms of bimonoids on primitive elements

A morphism of bimonoids restricts to the primitive elements.  It respects the commutators, and it
respects the cobrackets if it respects the co-Poisson brackets.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.PrimitivePart.map`: the restriction to primitive elements.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped ComonObj MonObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Monoid

variable {A A' : C} [MonObj A] [MonObj A'] (F : A ⟶ A') [IsMonHom F]

/-- A morphism of monoids respects `x ↦ x ⊗ 1`. -/
theorem inl_tensorHom : inl A ≫ (F ⊗ₘ F) = F ≫ inl A' := by
  rw [inl, inl, tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    IsMonHom.one_hom, whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- A morphism of monoids respects `x ↦ 1 ⊗ x`. -/
theorem inr_tensorHom : inr A ≫ (F ⊗ₘ F) = F ≫ inr A' := by
  rw [inr, inr, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    IsMonHom.one_hom, ← whisker_exchange, leftUnitor_inv_naturality_assoc]

end Monoid

variable [SymmetricCategory C] [Preadditive C] {B B' V V' : C} [BimonObj B] [BimonObj B']

/-- A morphism of bimonoids respects `primitiveDefect`. -/
theorem primitiveDefect_tensorHom (F : B ⟶ B') [IsBimonHom F] :
    primitiveDefect B ≫ (F ⊗ₘ F) = F ≫ primitiveDefect B' := by
  simp only [primitiveDefect, Preadditive.sub_comp, Preadditive.comp_sub, inl_tensorHom,
    inr_tensorHom, IsComonHom.hom_comul]

namespace PrimitivePart

variable (P : PrimitivePart B V) (P' : PrimitivePart B' V') (F : B ⟶ B')

/-- The restriction of a morphism of bimonoids to the primitive elements. -/
def map : V ⟶ V' :=
  P.incl ≫ F ≫ P'.proj

/-- The restriction to the primitive elements is compatible with the inclusions. -/
theorem map_incl [IsBimonHom F] : P.map P' F ≫ P'.incl = P.incl ≫ F := by
  have h := P'.comp_proj_incl (f := P.incl ≫ F) (by
    rw [Category.assoc, ← primitiveDefect_tensorHom, reassoc_of% P.incl_defect, zero_comp])
  simpa only [map, Category.assoc] using h

/-- The restriction of the identity to the primitive elements. -/
theorem map_id : P.map P (𝟙 B) = 𝟙 V := by
  rw [map, Category.id_comp, P.incl_proj]

/-- The restriction of a composite to the primitive elements. -/
theorem map_comp {B'' V'' : C} [BimonObj B''] (P'' : PrimitivePart B'' V'') [IsBimonHom F]
    (G : B' ⟶ B'') : P.map P'' (F ≫ G) = P.map P' F ≫ P'.map P'' G := by
  have h : P.map P' F ≫ P'.map P'' G = P.map P' F ≫ P'.incl ≫ G ≫ P''.proj := rfl
  rw [h, reassoc_of% P.map_incl P' F, map, Category.assoc]

variable [MonoidalPreadditive C] [IsBimonHom F]

/-- The restriction to the primitive elements respects the brackets. -/
theorem bracket_map : P.bracket ≫ P.map P' F = (P.map P' F ⊗ₘ P.map P' F) ≫ P'.bracket := by
  have := P'.mono_incl
  rw [← cancel_mono P'.incl, Category.assoc, Category.assoc, P.map_incl P' F, P'.bracket_incl,
    reassoc_of% P.bracket_incl, commutator_comp, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, P.map_incl P' F]

/-- The restriction to the primitive elements respects the cobrackets. -/
theorem cobracket_map [CoPoissonObj B] [CoPoissonObj B']
    (hF : CoPoissonObj.cobracket ≫ (F ⊗ₘ F) = F ≫ CoPoissonObj.cobracket) :
    P.cobracket ≫ (P.map P' F ⊗ₘ P.map P' F) = P.map P' F ≫ P'.cobracket := by
  have := P'.mono_tensorHom_incl
  rw [← cancel_mono (P'.incl ⊗ₘ P'.incl), Category.assoc, Category.assoc, P'.cobracket_incl,
    tensorHom_comp_tensorHom, reassoc_of% P.map_incl P' F, P.map_incl P' F,
    ← tensorHom_comp_tensorHom, reassoc_of% P.cobracket_incl, hF]

end PrimitivePart

end FurtherTheorems.EtingofKazhdan
