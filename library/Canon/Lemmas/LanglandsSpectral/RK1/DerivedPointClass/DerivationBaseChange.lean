import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Tensor

/-!
# Derivations under base change

The exchange maps of a square of monoidal left adjoints are lax monoidal, so the base change of a
triangle whose connecting map is a derivation has such a connecting map.

See more: Lurie, *Higher algebra*, Corollary 7.3.2.7.

## Main results

* `LanglandsSpectral.RankOne.tensorHom_exchangeMap_μ`: exchange maps are lax monoidal.
* `UnitTriangle.IsBaseChange.isDerivation`: derivations base change.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral.RankOne

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} [S.LaxMonoidal] {adj : I ⊣ S} [adj.IsMonoidal]
  {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
  {I' : D' ⥤ C'} [I'.Monoidal] {S' : C' ⥤ D'} [S'.LaxMonoidal] {adj' : I' ⊣ S'}
  [adj'.IsMonoidal] {F : D ⥤ D'} [F.Monoidal] {G : C ⥤ C'} [G.Monoidal]

/-- **Exchange maps are lax monoidal.** -/
theorem tensorHom_exchangeMap_μ (c : F ⋙ I' ⟶ I ⋙ G) [NatTrans.IsMonoidal c] (X Y : C) :
    (adj.exchangeMap adj' c X ⊗ₘ adj.exchangeMap adj' c Y) ≫ μ S' _ _ ≫ S'.map (μ G X Y) =
      μ F _ _ ≫ F.map (μ S X Y) ≫ adj.exchangeMap adj' c (X ⊗ Y) := by
  simp only [Adjunction.exchangeMap]
  rw [← assoc, UnitTriangle.homEquiv_tensorHom, ← adj'.homEquiv_naturality_right,
    ← adj'.homEquiv_naturality_left, ← adj'.homEquiv_naturality_left]
  congr 1
  have hn := c.naturality (μ S X Y)
  simp only [Functor.comp_map] at hn
  have ht := NatTrans.IsMonoidal.tensor (τ := c) (S.obj X) (S.obj Y)
  simp only [comp_μ, Functor.comp_obj, assoc] at ht
  rw [reassoc_of% hn, ← G.map_comp, adj.map_μ_comp_counit_app_tensor, G.map_comp,
    ← cancel_epi (μ I' (F.obj (S.obj X)) (F.obj (S.obj Y))), reassoc_of% ht]
  simp only [assoc, Functor.Monoidal.μ_δ_assoc, ← G.map_comp]
  rw [← tensorHom_comp_tensorHom, assoc, μ_natural]

variable [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalPreadditive D]
  [Preadditive D'] [HasShift D' ℤ] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [MonoidalPreadditive D']

/-- **Derivations base change.** -/
theorem UnitTriangle.IsBaseChange.isDerivation [F.Additive] {T : UnitTriangle adj}
    {T' : UnitTriangle adj'} {c : F ⋙ I' ≅ I ⋙ G} [NatTrans.IsMonoidal c.hom]
    {l : G.obj T.degree ⟶ T'.degree} (h : T.IsBaseChange T' c l)
    [IsIso (adj.exchangeMap adj' c.hom (𝟙_ C))] (hd : T.IsDerivation) : T'.IsDerivation := by
  let a : F.obj (S.obj (𝟙_ C)) ⟶ S'.obj (𝟙_ C') :=
    adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G)
  have h' : a ≫ T'.boundary = F.map T.boundary ≫ adj.exchangeMap adj' c.hom T.degree ≫ S'.map l :=
    (assoc _ _ _).trans h
  let b := adj.exchangeMap adj' c.hom T.degree ≫ S'.map l
  have h'' : a ≫ T'.boundary = F.map T.boundary ≫ b := h'
  have hn : ∀ {X Y : C} (f : X ⟶ Y), F.map (S.map f) ≫ adj.exchangeMap adj' c.hom Y =
      adj.exchangeMap adj' c.hom X ≫ S'.map (G.map f) :=
    fun f => adj.exchangeMap_naturality adj' c.hom f
  -- the three products
  have h₁ : (a ⊗ₘ a) ≫ μ S' _ _ ≫ S'.map (λ_ (𝟙_ C')).hom =
      μ F _ _ ≫ F.map (μ S _ _ ≫ S.map (λ_ (𝟙_ C)).hom) ≫ a := by
    simp only [a, ← tensorHom_comp_tensorHom, Functor.map_comp, assoc]
    rw [μ_natural_assoc, reassoc_of% (hn (λ_ (𝟙_ C)).hom),
      ← reassoc_of% (tensorHom_exchangeMap_μ (adj := adj) (adj' := adj') c.hom (𝟙_ C) (𝟙_ C))]
    simp only [← S'.map_comp]
    congr 3
    rw [Functor.Monoidal.map_leftUnitor]
    simp [tensorHom_def', unitors_equal]
  have h₂ : (b ⊗ₘ a) ≫ μ S' _ _ ≫ S'.map (ρ_ T'.degree).hom =
      μ F _ _ ≫ F.map (μ S _ _ ≫ S.map (ρ_ T.degree).hom) ≫ b := by
    simp only [a, b, ← tensorHom_comp_tensorHom, Functor.map_comp, assoc]
    rw [μ_natural_assoc, reassoc_of% (hn (ρ_ T.degree).hom),
      ← reassoc_of% (tensorHom_exchangeMap_μ (adj := adj) (adj' := adj') c.hom T.degree (𝟙_ C))]
    simp only [← S'.map_comp]
    congr 3
    rw [Functor.Monoidal.map_rightUnitor]
    simp [tensorHom_def']
  have h₃ : (a ⊗ₘ b) ≫ μ S' _ _ ≫ S'.map (λ_ T'.degree).hom =
      μ F _ _ ≫ F.map (μ S _ _ ≫ S.map (λ_ T.degree).hom) ≫ b := by
    simp only [a, b, ← tensorHom_comp_tensorHom, Functor.map_comp, assoc]
    rw [μ_natural_assoc, reassoc_of% (hn (λ_ T.degree).hom),
      ← reassoc_of% (tensorHom_exchangeMap_μ (adj := adj) (adj' := adj') c.hom (𝟙_ C) T.degree)]
    simp only [← S'.map_comp]
    congr 3
    rw [Functor.Monoidal.map_leftUnitor]
    simp [tensorHom_def]
  have hd' : μ S (𝟙_ C) (𝟙_ C) ≫ S.map (λ_ (𝟙_ C)).hom ≫ T.boundary =
      T.boundary ▷ _ ≫ μ S T.degree (𝟙_ C) ≫ S.map (ρ_ T.degree).hom +
        _ ◁ T.boundary ≫ μ S (𝟙_ C) T.degree ≫ S.map (λ_ T.degree).hom := hd
  have : IsIso a := inferInstanceAs (IsIso (adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G)))
  have : IsIso (a ⊗ₘ a) := inferInstance
  unfold IsDerivation
  rw [← cancel_epi (a ⊗ₘ a), reassoc_of% h₁, h'', ← F.map_comp_assoc, assoc, hd', F.map_add,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
  congr 1
  · rw [F.map_comp, assoc, ← μ_natural_left_assoc, ← h₂, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h'', id_comp, comp_id]
  · rw [F.map_comp, assoc, ← μ_natural_right_assoc, ← h₃, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h'', id_comp, comp_id]

end LanglandsSpectral.RankOne

end
