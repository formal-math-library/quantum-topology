import Canon.Lemmas.LanglandsSpectral.SL.UnionExtension
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Sheaves that extend along enlargements

Let `src` and `tgt` be the pullbacks from sheaves on finite subsets, or on pairs of them, to
sheaves on their enlargements and `s` that along the trivial enlargement.  An object extends
along enlargements when it has a map from `src` to `tgt` which is trivial on the trivial
enlargement.  Such objects are closed under tensor products, are carried to such objects by
pullback along projections, and include the pullbacks from the base.

## Main results

* `LanglandsSpectral.IsExtendable`: the property.
* `LanglandsSpectral.IsExtendable.tensor`, `LanglandsSpectral.IsExtendable.map`: closure.
* `LanglandsSpectral.extensionToUnion_diagonal`: on the diagonal extension to the union is
  trivial.
* `LanglandsSpectral.bijective_map_of_isExtendable`: restriction to the diagonal is bijective on
  maps from extendable objects to objects with an invertible extension.
-/

namespace LanglandsSpectral

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A M B N : Type*} [Category* A] [Category* M] [Category* B] [Category* N]

section

variable {src tgt : A ⥤ M} {s : M ⥤ A} (a : src ⋙ s ≅ 𝟭 A) (b : tgt ⋙ s ≅ 𝟭 A)

/-- The object has a map from its source to its target that is trivial on the trivial
enlargement. -/
def IsExtendable (X : A) : Prop :=
  ∃ ξ : src.obj X ⟶ tgt.obj X, a.inv.app X ≫ s.map ξ ≫ b.hom.app X = 𝟙 X

/-- Extendability does not change along isomorphisms. -/
theorem IsExtendable.of_iso {X Y : A} (h : IsExtendable a b X) (i : X ≅ Y) :
    IsExtendable a b Y := by
  obtain ⟨ξ, hξ⟩ := h
  refine ⟨src.map i.inv ≫ ξ ≫ tgt.map i.hom, ?_⟩
  have h₁ := a.inv.naturality i.inv
  have h₂ := b.hom.naturality i.hom
  dsimp at h₁ h₂
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, h₂, reassoc_of% hξ, Iso.inv_hom_id]

/-- Extendability passes along a functor compatible with source, target and trivial
enlargement. -/
theorem IsExtendable.map {src' tgt' : B ⥤ N} {s' : N ⥤ B} {a' : src' ⋙ s' ≅ 𝟭 B}
    {b' : tgt' ⋙ s' ≅ 𝟭 B} {P : A ⥤ B} {π : M ⥤ N} (c : P ⋙ src' ≅ src ⋙ π)
    (c' : P ⋙ tgt' ≅ tgt ⋙ π) (d : π ⋙ s' ≅ s ⋙ P)
    (ha : ∀ X, a'.inv.app (P.obj X) ≫ s'.map (c.hom.app X) ≫ d.hom.app (src.obj X) =
      P.map (a.inv.app X))
    (hb : ∀ X, d.inv.app (tgt.obj X) ≫ s'.map (c'.inv.app X) ≫ b'.hom.app (P.obj X) =
      P.map (b.hom.app X))
    {X : A} (h : IsExtendable a b X) : IsExtendable a' b' (P.obj X) := by
  obtain ⟨ξ, hξ⟩ := h
  refine ⟨c.hom.app X ≫ π.map ξ ≫ c'.inv.app X, ?_⟩
  have h₁ : s'.map (π.map ξ) =
      d.hom.app (src.obj X) ≫ P.map (s.map ξ) ≫ d.inv.app (tgt.obj X) := by
    have h₂ := d.hom.naturality ξ
    dsimp at h₂
    rw [← reassoc_of% h₂]
    simp
  simp only [Functor.map_comp, Category.assoc, h₁]
  rw [reassoc_of% (ha X), hb X, ← P.map_comp, ← P.map_comp, hξ, P.map_id]

section Monoidal

variable [MonoidalCategory A] [MonoidalCategory M] [src.Monoidal] [tgt.Monoidal] [s.Monoidal]
  [NatTrans.IsMonoidal a.hom] [NatTrans.IsMonoidal b.hom]

/-- Extendable objects are closed under tensor products. -/
theorem IsExtendable.tensor {X Y : A} (hX : IsExtendable a b X) (hY : IsExtendable a b Y) :
    IsExtendable a b (X ⊗ Y) := by
  obtain ⟨ξ, hξ⟩ := hX
  obtain ⟨θ, hθ⟩ := hY
  refine ⟨δ src X Y ≫ (ξ ⊗ₘ θ) ≫ μ tgt X Y, ?_⟩
  have hbm := NatTrans.IsMonoidal.tensor (τ := b.hom) X Y
  have ha' : a.inv.app (X ⊗ Y) ≫ s.map (δ src X Y) ≫ δ s (src.obj X) (src.obj Y) =
      a.inv.app X ⊗ₘ a.inv.app Y := by
    have ham := NatTrans.IsMonoidal.tensor (τ := a.inv) X Y
    simp only [Functor.LaxMonoidal.comp_μ] at ham
    dsimp at ham
    simp only [Category.id_comp] at ham
    rw [ham]
    simp [← Functor.map_comp_assoc]
  simp only [Functor.LaxMonoidal.comp_μ] at hbm
  dsimp at hbm
  simp only [Category.comp_id, Category.assoc] at hbm
  have h₁ : s.map (ξ ⊗ₘ θ) = δ s (src.obj X) (src.obj Y) ≫ (s.map ξ ⊗ₘ s.map θ) ≫
      μ s (tgt.obj X) (tgt.obj Y) := by
    rw [μ_natural, Functor.Monoidal.δ_μ_assoc]
  simp only [Functor.map_comp, Category.assoc, h₁]
  rw [reassoc_of% ha', hbm, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom]
  dsimp at hξ hθ
  simp [hξ, hθ]

end Monoidal

end

/-- The map to the union of an extendable object is trivial on the diagonal. -/
theorem extensionToUnion_diagonal {src tgt : B ⥤ N} {s σ : N ⥤ B} {D : B ⥤ A} {U : A ⥤ B}
    {a₀ : src ⋙ s ≅ 𝟭 B} {b₀ : tgt ⋙ s ≅ 𝟭 B} (a₁ : src ⋙ σ ≅ 𝟭 B) (b₁ : tgt ⋙ σ ≅ D ⋙ U)
    (γ : U ⋙ D ≅ 𝟭 A) (c : σ ⋙ D ≅ s ⋙ D)
    (ha : ∀ X, D.map (a₁.inv.app X) ≫ c.hom.app (src.obj X) = D.map (a₀.inv.app X))
    (hb : ∀ X, D.map (b₁.hom.app X) ≫ γ.hom.app (D.obj X) =
      c.hom.app (tgt.obj X) ≫ D.map (b₀.hom.app X))
    {X : B} {ξ : src.obj X ⟶ tgt.obj X}
    (hξ : a₀.inv.app X ≫ s.map ξ ≫ b₀.hom.app X = 𝟙 X) :
    D.map (extensionToUnion a₁ b₁ ξ) ≫ γ.hom.app (D.obj X) = 𝟙 _ := by
  simp only [extensionToUnion, Functor.map_comp, Category.assoc]
  have h₁ := c.hom.naturality ξ
  dsimp at h₁
  rw [hb X, reassoc_of% h₁, reassoc_of% (ha X), ← D.map_comp, ← D.map_comp, hξ, D.map_id]

/-- **Restriction to the diagonal is bijective on maps from an extendable object to one with an
invertible extension.** -/
theorem bijective_map_of_isExtendable {src tgt : B ⥤ N} [src.Full] {s σ : N ⥤ B} {D : B ⥤ A}
    {U : A ⥤ B} {a₀ : src ⋙ s ≅ 𝟭 B} {b₀ : tgt ⋙ s ≅ 𝟭 B} (a₁ : src ⋙ σ ≅ 𝟭 B)
    (b₁ : tgt ⋙ σ ≅ D ⋙ U) (γ : U ⋙ D ≅ 𝟭 A) (c : σ ⋙ D ≅ s ⋙ D)
    (ha : ∀ X, D.map (a₁.inv.app X) ≫ c.hom.app (src.obj X) = D.map (a₀.inv.app X))
    (hb : ∀ X, D.map (b₁.hom.app X) ≫ γ.hom.app (D.obj X) =
      c.hom.app (tgt.obj X) ≫ D.map (b₀.hom.app X))
    {H K : B} (hH : IsExtendable a₀ b₀ H) (κ : src.obj K ≅ tgt.obj K)
    (hκ : a₀.inv.app K ≫ s.map κ.hom ≫ b₀.hom.app K = 𝟙 K) :
    Function.Bijective (D.map : (H ⟶ K) → (D.obj H ⟶ D.obj K)) := by
  obtain ⟨ξ, hξ⟩ := hH
  exact bijective_map_of_extension a₀ b₀ a₁ b₁ γ ξ κ hξ hκ
    (extensionToUnion_diagonal a₁ b₁ γ c ha hb hξ) (extensionToUnion_diagonal a₁ b₁ γ c ha hb hκ)

end LanglandsSpectral
