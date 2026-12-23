import Canon.Lemmas.LanglandsSpectral.SL.Extendable
import Mathlib.CategoryTheory.EqToHom

/-!
# Extendable objects in a strictly commuting diagram

When all the isomorphisms in the data of extension along enlargements have identifications of
objects as components, as for pullback along strictly commuting maps, the compatibilities asked of
them hold.

## Main results

* `LanglandsSpectral.IsExtendable.map_of_eqToHom`: change of the space.
* `LanglandsSpectral.bijective_map_of_isExtendable_of_eqToHom`: bijectivity on the diagonal.
-/

namespace LanglandsSpectral

open CategoryTheory

variable {A M B N : Type*} [Category* A] [Category* M] [Category* B] [Category* N]

/-- The inverse of an isomorphism whose components are identifications is so too. -/
theorem inv_app_eq_eqToHom {F G : A ⥤ B} {e : F ≅ G} {X : A} {h : F.obj X = G.obj X}
    (he : e.hom.app X = eqToHom h) : e.inv.app X = eqToHom h.symm := by
  rw [← cancel_epi (e.hom.app X), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]

/-- Extendability passes along a strictly commuting change of the space. -/
theorem IsExtendable.map_of_eqToHom {src tgt : A ⥤ M} {s : M ⥤ A} {a : src ⋙ s ≅ 𝟭 A}
    {b : tgt ⋙ s ≅ 𝟭 A} {src' tgt' : B ⥤ N} {s' : N ⥤ B} {a' : src' ⋙ s' ≅ 𝟭 B}
    {b' : tgt' ⋙ s' ≅ 𝟭 B} {P : A ⥤ B} {π : M ⥤ N} (c : P ⋙ src' ≅ src ⋙ π)
    (c' : P ⋙ tgt' ≅ tgt ⋙ π) (d : π ⋙ s' ≅ s ⋙ P)
    (ha : ∀ X, ∃ h, a.hom.app X = eqToHom h) (hb : ∀ X, ∃ h, b.hom.app X = eqToHom h)
    (ha' : ∀ X, ∃ h, a'.hom.app X = eqToHom h) (hb' : ∀ X, ∃ h, b'.hom.app X = eqToHom h)
    (hc : ∀ X, ∃ h, c.hom.app X = eqToHom h) (hc' : ∀ X, ∃ h, c'.hom.app X = eqToHom h)
    (hd : ∀ X, ∃ h, d.hom.app X = eqToHom h) {X : A} (hX : IsExtendable a b X) :
    IsExtendable a' b' (P.obj X) := by
  refine IsExtendable.map a b (a' := a') (b' := b') c c' d (fun Y => ?_) (fun Y => ?_) hX
  · obtain ⟨_, h₁⟩ := ha' (P.obj Y)
    obtain ⟨_, h₂⟩ := hc Y
    obtain ⟨_, h₃⟩ := hd (src.obj Y)
    obtain ⟨_, h₄⟩ := ha Y
    simp [inv_app_eq_eqToHom h₁, h₂, h₃, inv_app_eq_eqToHom h₄, eqToHom_map]
  · obtain ⟨_, h₁⟩ := hb' (P.obj Y)
    obtain ⟨_, h₂⟩ := hc' Y
    obtain ⟨_, h₃⟩ := hd (tgt.obj Y)
    obtain ⟨_, h₄⟩ := hb Y
    simp [h₁, inv_app_eq_eqToHom h₂, inv_app_eq_eqToHom h₃, h₄, eqToHom_map]

/-- In a strictly commuting diagram restriction to the diagonal is bijective on maps from an
extendable object to one with the same source and target. -/
theorem bijective_map_of_isExtendable_of_eqToHom {src tgt : B ⥤ N} [src.Full] {s σ : N ⥤ B}
    {D : B ⥤ A} {U : A ⥤ B} {a₀ : src ⋙ s ≅ 𝟭 B} {b₀ : tgt ⋙ s ≅ 𝟭 B} (a₁ : src ⋙ σ ≅ 𝟭 B)
    (b₁ : tgt ⋙ σ ≅ D ⋙ U) (γ : U ⋙ D ≅ 𝟭 A) (c : σ ⋙ D ≅ s ⋙ D)
    (ha₀ : ∀ X, ∃ h, a₀.hom.app X = eqToHom h) (hb₀ : ∀ X, ∃ h, b₀.hom.app X = eqToHom h)
    (ha₁ : ∀ X, ∃ h, a₁.hom.app X = eqToHom h) (hb₁ : ∀ X, ∃ h, b₁.hom.app X = eqToHom h)
    (hγ : ∀ X, ∃ h, γ.hom.app X = eqToHom h) (hc : ∀ X, ∃ h, c.hom.app X = eqToHom h)
    {H K : B} (hH : IsExtendable a₀ b₀ H) (hK : src.obj K = tgt.obj K) :
    Function.Bijective (D.map : (H ⟶ K) → (D.obj H ⟶ D.obj K)) := by
  refine bijective_map_of_isExtendable a₁ b₁ γ c (fun X => ?_) (fun X => ?_) hH (eqToIso hK) ?_
  · obtain ⟨_, h₁⟩ := ha₁ X
    obtain ⟨_, h₂⟩ := ha₀ X
    obtain ⟨_, h₃⟩ := hc (src.obj X)
    simp [inv_app_eq_eqToHom h₁, inv_app_eq_eqToHom h₂, h₃, eqToHom_map]
  · obtain ⟨_, h₁⟩ := hb₁ X
    obtain ⟨_, h₂⟩ := hγ (D.obj X)
    obtain ⟨_, h₃⟩ := hc (tgt.obj X)
    obtain ⟨_, h₄⟩ := hb₀ X
    simp [h₁, h₂, h₃, h₄, eqToHom_map]
  · obtain ⟨_, h₁⟩ := ha₀ K
    obtain ⟨_, h₂⟩ := hb₀ K
    simp [inv_app_eq_eqToHom h₁, h₂, eqToHom_map]

/-- In a strictly commuting triangle over the diagonal the compatibility of the three
isomorphisms holds. -/
theorem map_app_comp_of_eqToHom {C : Type*} [Category* C] {p : C ⥤ A} {q₁ q₂ : A ⥤ B} {D : B ⥤ A}
    {e : p ⋙ q₂ ≅ p ⋙ q₁} {γ₁ : q₁ ⋙ D ≅ 𝟭 A} {γ₂ : q₂ ⋙ D ≅ 𝟭 A}
    (he : ∀ X, ∃ h, e.hom.app X = eqToHom h) (hγ₁ : ∀ X, ∃ h, γ₁.hom.app X = eqToHom h)
    (hγ₂ : ∀ X, ∃ h, γ₂.hom.app X = eqToHom h) (X : C) :
    D.map (e.hom.app X) ≫ γ₁.hom.app (p.obj X) = γ₂.hom.app (p.obj X) := by
  obtain ⟨_, h₁⟩ := he X
  obtain ⟨_, h₂⟩ := hγ₁ (p.obj X)
  obtain ⟨_, h₃⟩ := hγ₂ (p.obj X)
  simp [h₁, h₂, h₃, eqToHom_map]

/-- An object in the image of a functor equalising source and target extends. -/
theorem exists_extension_of_eq {C : Type*} [Category* C] {q : C ⥤ A} {src tgt : A ⥤ M} {s : M ⥤ A}
    {Y : C} (hs : (src ⋙ s).obj (q.obj Y) = q.obj Y) (ht : (tgt ⋙ s).obj (q.obj Y) = q.obj Y)
    (h : (q ⋙ src).obj Y = (q ⋙ tgt).obj Y) :
    ∃ ξ : src.obj (q.obj Y) ⟶ tgt.obj (q.obj Y),
      eqToHom hs.symm ≫ s.map ξ ≫ eqToHom ht = 𝟙 (q.obj Y) :=
  ⟨eqToHom h, by simp [eqToHom_map]⟩

end LanglandsSpectral
