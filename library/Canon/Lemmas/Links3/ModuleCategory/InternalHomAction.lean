/-
The inverses of the comparison maps of internal Homs.
-/
import Canon.Lemmas.Ostrik.Lineator

/-!
# Inverses of the comparison maps of internal Homs

When the comparison map `c ⊗ Hom(g, l) ⟶ Hom(g, c ⊙ₗ l)` of internal Homs is an isomorphism, its
inverse is natural in `l` and commutes with the right actions of the algebra `Hom(g, g)`.
-/

namespace Published3.InternalHomAction

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.Ostrik

universe v u v₂ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u₂} [Category.{v₂} L]
  [MonoidalLeftAction C L] {g : L} (ih : ∀ l : L, InternalHom C g l)

/-- The inverse of the comparison map is natural in the second argument of the internal Hom. -/
@[reassoc]
theorem ihomMap_inv_tau (c : C) {l l' : L} (f : l ⟶ l') [IsIso (tau ih c l)]
    [IsIso (tau ih c l')] :
    ihomMap ih (c ⊴ₗ f) ≫ inv (tau ih c l') = inv (tau ih c l) ≫ c ◁ ihomMap ih f := by
  rw [IsIso.comp_inv_eq, Category.assoc, tau_naturality_right, IsIso.inv_hom_id_assoc]

/-- The inverse of the comparison map commutes with the right actions of the algebra of internal
endomorphisms. -/
@[reassoc]
theorem ract_inv_tau (c : C) (l : L) [IsIso (tau ih c l)] :
    ract ih (c ⊙ₗ l) ≫ inv (tau ih c l) = inv (tau ih c l) ▷ (ih g).obj ≫
      (α_ c (ih l).obj (ih g).obj).hom ≫ c ◁ ract ih l := by
  rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, ← tau_ract, ← comp_whiskerRight_assoc,
    IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]

end Published3.InternalHomAction
