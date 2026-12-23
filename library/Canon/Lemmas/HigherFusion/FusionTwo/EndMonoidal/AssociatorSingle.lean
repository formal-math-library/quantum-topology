import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Associator
import Canon.Lemmas.HigherFusion.FusionTwo.Module.AssociatorNatural

/-!
# Naturality of the associativity transformations in one pseudofunctor

The transformations `(EF)G ⟶ E(FG)` with identity components are natural in each of the three
pseudofunctors, by identity squares.

## Main definitions

* `HigherFusion.assocTransPostPost`, `HigherFusion.assocTransPostPre`,
  `HigherFusion.assocTransPrePre`: the three naturality isomorphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The transformations `(EF)G ⟶ E(FG)` are natural in `E`. -/
def assocTransPostPost {E E' : A ⥤ᵖ B} (σ : E ⟶ E') (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    postHom (postHom σ F) G ≫ assocTrans E' F G ≅ assocTrans E F G ≫ postHom σ (F.comp G) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => ρ_ (G.map (F.map (σ.app a))) ≪≫ (λ_ _).symm)
    fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
    have h := ChangeComparison.idNat_natural ((F.comp G).mapSquare (σ.naturality f))
    conv_rhs at h => rw [show (F.comp G).mapSquare (σ.naturality f) =
      G.mapSquare (F.mapSquare (σ.naturality f)) from SymBicatComp.comp_mapSquare _ _ _]
    exact h

/-- The transformations `(EF)G ⟶ E(FG)` are natural in `F`. -/
def assocTransPostPre (E : A ⥤ᵖ B) {F F' : B ⥤ᵖ C} (τ : F ⟶ F') (G : C ⥤ᵖ D) :
    postHom (preHom E τ) G ≫ assocTrans E F' G ≅ assocTrans E F G ≫ preHom E (postHom τ G) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => ρ_ (G.map (τ.app (E.obj a))) ≪≫ (λ_ _).symm)
    fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
    exact ChangeComparison.idNat_natural (G.mapSquare (τ.naturality (E.map f)))

/-- The transformations `(EF)G ⟶ E(FG)` are natural in `G`. -/
def assocTransPrePre (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) {G G' : C ⥤ᵖ D} (υ : G ⟶ G') :
    preHom (E.comp F) υ ≫ assocTrans E F G' ≅ assocTrans E F G ≫ preHom E (preHom F υ) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => ρ_ (υ.app (F.obj (E.obj a))) ≪≫ (λ_ _).symm)
    fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
    exact ChangeComparison.idNat_natural (υ.naturality (F.map (E.map f)))

end HigherFusion

