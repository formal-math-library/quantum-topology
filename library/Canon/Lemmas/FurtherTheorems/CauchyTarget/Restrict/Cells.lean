/-
Finite semisimple categories among the Cauchy complete linear categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Cells
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Total

/-!
# Finite semisimple categories among the Cauchy complete linear categories

A finite semisimple `k`-linear category is Cauchy complete, so the bicategory
`FinSemisimpleLinCat k` sits in `TwoVect k`, with all functors and all natural transformations.
The inclusion is strict: it commutes with composition, with identities and with the constraints of
the two bicategories, and every equation of this kind holds by definition.

## Main definitions

* `incl C`, `inclHom F`, `inclCell η`, `inclIso e`: objects, 1-morphisms, 2-morphisms and invertible
  2-morphisms of `FinSemisimpleLinCat k` in `TwoVect k`.
* `res C h`, `resHom F`, `resCell η`, `resIso e`: the way back, for a finite semisimple `C`.
-/

universe u

open CategoryTheory Bicategory Limits HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

attribute [local instance 10000] Bicategory.toCategoryStruct Bicategory.homCategory

noncomputable section

namespace FurtherTheorems.CauchyTarget

/-- Finite semisimple `k`-linear categories, of the size of the objects of `TwoVect k`. -/
abbrev SemisimpleLinCat (k : Type u) [Field k] : Type (u + 2) :=
  FinSemisimpleLinCat.{u, u, u + 1} k

variable {k : Type u} [Field k]

/-- A finite semisimple category is Cauchy complete. -/
theorem isCauchyComplete_carrier (C : SemisimpleLinCat k) : IsCauchyComplete C.carrier :=
  have : HasFiniteBiproducts C.carrier := inferInstance
  have : IsIdempotentComplete C.carrier := inferInstance
  { }

/-- A finite semisimple linear category as a Cauchy complete one. -/
def incl (C : SemisimpleLinCat k) : TwoVect.{u, u, u + 1} k :=
  ⟨{ carrier := C.carrier, isCauchyComplete := isCauchyComplete_carrier C }⟩

/-- A Cauchy complete linear category that is finite semisimple. -/
def res (C : TwoVect.{u, u, u + 1} k) (h : IsFiniteSemisimpleCategory (Ob C) k) :
    SemisimpleLinCat k :=
  { carrier := Ob C, homFinite := ⟨h.finiteDimensional_hom⟩ }

variable {C D E : SemisimpleLinCat k}

/-- A linear functor between finite semisimple categories as a 1-morphism of `TwoVect k`. -/
def inclHom (F : C ⟶ D) : incl C ⟶ incl D :=
  ⟨InducedBicategory.mkHom F.functor.toCatHom, ⟨F.additive, F.linear⟩⟩

/-- A 1-morphism of `TwoVect k` between finite semisimple categories as a linear functor. -/
def resHom (F : incl C ⟶ incl D) : C ⟶ D :=
  @FinSemisimpleLinCat.Hom.mk _ _ C D (linFunctor F) (linFunctor_additive F) (linFunctor_linear F)

/-- A natural transformation between such functors as a 2-morphism of `TwoVect k`. -/
def inclCell {F G : C ⟶ D} (η : F ⟶ G) : inclHom F ⟶ inclHom G :=
  InducedBicategory.mkHom₂ (NatTrans.toCatHom₂ (show F.functor ⟶ G.functor from η))

/-- A 2-morphism of `TwoVect k` between such functors as a natural transformation. -/
def resCell {F G : C ⟶ D} (η : inclHom F ⟶ inclHom G) : F ⟶ G :=
  η.hom.toNatTrans

/-- An invertible 2-morphism of finite semisimple categories in `TwoVect k`. -/
def inclIso {F G : C ⟶ D} (e : F ≅ G) : inclHom F ≅ inclHom G where
  hom := inclCell e.hom
  inv := inclCell e.inv
  hom_inv_id := congrArg inclCell e.hom_inv_id
  inv_hom_id := congrArg inclCell e.inv_hom_id

/-- An invertible 2-morphism of `TwoVect k` between functors of finite semisimple categories. -/
def resIso {F G : C ⟶ D} (e : inclHom F ≅ inclHom G) : F ≅ G where
  hom := resCell e.hom
  inv := resCell e.inv
  hom_inv_id := congrArg resCell e.hom_inv_id
  inv_hom_id := congrArg resCell e.inv_hom_id

/-- The inclusion is faithful on 2-morphisms. -/
theorem inclCell_injective {F G : C ⟶ D} {η θ : F ⟶ G} (h : inclCell η = inclCell θ) : η = θ :=
  congrArg resCell h

/-! ### The inclusion is strict -/

/-- The functor of an identity. -/
theorem inclHom_id (C : SemisimpleLinCat k) : inclHom (𝟙 C) = 𝟙 (incl C) := rfl

/-- The functor of a composite. -/
theorem inclHom_comp (F : C ⟶ D) (G : D ⟶ E) : inclHom (F ≫ G) = inclHom F ≫ inclHom G := rfl

/-- A 1-morphism of `TwoVect k`, restricted, is the given one. -/
theorem inclHom_resHom (F : incl C ⟶ incl D) : inclHom (resHom F) = F := rfl

/-- An invertible 2-morphism of `TwoVect k`, restricted, is the given one. -/
theorem mk_resIso {F G : C ⟶ D} (e : inclHom F ≅ inclHom G) :
    TotalIso.mk (inclIso (resIso e)) = TotalIso.mk e := rfl

/-- The inclusion commutes with the pasting operations. -/
theorem incl_rules (k : Type u) [Field k] :
    (∀ C : SemisimpleLinCat k, TotalHom.mk (inclHom (𝟙 C)) = .id (incl C)) ∧
    (∀ {C D E : SemisimpleLinCat k} (F : C ⟶ D) (G : D ⟶ E),
      TotalHom.mk (inclHom (F ≫ G)) = .comp ⟨inclHom F⟩ ⟨inclHom G⟩) ∧
    (∀ {C D : SemisimpleLinCat k} (F : C ⟶ D),
      TotalCell.mk (inclCell (𝟙 F)) = .id ⟨inclHom F⟩) ∧
    (∀ {C D : SemisimpleLinCat k} {F G : C ⟶ D} (e : F ≅ G),
      TotalCell.mk (inclCell e.hom) = (TotalIso.mk (inclIso e)).hom) ∧
    (∀ {C D : SemisimpleLinCat k} {F G : C ⟶ D} (e : F ≅ G),
      TotalCell.mk (inclCell e.inv) = (TotalIso.mk (inclIso e)).inv) ∧
    (∀ {C D : SemisimpleLinCat k} {F G H : C ⟶ D} (η : F ⟶ G) (θ : G ⟶ H),
      TotalCell.mk (inclCell (η ≫ θ)) = .comp ⟨inclCell η⟩ ⟨inclCell θ⟩) ∧
    (∀ {C D E : SemisimpleLinCat k} (F : C ⟶ D) {G H : D ⟶ E} (η : G ⟶ H),
      TotalCell.mk (inclCell (F ◁ η)) = .whiskerLeft ⟨inclHom F⟩ ⟨inclCell η⟩) ∧
    (∀ {C D E : SemisimpleLinCat k} {F G : C ⟶ D} (η : F ⟶ G) (H : D ⟶ E),
      TotalCell.mk (inclCell (η ▷ H)) = .whiskerRight ⟨inclCell η⟩ ⟨inclHom H⟩) ∧
    (∀ {C D : SemisimpleLinCat k} (F : C ⟶ D),
      TotalIso.mk (inclIso (λ_ F)) = .leftUnitor ⟨inclHom F⟩) ∧
    (∀ {C D : SemisimpleLinCat k} (F : C ⟶ D),
      TotalIso.mk (inclIso (ρ_ F)) = .rightUnitor ⟨inclHom F⟩) ∧
    ∀ {C D E E' : SemisimpleLinCat k} (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ E'),
      TotalIso.mk (inclIso (α_ F G H)) = .associator ⟨inclHom F⟩ ⟨inclHom G⟩ ⟨inclHom H⟩ :=
  ⟨fun _ => rfl, fun F G => TotalHom.mk_comp (inclHom F) (inclHom G), fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun η θ => TotalCell.mk_comp (inclCell η) (inclCell θ),
    fun F _ _ η => TotalCell.mk_whiskerLeft (inclHom F) (inclCell η),
    fun η H => TotalCell.mk_whiskerRight (inclCell η) (inclHom H), fun _ => rfl, fun _ => rfl,
    fun F G H => TotalIso.mk_associator (inclHom F) (inclHom G) (inclHom H)⟩

end FurtherTheorems.CauchyTarget
