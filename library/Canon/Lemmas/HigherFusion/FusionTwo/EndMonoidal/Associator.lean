import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Tensor
import Canon.CategoryTheory.Bicategory.Monoidal.Basic

/-!
# Associativity of the composition of pseudofunctors

The two bracketings of a composite of three pseudofunctors are joined by a strong transformation
with identity components, and these transformations are pseudonatural in the three
pseudofunctors.

## Main definitions

* `HigherFusion.assocTrans`, `HigherFusion.assocTransInv`: the transformations with identity
  components.
* `HigherFusion.assocTransNat`: their naturality 2-cells.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

open Pseudofunctor.StrongTrans (isoMk)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The two bracketings of a composite have the same unit constraints. -/
theorem comp_comp_mapId_hom (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (a : A) :
    (((E.comp F).comp G).mapId a).hom = ((E.comp (F.comp G)).mapId a).hom := by
  change G.map₂ (F.map₂ (E.mapId a).hom ≫ (F.mapId _).hom) ≫ (G.mapId _).hom =
    G.map₂ (F.map₂ (E.mapId a).hom) ≫ G.map₂ (F.mapId _).hom ≫ (G.mapId _).hom
  simp

/-- The two bracketings of a composite have the same composition constraints. -/
theorem comp_comp_mapComp_hom (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b c : A} (f : a ⟶ b)
    (g : b ⟶ c) :
    (((E.comp F).comp G).mapComp f g).hom = ((E.comp (F.comp G)).mapComp f g).hom := by
  change G.map₂ (F.map₂ (E.mapComp f g).hom ≫ (F.mapComp _ _).hom) ≫ (G.mapComp _ _).hom =
    G.map₂ (F.map₂ (E.mapComp f g).hom) ≫ G.map₂ (F.mapComp _ _).hom ≫ (G.mapComp _ _).hom
  simp

/-- The transformation `(EF)G ⟶ E(FG)` with identity components. -/
def assocTrans (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    (E.comp F).comp G ⟶ E.comp (F.comp G) where
  app a := 𝟙 (G.obj (F.obj (E.obj a)))
  naturality f := ρ_ (G.map (F.map (E.map f))) ≪≫ (λ_ _).symm
  naturality_naturality {a b f g} η := by
    change G.map₂ (F.map₂ (E.map₂ η)) ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ G.map₂ (F.map₂ (E.map₂ η))
    simp
  naturality_id a := by
    have h := comp_comp_mapId_hom E F G a
    change ((ρ_ (G.map (F.map (E.map (𝟙 a))))).hom ≫ (λ_ _).inv) ≫
        𝟙 _ ◁ ((E.comp (F.comp G)).mapId a).hom =
      (((E.comp F).comp G).mapId a).hom ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [h]
    bicategory
  naturality_comp {a b c} f g := by
    have h := comp_comp_mapComp_hom E F G f g
    change ((ρ_ (G.map (F.map (E.map (f ≫ g))))).hom ≫ (λ_ _).inv) ≫
        𝟙 _ ◁ ((E.comp (F.comp G)).mapComp f g).hom =
      (((E.comp F).comp G).mapComp f g).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((ρ_ (G.map (F.map (E.map g)))).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ (G.map (F.map (E.map f)))).hom ≫ (λ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom
    rw [h]
    bicategory

/-- The transformation `E(FG) ⟶ (EF)G` with identity components. -/
def assocTransInv (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    E.comp (F.comp G) ⟶ (E.comp F).comp G where
  app a := 𝟙 (G.obj (F.obj (E.obj a)))
  naturality f := ρ_ (G.map (F.map (E.map f))) ≪≫ (λ_ _).symm
  naturality_naturality {a b f g} η := by
    change G.map₂ (F.map₂ (E.map₂ η)) ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ G.map₂ (F.map₂ (E.map₂ η))
    simp
  naturality_id a := by
    have h := comp_comp_mapId_hom E F G a
    change ((ρ_ (G.map (F.map (E.map (𝟙 a))))).hom ≫ (λ_ _).inv) ≫
        𝟙 _ ◁ (((E.comp F).comp G).mapId a).hom =
      ((E.comp (F.comp G)).mapId a).hom ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [h]
    bicategory
  naturality_comp {a b c} f g := by
    have h := comp_comp_mapComp_hom E F G f g
    change ((ρ_ (G.map (F.map (E.map (f ≫ g))))).hom ≫ (λ_ _).inv) ≫
        𝟙 _ ◁ (((E.comp F).comp G).mapComp f g).hom =
      ((E.comp (F.comp G)).mapComp f g).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((ρ_ (G.map (F.map (E.map g)))).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ (G.map (F.map (E.map f)))).hom ≫ (λ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom
    rw [h]
    bicategory

variable {E E' : A ⥤ᵖ B} {F F' : B ⥤ᵖ C} {G G' : C ⥤ᵖ D}

/-- The component of the naturality of the associativity transformations. -/
def assocTransNatApp (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') (a : A) :
    (hcompHom (hcompHom σ τ) υ ≫ assocTrans E' F' G').app a ≅
      (assocTrans E F G ≫ hcompHom σ (hcompHom τ υ)).app a :=
  ρ_ (G.map (F.map (σ.app a) ≫ τ.app (E'.obj a)) ≫ υ.app (F'.obj (E'.obj a))) ≪≫
    whiskerRightIso (G.mapComp (F.map (σ.app a)) (τ.app (E'.obj a))) _ ≪≫ α_ _ _ _ ≪≫ (λ_ _).symm

/-- The 2-cell of a composite of two squares, as in a composite of transformations. -/
def squareComp {x₀ x₁ x₂ y₀ y₁ y₂ : D} {u : x₀ ⟶ y₀} {v : x₁ ⟶ y₁} {w : x₂ ⟶ y₂}
    {h₁ : x₀ ⟶ x₁} {h₁' : y₀ ⟶ y₁} {h₂ : x₁ ⟶ x₂} {h₂' : y₁ ⟶ y₂} (n₁ : u ≫ h₁' ⟶ h₁ ≫ v)
    (n₂ : v ≫ h₂' ⟶ h₂ ≫ w) : u ≫ h₁' ≫ h₂' ⟶ (h₁ ≫ h₂) ≫ w :=
  (α_ _ _ _).inv ≫ n₁ ▷ h₂' ≫ (α_ _ _ _).hom ≫ h₁ ◁ n₂ ≫ (α_ _ _ _).inv

/-- The image of a square under a pseudofunctor, between composition constraints. -/
def squareMap (K : C ⥤ᵖ D) {c₀ c₁ c₂ c₃ : C} {p : c₀ ⟶ c₁} {q : c₁ ⟶ c₃} {q' : c₀ ⟶ c₂}
    {p' : c₂ ⟶ c₃} (S : p ≫ q ⟶ q' ≫ p') : K.map p ≫ K.map q ⟶ K.map q' ≫ K.map p' :=
  (K.mapComp p q).inv ≫ K.map₂ S ≫ (K.mapComp q' p').hom

/-- The image under a pseudofunctor of a composite of two squares. -/
theorem squareMap_comp (K : C ⥤ᵖ D) {c₀ c₁ c₂ c₃ c₄ c₅ : C} {p : c₀ ⟶ c₁} {q : c₁ ⟶ c₃}
    {q' : c₀ ⟶ c₂} {p' : c₂ ⟶ c₃} {s : c₃ ⟶ c₅} {s' : c₂ ⟶ c₄} {r : c₄ ⟶ c₅}
    (S : p ≫ q ⟶ q' ≫ p') (T : p' ≫ s ⟶ s' ≫ r) :
    K.map p ◁ (K.mapComp q s).hom ≫ squareComp (squareMap K S) (squareMap K T) =
      squareMap K ((α_ _ _ _).inv ≫ S ▷ s ≫ (α_ _ _ _).hom ≫ q' ◁ T ≫ (α_ _ _ _).inv) ≫
        (K.mapComp q' s').hom ▷ K.map r := by
  simp only [squareComp, squareMap]
  simp
  rw [associator_inv_mapComp_whiskerRight, Iso.inv_hom_id_assoc,
    reassoc_of% mapComp_inv_associator_inv_mapComp]

/-- The equation of squares behind the naturality of the associativity transformations. -/
theorem squareComp_assoc_natural {c₀ c₁ c₂ c₃ c₄ c₅ : C} {p : c₀ ⟶ c₁} {q : c₁ ⟶ c₃}
    {q' : c₀ ⟶ c₂} {p' : c₂ ⟶ c₃} {s : c₃ ⟶ c₅} {s' : c₂ ⟶ c₄} {r : c₄ ⟶ c₅}
    (S : p ≫ q ⟶ q' ≫ p') (T : p' ≫ s ⟶ s' ≫ r) (υ : G ⟶ G') :
    G.map p ◁ ((ρ_ (G.map (q ≫ s) ≫ υ.app c₅)).hom ≫ (G.mapComp q s).hom ▷ υ.app c₅ ≫
        (α_ _ _ _).hom ≫ (λ_ _).inv) ≫
      squareComp ((ρ_ (G.map p)).hom ≫ (λ_ _).inv)
        (squareComp (squareMap G S) (squareComp (squareMap G T) (υ.naturality r).hom)) =
    squareComp (squareComp
        (squareMap G ((α_ _ _ _).inv ≫ S ▷ s ≫ (α_ _ _ _).hom ≫ q' ◁ T ≫ (α_ _ _ _).inv))
        (υ.naturality r).hom) ((ρ_ (G'.map r)).hom ≫ (λ_ _).inv) ≫
      ((ρ_ (G.map (q' ≫ s') ≫ υ.app c₄)).hom ≫ (G.mapComp q' s').hom ▷ υ.app c₄ ≫
        (α_ _ _ _).hom ≫ (λ_ _).inv) ▷ G'.map r := by
  have h := squareMap_comp G S T
  simp only [squareComp] at h ⊢
  calc _ = 𝟙 _ ⊗≫ (G.map p ◁ (G.mapComp q s).hom ≫ (α_ _ _ _).inv ≫
            squareMap G S ▷ G.map s ≫ (α_ _ _ _).hom ≫ G.map q' ◁ squareMap G T ≫
            (α_ _ _ _).inv) ▷ υ.app c₅ ⊗≫
          G.map q' ◁ G.map s' ◁ (υ.naturality r).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ squareMap G ((α_ _ _ _).inv ≫ S ▷ s ≫ (α_ _ _ _).hom ≫ q' ◁ T ≫
            (α_ _ _ _).inv) ▷ υ.app c₅ ⊗≫
          ((G.mapComp q' s').hom ▷ (G.map r ≫ υ.app c₅) ≫
            (G.map q' ≫ G.map s') ◁ (υ.naturality r).hom) ⊗≫ 𝟙 _ := by
        rw [h]
        bicategory
    _ = _ := by
        rw [← whisker_exchange (G.mapComp q' s').hom]
        bicategory

theorem assocTransNatApp_natural (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') {a b : A} (f : a ⟶ b) :
    ((E.comp F).comp G).map f ◁ (assocTransNatApp σ τ υ b).hom ≫
        ((assocTrans E F G ≫ hcompHom σ (hcompHom τ υ)).naturality f).hom =
      ((hcompHom (hcompHom σ τ) υ ≫ assocTrans E' F' G').naturality f).hom ≫
        (assocTransNatApp σ τ υ a).hom ▷ (E'.comp (F'.comp G')).map f := by
  have h := squareComp_assoc_natural (squareMap F (σ.naturality f).hom)
    (τ.naturality (E'.map f)).hom υ
  have hS : squareMap G (squareMap F (σ.naturality f).hom) =
      ((postHom σ (F.comp G)).naturality f).hom := by
    change _ = ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp _ _).inv) ≫
      G.map₂ (F.map₂ (σ.naturality f).hom) ≫ G.map₂ (F.mapComp _ _).hom ≫ (G.mapComp _ _).hom
    simp [squareMap]
  rw [hS] at h
  exact h

/-- The associativity transformations are natural in the three pseudofunctors, up to an
invertible modification. -/
def assocTransNat (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') :
    hcompHom (hcompHom σ τ) υ ≫ assocTrans E' F' G' ≅
      assocTrans E F G ≫ hcompHom σ (hcompHom τ υ) :=
  isoMk (fun a => assocTransNatApp σ τ υ a) fun f => assocTransNatApp_natural σ τ υ f

/-- The component of the naturality modification. -/
theorem assocTransNat_hom_app (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') (a : A) :
    (assocTransNat σ τ υ).hom.as.app a = (assocTransNatApp σ τ υ a).hom := rfl

end HigherFusion
