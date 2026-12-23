import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Associator
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeInverse

/-!
# The associativity transformations form a transformation

The naturality isomorphisms of the transformations `(EF)G ⟶ E(FG)` are compatible with
modifications, identities and composites.

## Main results

* `HigherFusion.assocTransNat_natural`, `HigherFusion.assocTransNat_id`,
  `HigherFusion.assocTransNat_comp`: the three equations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]
  {E E' E'' : A ⥤ᵖ B} {F F' F'' : B ⥤ᵖ C} {G G' G'' : C ⥤ᵖ D}

/-- The component of a composite of invertible cells of the naturality. -/
theorem assocTransNatApp_hom (σ : E ⟶ E') (τ : F ⟶ F') (υ : G ⟶ G') (a : A) :
    (assocTransNatApp σ τ υ a).hom =
      (ρ_ (G.map (F.map (σ.app a) ≫ τ.app (E'.obj a)) ≫ υ.app (F'.obj (E'.obj a)))).hom ≫
        (G.mapComp (F.map (σ.app a)) (τ.app (E'.obj a))).hom ▷ υ.app (F'.obj (E'.obj a)) ≫
        (α_ _ _ _).hom ≫ (λ_ _).inv := rfl

/-- The naturality isomorphisms commute with modifications. -/
theorem assocTransNat_natural {σ σ' : E ⟶ E'} {τ τ' : F ⟶ F'} {υ υ' : G ⟶ G'} (Γ : σ ⟶ σ')
    (Δ : τ ⟶ τ') (Θ : υ ⟶ υ') :
    hcompHom₂ (hcompHom₂ Γ Δ) Θ ▷ assocTrans E' F' G' ≫ (assocTransNat σ' τ' υ').hom =
      (assocTransNat σ τ υ).hom ≫ assocTrans E F G ◁ hcompHom₂ Γ (hcompHom₂ Δ Θ) := by
  refine Pseudofunctor.StrongTrans.homCategory.ext fun a => ?_
  let x := F.map (σ.app a)
  let x' := F.map (σ'.app a)
  let γ := F.map₂ (Γ.as.app a)
  let δ := Δ.as.app (E'.obj a)
  let θ := Θ.as.app (F'.obj (E'.obj a))
  let y := τ.app (E'.obj a)
  let y' := τ'.app (E'.obj a)
  let z := υ.app (F'.obj (E'.obj a))
  let z' := υ'.app (F'.obj (E'.obj a))
  change (G.map₂ (γ ▷ y ≫ x' ◁ δ) ▷ z ≫ G.map (x' ≫ y') ◁ θ) ▷ 𝟙 _ ≫
      (ρ_ (G.map (x' ≫ y') ≫ z')).hom ≫ (G.mapComp x' y').hom ▷ z' ≫ (α_ _ _ _).hom ≫
        (λ_ _).inv =
    ((ρ_ (G.map (x ≫ y) ≫ z)).hom ≫ (G.mapComp x y).hom ▷ z ≫ (α_ _ _ _).hom ≫ (λ_ _).inv) ≫
      𝟙 _ ◁ (G.map₂ γ ▷ (G.map y ≫ z) ≫ G.map x' ◁ (G.map₂ δ ▷ z ≫ G.map y' ◁ θ))
  rw [G.map₂_comp, G.map₂_whisker_right, G.map₂_whisker_left]
  calc
    _ = 𝟙 _ ⊗≫ ((G.mapComp x y).hom ≫ G.map₂ γ ▷ G.map y) ▷ z ⊗≫
          (G.mapComp x' y).inv ▷ z ⊗≫ (G.mapComp x' y).hom ▷ z ⊗≫
          (G.map x' ◁ G.map₂ δ) ▷ z ⊗≫
          ((G.mapComp x' y').inv ▷ z ≫ G.map (x' ≫ y') ◁ θ) ⊗≫
          (G.mapComp x' y').hom ▷ z' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((G.mapComp x y).hom ≫ G.map₂ γ ▷ G.map y) ▷ z ⊗≫
          ((G.mapComp x' y).inv ≫ (G.mapComp x' y).hom) ▷ z ⊗≫
          (G.map x' ◁ G.map₂ δ) ▷ z ⊗≫ (G.map x' ≫ G.map y') ◁ θ ⊗≫
          ((G.mapComp x' y').inv ≫ (G.mapComp x' y').hom) ▷ z' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory

/-- The naturality isomorphism at identities. -/
theorem assocTransNat_id (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    (assocTransNat (𝟙 E) (𝟙 F) (𝟙 G)).hom ≫
        assocTrans E F G ◁
          (hcompHom₂ (𝟙 (𝟙 E)) (hcompId F G).hom ≫ (hcompId E (F.comp G)).hom) =
      (hcompHom₂ (hcompId E F).hom (𝟙 (𝟙 G)) ≫ (hcompId (E.comp F) G).hom) ▷
          assocTrans E F G ≫
        (λ_ (assocTrans E F G)).hom ≫ (ρ_ (assocTrans E F G)).inv := by
  refine Pseudofunctor.StrongTrans.homCategory.ext fun a => ?_
  let x := F.map (𝟙 (E.obj a))
  let o := F.obj (E.obj a)
  let i := G.mapId o
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, hcompHom₂_app, hcompId_hom_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_inv_as_app, assocTransNat_hom_app, assocTransNatApp_hom]
  change ((ρ_ (G.map (x ≫ 𝟙 o) ≫ 𝟙 _)).hom ≫ (G.mapComp x (𝟙 o)).hom ▷ 𝟙 (G.obj o) ≫
        (α_ (G.map x) (G.map (𝟙 o)) (𝟙 (G.obj o))).hom ≫ (λ_ _).inv) ≫
      𝟙 (G.obj o) ◁ ((G.map₂ (F.map₂ (𝟙 (𝟙 (E.obj a)))) ▷ (G.map (𝟙 o) ≫ 𝟙 (G.obj o)) ≫
          G.map x ◁ ((ρ_ (G.map (𝟙 o))).hom ≫ i.hom)) ≫
        (ρ_ (G.map x)).hom ≫ G.map₂ (F.mapId (E.obj a)).hom ≫ i.hom) =
    ((G.map₂ ((ρ_ x).hom ≫ (F.mapId (E.obj a)).hom) ▷ 𝟙 (G.obj o) ≫
          G.map (𝟙 o) ◁ 𝟙 (𝟙 (G.obj o))) ≫ (ρ_ (G.map (𝟙 o))).hom ≫ i.hom) ▷ 𝟙 (G.obj o) ≫
      (λ_ (𝟙 (G.obj o))).hom ≫ (ρ_ (𝟙 (G.obj o))).inv
  rw [G.map₂_comp, G.map₂_right_unitor, F.map₂_id, G.map₂_id]
  bicategory

/-- The naturality isomorphism at composites. -/
theorem assocTransNat_comp (σ : E ⟶ E') (σ' : E' ⟶ E'') (τ : F ⟶ F') (τ' : F' ⟶ F'')
    (υ : G ⟶ G') (υ' : G' ⟶ G'') :
    (assocTransNat (σ ≫ σ') (τ ≫ τ') (υ ≫ υ')).hom ≫
        assocTrans E F G ◁ (hcompHom₂ (𝟙 (σ ≫ σ')) (hcompComp τ τ' υ υ').hom ≫
          (hcompComp σ σ' (hcompHom τ υ) (hcompHom τ' υ')).hom) =
      (hcompHom₂ (hcompComp σ σ' τ τ').hom (𝟙 (υ ≫ υ')) ≫
          (hcompComp (hcompHom σ τ) (hcompHom σ' τ') υ υ').hom) ▷ assocTrans E'' F'' G'' ≫
        (α_ _ _ _).hom ≫ hcompHom (hcompHom σ τ) υ ◁ (assocTransNat σ' τ' υ').hom ≫
        (α_ _ _ _).inv ≫
        (assocTransNat σ τ υ).hom ▷ hcompHom σ' (hcompHom τ' υ') ≫ (α_ _ _ _).hom := by
  refine Pseudofunctor.StrongTrans.homCategory.ext fun a => ?_
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, hcompComp_hom_app, hcompHom₂_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, assocTransNat_hom_app, assocTransNatApp_hom]
  let x := σ.app a
  let x' := σ'.app a
  let p := F.map x
  let p' := F.map x'
  let q := F'.map x'
  let t := τ.app (E'.obj a)
  let t₂ := τ.app (E''.obj a)
  let u := τ'.app (E''.obj a)
  let Z := υ.app (F'.obj (E'.obj a))
  let Z₂ := υ.app (F'.obj (E''.obj a))
  let Z₃ := υ.app (F''.obj (E''.obj a))
  let W := υ'.app (F''.obj (E''.obj a))
  let nt : p' ≫ t₂ ⟶ t ≫ q := (τ.naturality x').hom
  let nu : G.map u ≫ Z₃ ⟶ Z₂ ≫ G'.map u := (υ.naturality u).hom
  let nq : G.map q ≫ Z₂ ⟶ Z ≫ G'.map q := (υ.naturality q).hom
  let i : F.map (x ≫ x') ⟶ p ≫ p' := (F.mapComp x x').hom
  have hυ : (υ.naturality (q ≫ u)).hom = (G.mapComp q u).hom ▷ Z₃ ≫ (α_ _ _ _).hom ≫
      G.map q ◁ nu ≫ (α_ _ _ _).inv ≫ nq ▷ G'.map u ≫ (α_ _ _ _).hom ≫
        Z ◁ (G'.mapComp q u).inv := by
    rw [← cancel_mono (Z ◁ (G'.mapComp q u).hom)]
    simp [nu, nq, Z, Z₂, Z₃]
  change ((ρ_ (G.map (F.map (x ≫ x') ≫ t₂ ≫ u) ≫ Z₃ ≫ W)).hom ≫
        (G.mapComp (F.map (x ≫ x')) (t₂ ≫ u)).hom ▷ (Z₃ ≫ W) ≫
        (α_ (G.map (F.map (x ≫ x'))) (G.map (t₂ ≫ u)) (Z₃ ≫ W)).hom ≫ (λ_ _).inv) ≫
      𝟙 _ ◁ ((G.map₂ (F.map₂ (𝟙 (x ≫ x'))) ▷ (G.map (t₂ ≫ u) ≫ Z₃ ≫ W) ≫
          G.map (F.map (x ≫ x')) ◁ ((G.mapComp t₂ u).hom ▷ (Z₃ ≫ W) ≫ (α_ _ _ _).hom ≫
            G.map t₂ ◁ ((α_ _ _ _).inv ≫ nu ▷ W ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)) ≫
        (G.map₂ i ≫ (G.mapComp p p').hom) ▷ ((G.map t₂ ≫ Z₂) ≫ G'.map u ≫ W) ≫ (α_ _ _ _).hom ≫
          G.map p ◁ ((α_ _ _ _).inv ≫
            ((α_ (G.map p') (G.map t₂) Z₂).inv ≫
              ((G.mapComp p' t₂).inv ≫ G.map₂ nt ≫ (G.mapComp t q).hom) ▷ Z₂ ≫
              (α_ (G.map t) (G.map q) Z₂).hom ≫ G.map t ◁ nq ≫ (α_ _ _ _).inv) ▷ (G'.map u ≫ W) ≫
            (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) =
    ((G.map₂ (i ▷ (t₂ ≫ u) ≫ (α_ p p' (t₂ ≫ u)).hom ≫
            p ◁ ((α_ p' t₂ u).inv ≫ nt ▷ u ≫ (α_ t q u).hom) ≫ (α_ p t (q ≫ u)).inv) ▷ (Z₃ ≫ W) ≫
          G.map ((p ≫ t) ≫ q ≫ u) ◁ 𝟙 (Z₃ ≫ W)) ≫
        (G.mapComp (p ≫ t) (q ≫ u)).hom ▷ (Z₃ ≫ W) ≫ (α_ _ _ _).hom ≫
          G.map (p ≫ t) ◁ ((α_ _ _ _).inv ≫ (υ.naturality (q ≫ u)).hom ▷ W ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ▷ 𝟙 _ ≫
      (α_ (G.map (p ≫ t) ≫ Z) (G'.map (q ≫ u) ≫ W) (𝟙 _)).hom ≫
        (G.map (p ≫ t) ≫ Z) ◁ ((ρ_ (G'.map (q ≫ u) ≫ W)).hom ≫ (G'.mapComp q u).hom ▷ W ≫
          (α_ _ _ _).hom ≫ (λ_ _).inv) ≫
        (α_ _ _ _).inv ≫ ((ρ_ (G.map (p ≫ t) ≫ Z)).hom ≫ (G.mapComp p t).hom ▷ Z ≫
          (α_ _ _ _).hom ≫ (λ_ _).inv) ▷ (G'.map q ≫ G'.map u ≫ W) ≫
        (α_ _ _ _).hom
  rw [hυ]
  have hA₁ := SymBicatComp.core_map₂_associator_inv G p' t₂ u
  have hA₂ := SymBicatComp.core_map₂_associator_inv G p t (q ≫ u)
  simp only [PrelaxFunctor.map₂_comp, F.map₂_id, G.map₂_id, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, hA₁, hA₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc,
    Category.comp_id, whiskerLeft_id, Category.id_comp, id_whiskerRight]
  let K := G.mapComp p t
  let c := G.mapComp q u
  let c' := G'.mapComp q u
  let I := G.map₂ i ≫ (G.mapComp p p').hom
  let N := (G.mapComp p' t₂).inv ≫ G.map₂ nt ≫ (G.mapComp t q).hom
  let m := (G.mapComp t₂ u).hom
  let X := G.map (F.map (x ≫ x'))
  let O := (G.mapComp (F.map (x ≫ x')) (t₂ ≫ u)).hom
  symm
  calc
    _ = 𝟙 _ ⊗≫ O ▷ (Z₃ ≫ W) ⊗≫ I ▷ (G.map (t₂ ≫ u) ≫ Z₃ ≫ W) ⊗≫
          G.map p ◁ G.map p' ◁ m ▷ (Z₃ ≫ W) ⊗≫ G.map p ◁ N ▷ (G.map u ≫ Z₃ ≫ W) ⊗≫
          (G.map p ≫ G.map t) ◁ c.inv ▷ (Z₃ ≫ W) ⊗≫
          (K.inv ▷ (G.map (q ≫ u) ≫ Z₃) ≫ G.map (p ≫ t) ◁
            (c.hom ▷ Z₃ ⊗≫ G.map q ◁ nu ⊗≫ nq ▷ G'.map u ⊗≫ Z ◁ c'.inv)) ▷ W ⊗≫
          G.map (p ≫ t) ◁ Z ◁ c'.hom ▷ W ⊗≫ K.hom ▷ (Z ≫ G'.map q ≫ G'.map u ≫ W) ⊗≫ 𝟙 _ := by
      dsimp only [I, N, m, O, K, c, c', Z]
      bicategory
    _ = 𝟙 _ ⊗≫ O ▷ (Z₃ ≫ W) ⊗≫ I ▷ (G.map (t₂ ≫ u) ≫ Z₃ ≫ W) ⊗≫
          G.map p ◁ G.map p' ◁ m ▷ (Z₃ ≫ W) ⊗≫ G.map p ◁ N ▷ (G.map u ≫ Z₃ ≫ W) ⊗≫
          (G.map p ≫ G.map t) ◁ ((c.inv ≫ c.hom) ▷ Z₃ ⊗≫ G.map q ◁ nu ⊗≫ nq ▷ G'.map u) ▷ W ⊗≫
          (((G.map p ≫ G.map t) ◁ (Z ◁ c'.inv) ≫ K.inv ▷ (Z ≫ G'.map (q ≫ u))) ≫
            G.map (p ≫ t) ◁ (Z ◁ c'.hom)) ▷ W ⊗≫
          K.hom ▷ (Z ≫ G'.map q ≫ G'.map u ≫ W) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange K.inv]
      bicategory
    _ = 𝟙 _ ⊗≫ O ▷ (Z₃ ≫ W) ⊗≫ I ▷ (G.map (t₂ ≫ u) ≫ Z₃ ≫ W) ⊗≫
          G.map p ◁ G.map p' ◁ m ▷ (Z₃ ≫ W) ⊗≫
          G.map p ◁ (N ▷ (G.map u ≫ Z₃) ≫ (G.map t ≫ G.map q) ◁ nu) ▷ W ⊗≫
          G.map p ◁ G.map t ◁ nq ▷ (G'.map u ≫ W) ⊗≫
          (G.map p ≫ G.map t) ◁ (Z ◁ (c'.inv ≫ c'.hom)) ▷ W ⊗≫
          (K.inv ≫ K.hom) ▷ (Z ≫ G'.map q ≫ G'.map u ≫ W) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Category.assoc, ← whisker_exchange K.inv]
      bicategory
    _ = 𝟙 _ ⊗≫ O ▷ (Z₃ ≫ W) ⊗≫
          (I ▷ (G.map (t₂ ≫ u) ≫ Z₃) ≫ (G.map p ≫ G.map p') ◁
            (m ▷ Z₃ ⊗≫ G.map t₂ ◁ nu)) ▷ W ⊗≫
          G.map p ◁ N ▷ (Z₂ ≫ G'.map u ≫ W) ⊗≫
          G.map p ◁ G.map t ◁ nq ▷ (G'.map u ≫ W) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, ← whisker_exchange N]
      bicategory
    _ = _ := by
      rw [← whisker_exchange I]
      dsimp only [I, N, m, O, X]
      bicategory

/-- The identity is the composite of the associativity transformation and the opposite one. -/
def assocTransUnit (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    𝟙 ((E.comp F).comp G) ≅ assocTrans E F G ≫ assocTransInv E F G :=
  Pseudofunctor.StrongTrans.isoMk (fun m => (λ_ (𝟙 (G.obj (F.obj (E.obj m))))).symm)
    fun {a b} f => by
      rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat']
      exact ChangeComparison.idNat_unit (G.map (F.map (E.map f)))

/-- The identity is the composite of the opposite associativity transformation and the
associativity transformation. -/
def assocTransCounit (E : A ⥤ᵖ B) (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    𝟙 (E.comp (F.comp G)) ≅ assocTransInv E F G ≫ assocTrans E F G :=
  Pseudofunctor.StrongTrans.isoMk (fun m => (λ_ (𝟙 (G.obj (F.obj (E.obj m))))).symm)
    fun {a b} f => by
      rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat']
      exact ChangeComparison.idNat_unit (G.map (F.map (E.map f)))

end HigherFusion
