/-
The tensor homomorphism of Cauchy complete linear categories given by the completed product.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Points
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The completed product as a homomorphism of bicategories

For 1-cells `F`, `G` the 1-cell `F ⊗ G` sends `x ⊠ y` to `F x ⊠ G y`, and for 2-cells `η`, `θ`
the component of `η ⊗ θ` at `x ⊠ y` is `η x ⊠ θ y`.  The comparisons with identities and
composites are identities on pure tensors.

* `Completed.tensor`: this homomorphism `TwoVect k × TwoVect k ⥤ᵖ TwoVect k`.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k]
  {C C' C'' D D' D'' : TwoVect.{u, u, u + 1} k}

/-- The bilinear functor `(x, y) ↦ F x ⊠ G y`. -/
noncomputable abbrev tensorBilin (F : C ⟶ C') (G : D ⟶ D') :
    (Ob C) ⥤ (Ob D) ⥤ Ob (prodObj C' D') :=
  (linFunctor F) ⋙ boxCurried C' D' ⋙
    (Functor.whiskeringLeft (Ob D) (Ob D') _).obj (linFunctor G)

instance tensorBilin_bilinear (F : C ⟶ C') (G : D ⟶ D') :
    IsBilinearCurried k (tensorBilin F G) where
  add_left f f' y := by
    change ((boxCurried _ _).map ((linFunctor F).map (f + f'))).app _ = _
    rw [(linFunctor F).map_add]
    exact IsBilinearCurried.add_left (k := k) (B := boxCurried C' D') _ _ _
  smul_left a f y := by
    change ((boxCurried _ _).map ((linFunctor F).map (a • f))).app _ = _
    rw [(linFunctor F).map_smul]
    exact IsBilinearCurried.smul_left (k := k) (B := boxCurried C' D') _ _ _
  add_right x y y' g g' := by
    change ((boxCurried _ _).obj ((linFunctor F).obj x)).map ((linFunctor G).map (g + g')) = _
    rw [(linFunctor G).map_add]
    exact IsBilinearCurried.add_right (k := k) (B := boxCurried C' D') _ _ _
  smul_right x y y' a g := by
    change ((boxCurried _ _).obj ((linFunctor F).obj x)).map ((linFunctor G).map (a • g)) = _
    rw [(linFunctor G).map_smul]
    exact IsBilinearCurried.smul_right (k := k) (B := boxCurried C' D') _ _ _


/-- The tensor product `F ⊗ G` of two 1-cells. -/
noncomputable def tensorHom (F : C ⟶ C') (G : D ⟶ D') : prodObj C D ⟶ prodObj C' D' :=
  extendHom (tensorBilin F G)

variable {I : Type (u + 1)} [Category.{u} I]

/-- `F ⊗ G` carries pure tensors to the pure tensors of the images. -/
theorem tens_comp_tensorHom (F : C ⟶ C') (G : D ⟶ D') (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    tens P Q ⋙ (linFunctor (tensorHom F G)) = tens (P ⋙ (linFunctor F)) (Q ⋙ (linFunctor G)) := by
  refine (tens_comp_extend _ P Q).trans (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (box C' D').map (Prod.mkHom ((linFunctor F).map (P.map f)) (𝟙 _)) ≫
      (box C' D').map (Prod.mkHom (𝟙 _) ((linFunctor G).map (Q.map f))) = _
  rw [← Functor.map_comp]
  exact congrArg (box C' D').map
    (Prod.ext (Category.comp_id _) (Category.id_comp _))

instance mapsToTensorHom (F : C ⟶ C') (G : D ⟶ D') (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D))
    (P' : I ⥤ (Ob C')) (Q' : I ⥤ (Ob D')) [hF : MapsTo F P P'] [hG : MapsTo G Q Q'] :
    MapsTo (tensorHom F G) (tens P Q) (tens P' Q') :=
  ⟨(tens_comp_tensorHom F G P Q).trans (congrArg₂ tens hF.eq hG.eq)⟩

/-- `F ⊗ G` on a pure tensor of morphisms. -/
theorem tensorHom_map_box (F : C ⟶ C') (G : D ⟶ D') {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x')
    (g : y ⟶ y') :
    (linFunctor (tensorHom F G)).map ((box C D).map (Prod.mkHom f g)) =
      (box C' D').map (Prod.mkHom ((linFunctor F).map f) ((linFunctor G).map g)) := by
  refine (extend_map_box (tensorBilin F G) f g).trans ?_
  change (box C' D').map (Prod.mkHom ((linFunctor F).map f) (𝟙 _)) ≫
      (box C' D').map (Prod.mkHom (𝟙 _) ((linFunctor G).map g)) = _
  rw [← Functor.map_comp]
  simp

variable (C D) in
/-- All pure tensors `x ⊠ y`, as a family indexed by the pairs. -/
noncomputable abbrev pure₂ : (Ob C) × (Ob D) ⥤ (Ob (prodObj C D)) :=
  tens (CategoryTheory.Prod.fst (Ob C) (Ob D)) (CategoryTheory.Prod.snd (Ob C) (Ob D))

/-- The pure tensors are dense. -/
theorem dense₂ : IsLinearDense k (pure₂ C D) :=
  isLinearDense_box (C := C) (D := D)

section Map₂

variable {F F' F'' : C ⟶ C'} {G G' G'' : D ⟶ D'}

/-- The tensor product `η ⊗ θ` of two 2-cells. -/
noncomputable def tensorHom₂ (η : F ⟶ F') (θ : G ⟶ G') : tensorHom F G ⟶ tensorHom F' G' :=
  homCellMk <| (dense₂ (C := C) (D := D)).lift (F := (linFunctor (tensorHom F G)))
    (G := (linFunctor (tensorHom F' G')))
    { app := fun x =>
        (box C' D').map (Prod.mkHom (cellApp η x.1) (cellApp θ x.2))
      naturality := fun x x' f => by
        have h := fun (H : C ⟶ C') (K : D ⟶ D') => tensorHom_map_box H K f.1 f.2
        refine ((congrArg (· ≫ _) (h F G)).trans ?_).trans (congrArg (_ ≫ ·) (h F' G')).symm
        refine ((box C' D').map_comp _ _).symm.trans
          (Eq.trans ?_ ((box C' D').map_comp _ _))
        exact congrArg _ (Prod.ext (η.hom.toNatTrans.naturality f.1)
            (θ.hom.toNatTrans.naturality f.2)) }

theorem tensorHom₂_app (η : F ⟶ F') (θ : G ⟶ G') (x : Ob C) (y : Ob D) :
    cellApp (tensorHom₂ η θ) ((box C D).obj (x, y)) =
      (box C' D').map (Prod.mkHom (cellApp η x) (cellApp θ y)) :=
  (dense₂ (C := C) (D := D)).lift_app (F := (linFunctor (tensorHom F G)))
    (G := (linFunctor (tensorHom F' G'))) _ (x, y)

theorem EqAlong.tensorHom₂ {P : I ⥤ (Ob C)} {Q : I ⥤ (Ob D)} {η : F ⟶ F'} {θ : G ⟶ G'}
    (hη : EqAlong P η) (hθ : EqAlong Q θ) : EqAlong (tens P Q) (tensorHom₂ η θ) := ⟨fun i => by
  obtain ⟨h₁, e₁⟩ := hη.out i
  obtain ⟨h₂, e₂⟩ := hθ.out i
  refine ⟨congrArg₂ (fun a b => (box C' D').obj (a, b)) h₁ h₂, ?_⟩
  refine (tensorHom₂_app η θ (P.obj i) (Q.obj i)).trans ?_
  rw [e₁, e₂]
  have key : ∀ {a a' : (Ob C')} {b b' : (Ob D')} (ha : a = a') (hb : b = b'),
      (box C' D').map (Prod.mkHom (eqToHom ha) (eqToHom hb)) =
        eqToHom (congrArg₂ (fun a b => (box C' D').obj (a, b)) ha hb) := by
    rintro a _ b _ rfl rfl
    exact (box C' D').map_id (a, b)
  exact key h₁ h₂⟩

instance eqAlong_tensorHom₂ {P : I ⥤ (Ob C)} {Q : I ⥤ (Ob D)} {η : F ⟶ F'} {θ : G ⟶ G'}
    [hη : EqAlong P η] [hθ : EqAlong Q θ] : EqAlong (tens P Q) (tensorHom₂ η θ) :=
  hη.tensorHom₂ hθ

theorem tensorHom₂_ext {α β : tensorHom F G ⟶ tensorHom F' G'}
    (h : ∀ (x : Ob C) (y : Ob D), cellApp α ((box C D).obj (x, y)) =
      cellApp β ((box C D).obj (x, y))) : α = β :=
  cell_ext (dense₂ (C := C) (D := D)) fun p => h p.1 p.2

theorem tensorHom₂_id : tensorHom₂ (𝟙 F) (𝟙 G) = 𝟙 (tensorHom F G) :=
  tensorHom₂_ext fun x y => by
    rw [tensorHom₂_app]
    exact (box C' D').map_id _

theorem tensorHom₂_comp (η : F ⟶ F') (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    tensorHom₂ (η ≫ η') (θ ≫ θ') = tensorHom₂ η θ ≫ tensorHom₂ η' θ' :=
  tensorHom₂_ext fun x y => by
    refine (tensorHom₂_app _ _ x y).trans (Eq.trans ?_
      (congrArg₂ (· ≫ ·) (tensorHom₂_app η θ x y) (tensorHom₂_app η' θ' x y)).symm)
    exact (box C' D').map_comp
      (Prod.mkHom (cellApp η x) (cellApp θ y))
      (Prod.mkHom (cellApp η' x) (cellApp θ' y))

end Map₂

variable (C D) in
/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
noncomputable def tensorId : tensorHom (𝟙 C) (𝟙 D) ≅ 𝟙 (prodObj C D) :=
  pureIso dense₂ _ _

/-- The comparison `(F ≫ F') ⊗ (G ≫ G') ≅ (F ⊗ G) ≫ (F' ⊗ G')`. -/
noncomputable def tensorComp (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'') :
    tensorHom (F ≫ F') (G ≫ G') ≅ tensorHom F G ≫ tensorHom F' G' :=
  pureIso dense₂ _ _

instance eqAlong_tensorId (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    EqAlong (tens P Q) (tensorId C D).hom := ⟨fun i => cellApp_pureIso dense₂ _ _ (P.obj i,
      Q.obj i)⟩

instance eqAlong_tensorComp (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    EqAlong (tens P Q) (tensorComp F F' G G').hom := ⟨fun i =>
  cellApp_pureIso dense₂ _ _ (P.obj i, Q.obj i)⟩

theorem tensorId_hom_app (x : Ob C) (y : Ob D) :
    cellApp (tensorId C D).hom ((box C D).obj (x, y)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := cellApp_pureIso (dense₂ (C := C) (D := D)) (tensorHom (𝟙 C) (𝟙 D)) (𝟙 _) (x, y)
  exact e

theorem tensorComp_hom_app (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : Ob C) (y : Ob D) :
    cellApp (tensorComp F F' G G').hom ((box C D).obj (x, y)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := cellApp_pureIso (dense₂ (C := C) (D := D))
    (tensorHom (F ≫ F') (G ≫ G')) (tensorHom F G ≫ tensorHom F' G') (x, y)
  exact e

theorem tensorComp_inv_app (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : Ob C) (y : Ob D) :
    cellApp (tensorComp F F' G G').inv ((box C D).obj (x, y)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := (EqAlong.inv ⟨cellApp_pureIso (dense₂ (C := C) (D := D))
    (tensorHom (F ≫ F') (G ≫ G')) (tensorHom F G ≫ tensorHom F' G')⟩).out (x, y)
  exact e

theorem tensorHom₂_whiskerLeft (F : C ⟶ C') (G : D ⟶ D') {F' F'' : C' ⟶ C''} {G' G'' : D' ⟶ D''}
    (η : F' ⟶ F'') (θ : G' ⟶ G'') :
    tensorHom₂ (F ◁ η) (G ◁ θ) =
      (tensorComp F F' G G').hom ≫ tensorHom F G ◁ tensorHom₂ η θ ≫
        (tensorComp F F'' G G'').inv :=
  tensorHom₂_ext fun x y => by
    refine (tensorHom₂_app _ _ x y).trans ?_
    let p := (box C D).obj (x, y)
    change _ = cellApp (tensorComp F F' G G').hom p ≫ cellApp (tensorHom₂ η θ)
      ((linFunctor (tensorHom F G)).obj p) ≫ cellApp (tensorComp F F'' G G'').inv p
    rw [tensorComp_hom_app, tensorComp_inv_app]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (tensorHom₂_app η θ ((linFunctor F).obj x) ((linFunctor G).obj y)).symm

theorem tensorHom₂_whiskerRight {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G')
    (H : C' ⟶ C'') (K : D' ⟶ D'') :
    tensorHom₂ (η ▷ H) (θ ▷ K) =
      (tensorComp F H G K).hom ≫ tensorHom₂ η θ ▷ tensorHom H K ≫
        (tensorComp F' H G' K).inv :=
  tensorHom₂_ext fun x y => by
    refine (tensorHom₂_app _ _ x y).trans ?_
    let p := (box C D).obj (x, y)
    change _ = cellApp (tensorComp F H G K).hom p ≫ (linFunctor (tensorHom H K)).map
      (cellApp (tensorHom₂ η θ) p) ≫ cellApp (tensorComp F' H G' K).inv p
    rw [tensorComp_hom_app, tensorComp_inv_app]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ((congrArg (linFunctor (tensorHom H K)).map (tensorHom₂_app η θ x y)).trans
      (tensorHom_map_box H K _ _)).symm

variable (k) in
/-- The completed product as a homomorphism of bicategories. -/
noncomputable def tensor :
    TwoVect.{u, u, u + 1} k × TwoVect.{u, u, u + 1} k ⥤ᵖ
      TwoVect.{u, u, u + 1} k where
  obj X := prodObj X.1 X.2
  map f := tensorHom f.1 f.2
  map₂ η := tensorHom₂ η.1 η.2
  map₂_id _ := tensorHom₂_id
  map₂_comp η θ := tensorHom₂_comp η.1 θ.1 η.2 θ.2
  mapId X := tensorId X.1 X.2
  mapComp f g := tensorComp f.1 g.1 f.2 g.2
  map₂_whisker_left f _ _ η := tensorHom₂_whiskerLeft f.1 f.2 η.1 η.2
  map₂_whisker_right η h := tensorHom₂_whiskerRight η.1 η.2 h.1 h.2
  map₂_associator f g h :=
    EqAlong.ext dense₂
      ((eqAlong_associator _ f.1 g.1 h.1).tensorHom₂ (eqAlong_associator _ f.2 g.2 h.2))
      ((eqAlong_tensorComp _ _ _ _ _ _).comp
        (((eqAlong_tensorComp f.1 g.1 f.2 g.2 _ _).whiskerRight _).comp
          ((eqAlong_associator _ _ _ _).comp
            ((EqAlong.whiskerLeft (eqAlong_tensorComp g.1 h.1 g.2 h.2 _ _).inv).comp
              (eqAlong_tensorComp _ _ _ _ _ _).inv))))
  map₂_left_unitor f :=
    EqAlong.ext dense₂
      ((eqAlong_leftUnitor _ f.1).tensorHom₂ (eqAlong_leftUnitor _ f.2))
      ((eqAlong_tensorComp _ _ _ _ _ _).comp
        (((eqAlong_tensorId _ _).whiskerRight _).comp (eqAlong_leftUnitor _ _)))
  map₂_right_unitor f :=
    EqAlong.ext dense₂
      ((eqAlong_rightUnitor _ f.1).tensorHom₂ (eqAlong_rightUnitor _ f.2))
      ((eqAlong_tensorComp _ _ _ _ _ _).comp
        ((EqAlong.whiskerLeft (eqAlong_tensorId _ _)).comp (eqAlong_rightUnitor _ _)))


end HandleCalculus.CompletedTensor.Completed
