/-
The reassociation functors of triple completed products.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Tensor

/-!
# Reassociation of triple completed products

`Completed.assocHom` sends `(x ⊠ y) ⊠ z` to `x ⊠ (y ⊠ z)` and `Completed.assocInvHom` sends it back.
Both are extensions of trilinear functors, so these are equalities of functors on pure tensors.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k]
  (C D E : TwoVect.{u, u, u + 1} k)

/-- The trilinear functor `(x, y, z) ↦ x ⊠ (y ⊠ z)`. -/
noncomputable abbrev assocTrilin :
    (Ob C) ⥤ (Ob D) ⥤ (Ob E) ⥤ (Ob (prodObj C (prodObj D E))) :=
  boxCurried C (prodObj D E) ⋙
    Functor.whiskeringRight (Ob E) (Ob (prodObj D E)) (Ob (prodObj C (prodObj D E))) ⋙
      (Functor.whiskeringLeft (Ob D) ((Ob E) ⥤ (Ob (prodObj D E))) _).obj
        (boxCurried D E)

/-- The trilinear functor `(y, z, x) ↦ (x ⊠ y) ⊠ z`. -/
noncomputable abbrev assocInvTrilin :
    (Ob D) ⥤ (Ob E) ⥤ (Ob C) ⥤ (Ob (prodObj (prodObj C D) E)) :=
  (boxCurried C D).flip ⋙
    Functor.whiskeringLeft (Ob C) (Ob (prodObj C D)) (Ob (prodObj (prodObj C D) E)) ⋙
      (Functor.whiskeringLeft (Ob E) ((Ob (prodObj C D)) ⥤ _) _).obj
        (boxCurried (prodObj C D) E).flip

instance assocTrilin_bilinear : IsBilinearCurried k (assocTrilin C D E) where
  add_left f f' y := by
    refine NatTrans.ext (funext fun z => ?_)
    exact IsBilinearCurried.add_left (k := k)
      (B := boxCurried C (prodObj D E)) f f' _
  smul_left a f y := by
    refine NatTrans.ext (funext fun z => ?_)
    exact IsBilinearCurried.smul_left (k := k)
      (B := boxCurried C (prodObj D E)) a f _
  add_right x y y' g g' := by
    refine NatTrans.ext (funext fun z => ?_)
    exact (congrArg ((boxCurried C (prodObj D E)).obj x).map
      (IsBilinearCurried.add_left (k := k) (B := boxCurried D E) g g' z)).trans
      (IsBilinearCurried.add_right (k := k) (B := boxCurried C _) x _ _)
  smul_right x y y' a g := by
    refine NatTrans.ext (funext fun z => ?_)
    exact (congrArg ((boxCurried C (prodObj D E)).obj x).map
      (IsBilinearCurried.smul_left (k := k) (B := boxCurried D E) a g z)).trans
      (IsBilinearCurried.smul_right (k := k) (B := boxCurried C _) x a _)

instance assocInvTrilin_bilinear : IsBilinearCurried k (assocInvTrilin C D E) where
  add_left g g' z := by
    refine NatTrans.ext (funext fun x => ?_)
    exact (congrArg ((boxCurried (prodObj C D) E).flip.obj z).map
      (IsBilinearCurried.add_right (k := k) (B := boxCurried C D) x g g')).trans
      (IsBilinearCurried.add_left (k := k) (B := boxCurried _ E) _ _ z)
  smul_left a g z := by
    refine NatTrans.ext (funext fun x => ?_)
    exact (congrArg ((boxCurried (prodObj C D) E).flip.obj z).map
      (IsBilinearCurried.smul_right (k := k) (B := boxCurried C D) x a g)).trans
      (IsBilinearCurried.smul_left (k := k) (B := boxCurried _ E) a _ z)
  add_right y z z' h h' := by
    refine NatTrans.ext (funext fun x => ?_)
    exact IsBilinearCurried.add_right (k := k)
      (B := boxCurried (prodObj C D) E) _ h h'
  smul_right y z z' a h := by
    refine NatTrans.ext (funext fun x => ?_)
    exact IsBilinearCurried.smul_right (k := k)
      (B := boxCurried (prodObj C D) E) _ a h

/-- The extension in the first two variables of `(x, y, z) ↦ x ⊠ (y ⊠ z)`. -/
noncomputable abbrev assocBilin :
    (Ob (prodObj C D)) ⥤ (Ob E) ⥤ (Ob (prodObj C (prodObj D E))) :=
  extend (assocTrilin C D E)

/-- The extension in `y` and `z` of `(y, z, x) ↦ (x ⊠ y) ⊠ z`. -/
noncomputable abbrev assocInvBilin :
    (Ob (prodObj D E)) ⥤ (Ob C) ⥤ (Ob (prodObj (prodObj C D) E)) :=
  extend (assocInvTrilin C D E)

instance assocBilin_bilinear : IsBilinearCurried k (assocBilin C D E) :=
  isBilinearCurried_extend _
    (fun x y => ⟨fun {_ _ g g'} => (congrArg
      ((boxCurried C (prodObj D E)).obj x).map
        (IsBilinearCurried.add_right (k := k) (B := boxCurried D E)
          y g g')).trans
      (IsBilinearCurried.add_right (k := k)
        (B := boxCurried C (prodObj D E)) x _ _)⟩)
    (fun x y => ⟨fun g a => (congrArg
      ((boxCurried C (prodObj D E)).obj x).map
        (IsBilinearCurried.smul_right (k := k) (B := boxCurried D E)
          y a g)).trans
      (IsBilinearCurried.smul_right (k := k)
        (B := boxCurried C (prodObj D E)) x a _)⟩)

instance assocInvBilin_bilinear : IsBilinearCurried k (assocInvBilin C D E) :=
  isBilinearCurried_extend _
    (fun y z => ⟨fun {_ _ f f'} => (congrArg
      ((boxCurried (prodObj C D) E).flip.obj z).map
        (IsBilinearCurried.add_left (k := k) (B := boxCurried C D)
          f f' y)).trans
      (IsBilinearCurried.add_left (k := k)
        (B := boxCurried (prodObj C D) E) _ _ z)⟩)
    (fun y z => ⟨fun f a => (congrArg
      ((boxCurried (prodObj C D) E).flip.obj z).map
        (IsBilinearCurried.smul_left (k := k) (B := boxCurried C D)
          a f y)).trans
      (IsBilinearCurried.smul_left (k := k)
        (B := boxCurried (prodObj C D) E) a _ z)⟩)

/-- The reassociation `(C ⊠ D) ⊠ E ⟶ C ⊠ (D ⊠ E)`. -/
noncomputable def assocHom : prodObj (prodObj C D) E ⟶ prodObj C (prodObj D E) :=
  extendHom (assocBilin C D E)

/-- The reassociation `C ⊠ (D ⊠ E) ⟶ (C ⊠ D) ⊠ E`. -/
noncomputable def assocInvHom : prodObj C (prodObj D E) ⟶ prodObj (prodObj C D) E :=
  extendHom (assocInvBilin C D E).flip

variable {C D E} {x x' : Ob C} {y y' : Ob D} {z z' : Ob E}

/-- The reassociation of a pure tensor of three morphisms. -/
theorem assocHom_map_box (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (linFunctor (assocHom C D E)).map ((box (prodObj C D) E).map
        (Prod.mkHom ((box C D).map (Prod.mkHom f g)) h)) =
      (box C (prodObj D E)).map
        (Prod.mkHom f ((box D E).map (Prod.mkHom g h))) := by
  refine (extend_map_box (assocBilin C D E) _ h).trans ?_
  have e := congrArg (fun t => NatTrans.app t z)
    (extend_map_box (assocTrilin C D E) f g)
  refine (congrArg (· ≫ _) e).trans ?_
  change ((box C (prodObj D E)).map (Prod.mkHom f (𝟙 _)) ≫
      (box C (prodObj D E)).map
        (Prod.mkHom (𝟙 _) ((box D E).map (Prod.mkHom g (𝟙 z))))) ≫
    (box C (prodObj D E)).map
      (Prod.mkHom (𝟙 _) ((box D E).map (Prod.mkHom (𝟙 y') h))) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (Prod.ext ((Category.comp_id _).trans (Category.comp_id _))
    ((congrArg (· ≫ _) (Category.id_comp _)).trans
      (((box D E).map_comp (g ×ₘ 𝟙 z) (𝟙 y' ×ₘ h)).symm.trans
        (congrArg _ (Prod.ext (Category.comp_id g) (Category.id_comp h))))))

/-- The inverse reassociation of a pure tensor of three morphisms. -/
theorem assocInvHom_map_box (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (linFunctor (assocInvHom C D E)).map ((box C (prodObj D E)).map
        (Prod.mkHom f ((box D E).map (Prod.mkHom g h)))) =
      (box (prodObj C D) E).map
        (Prod.mkHom ((box C D).map (Prod.mkHom f g)) h) := by
  refine (extend_map_box (assocInvBilin C D E).flip f _).trans ?_
  have e := congrArg (fun t => NatTrans.app t x')
    (extend_map_box (assocInvTrilin C D E) g h)
  refine (congrArg (_ ≫ ·) e).trans ?_
  change (box (prodObj C D) E).map
      (Prod.mkHom ((box C D).map (Prod.mkHom f (𝟙 y))) (𝟙 z)) ≫
    (box (prodObj C D) E).map
        (Prod.mkHom ((box C D).map (Prod.mkHom (𝟙 x') g)) (𝟙 z)) ≫
      (box (prodObj C D) E).map (Prod.mkHom (𝟙 _) h) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (Prod.ext
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (((box C D).map_comp (f ×ₘ 𝟙 y) (𝟙 x' ×ₘ g)).symm.trans
        (congrArg _ (Prod.ext (Category.comp_id f) (Category.id_comp g)))))
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.id_comp _)))

variable {I : Type (u + 1)} [Category.{u} I]

instance mapsToAssocHom (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) (R : I ⥤ (Ob E)) :
    MapsTo (assocHom C D E) (tens (tens P Q) R) (tens P (tens Q R)) :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (assocHom_map_box (P.map f) (Q.map f) (R.map f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

instance mapsToAssocInvHom (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) (R : I ⥤ (Ob E)) :
    MapsTo (assocInvHom C D E) (tens P (tens Q R)) (tens (tens P Q) R) :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (assocInvHom_map_box (P.map f) (Q.map f) (R.map f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

variable (C D E) in
/-- All pure tensors `(x ⊠ y) ⊠ z`. -/
noncomputable abbrev pure₃ :
    ((Ob C) × (Ob D)) × (Ob E) ⥤ (Ob (prodObj (prodObj C D) E)) :=
  tens (tens (CategoryTheory.Prod.fst ((Ob C) × (Ob D)) (Ob E) ⋙
        CategoryTheory.Prod.fst (Ob C) (Ob D))
      (CategoryTheory.Prod.fst ((Ob C) × (Ob D)) (Ob E) ⋙
        CategoryTheory.Prod.snd (Ob C) (Ob D)))
    (CategoryTheory.Prod.snd ((Ob C) × (Ob D)) (Ob E))

variable (C D E) in
/-- All pure tensors `x ⊠ (y ⊠ z)`. -/
noncomputable abbrev pure₃' :
    (Ob C) × (Ob D) × (Ob E) ⥤ (Ob (prodObj C (prodObj D E))) :=
  tens (CategoryTheory.Prod.fst (Ob C) ((Ob D) × (Ob E)))
    (tens (CategoryTheory.Prod.snd (Ob C) ((Ob D) × (Ob E)) ⋙
        CategoryTheory.Prod.fst (Ob D) (Ob E))
      (CategoryTheory.Prod.snd (Ob C) ((Ob D) × (Ob E)) ⋙
        CategoryTheory.Prod.snd (Ob D) (Ob E)))

/-- The triple pure tensors are dense. -/
theorem dense₃ : IsLinearDense k (pure₃ C D E) :=
  isLinearDense_prod (C := (prodObj C D)) (D := E)
    (dense₂ (C := C) (D := D)) IsLinearDense.id

/-- The triple pure tensors with the other bracketing are dense. -/
theorem dense₃' : IsLinearDense k (pure₃' C D E) :=
  isLinearDense_prod (C := C) (D := (prodObj D E))
    IsLinearDense.id (dense₂ (C := D) (D := E))

variable {C' D' E' : TwoVect.{u, u, u + 1} k}

/-- The naturality cell of the reassociation. -/
noncomputable def assocNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') :
    tensorHom (tensorHom F G) K ≫ assocHom C' D' E' ≅
      assocHom C D E ≫ tensorHom F (tensorHom G K) :=
  pureIso dense₃ _ _

/-- The naturality cell of the inverse reassociation. -/
noncomputable def assocInvNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') :
    tensorHom F (tensorHom G K) ≫ assocInvHom C' D' E' ≅
      assocInvHom C D E ≫ tensorHom (tensorHom F G) K :=
  pureIso dense₃' _ _

instance eqAlong_assocNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (P : I ⥤ (Ob C))
    (Q : I ⥤ (Ob D)) (R : I ⥤ (Ob E)) :
    EqAlong (tens (tens P Q) R) (assocNatIso F G K).hom := ⟨fun i =>
  cellApp_pureIso dense₃ _ _ ((P.obj i, Q.obj i), R.obj i)⟩

instance eqAlong_assocInvNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (P : I ⥤ (Ob C))
    (Q : I ⥤ (Ob D)) (R : I ⥤ (Ob E)) :
    EqAlong (tens P (tens Q R)) (assocInvNatIso F G K).hom := ⟨fun i =>
  cellApp_pureIso dense₃' _ _ (P.obj i, Q.obj i, R.obj i)⟩

theorem assocNatIso_app (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (x : Ob C) (y : Ob D) (z : Ob E) :
    cellApp (assocNatIso F G K).hom ((box (prodObj C D) E).obj
      ((box C D).obj (x, y), z)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := cellApp_pureIso (dense₃ (C := C) (D := D) (E := E))
    (tensorHom (tensorHom F G) K ≫ assocHom C' D' E')
    (assocHom C D E ≫ tensorHom F (tensorHom G K)) ((x, y), z)
  exact e

theorem assocInvNatIso_app (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (x : Ob C) (y : Ob D) (z : Ob E) :
    cellApp (assocInvNatIso F G K).hom ((box C (prodObj D E)).obj
      (x, (box D E).obj (y, z))) = 𝟙 _ := by
  obtain ⟨_, e⟩ := cellApp_pureIso (dense₃' (C := C) (D := D) (E := E))
    (tensorHom F (tensorHom G K) ≫ assocInvHom C' D' E')
    (assocInvHom C D E ≫ tensorHom (tensorHom F G) K) (x, y, z)
  exact e

variable {F F' : C ⟶ C'} {G G' : D ⟶ D'} {K K' : E ⟶ E'}

/-- The reassociation commutes with the tensor of three 2-cells. -/
theorem assocNatIso_naturality (η : F ⟶ F') (θ : G ⟶ G') (κ : K ⟶ K') :
    tensorHom₂ (tensorHom₂ η θ) κ ▷ assocHom C' D' E' ≫ (assocNatIso F' G' K').hom =
      (assocNatIso F G K).hom ≫ assocHom C D E ◁ tensorHom₂ η (tensorHom₂ θ κ) := by
  refine cell_ext dense₃ fun i => ?_
  obtain ⟨⟨x, y⟩, z⟩ := i
  let p := (box (prodObj C D) E).obj ((box C D).obj (x, y), z)
  change (linFunctor (assocHom C' D' E')).map (cellApp (tensorHom₂ (tensorHom₂ η θ) κ) p) ≫
      cellApp (assocNatIso F' G' K').hom p =
    cellApp (assocNatIso F G K).hom p ≫
      cellApp (tensorHom₂ η (tensorHom₂ θ κ)) ((linFunctor (assocHom C D E)).obj p)
  rw [assocNatIso_app, assocNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have hL : cellApp (tensorHom₂ (tensorHom₂ η θ) κ) p =
      (box (prodObj C' D') E').map (Prod.mkHom ((box C' D').map
        (Prod.mkHom (cellApp η x) (cellApp θ y))) (cellApp κ z)) :=
    (tensorHom₂_app _ κ _ z).trans
      (congrArg (fun t => (box (prodObj C' D') E').map
        (Prod.mkHom t (cellApp κ z))) (tensorHom₂_app η θ x y))
  have hR := (tensorHom₂_app η (tensorHom₂ θ κ) x ((box D E).obj (y, z))).trans
    (congrArg (fun t => (box C' (prodObj D' E')).map
      (Prod.mkHom (cellApp η x) t)) (tensorHom₂_app θ κ y z))
  exact (congrArg (linFunctor (assocHom C' D' E')).map hL).trans
    ((assocHom_map_box _ _ _).trans hR.symm)

/-- The inverse reassociation commutes with the tensor of three 2-cells. -/
theorem assocInvNatIso_naturality (η : F ⟶ F') (θ : G ⟶ G') (κ : K ⟶ K') :
    tensorHom₂ η (tensorHom₂ θ κ) ▷ assocInvHom C' D' E' ≫ (assocInvNatIso F' G' K').hom =
      (assocInvNatIso F G K).hom ≫ assocInvHom C D E ◁ tensorHom₂ (tensorHom₂ η θ) κ := by
  refine cell_ext dense₃' fun i => ?_
  obtain ⟨x, y, z⟩ := i
  let p := (box C (prodObj D E)).obj (x, (box D E).obj (y, z))
  change (linFunctor (assocInvHom C' D' E')).map (cellApp (tensorHom₂ η (tensorHom₂ θ κ)) p) ≫
      cellApp (assocInvNatIso F' G' K').hom p =
    cellApp (assocInvNatIso F G K).hom p ≫
      cellApp (tensorHom₂ (tensorHom₂ η θ) κ) ((linFunctor (assocInvHom C D E)).obj p)
  rw [assocInvNatIso_app, assocInvNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have hL : cellApp (tensorHom₂ η (tensorHom₂ θ κ)) p =
      (box C' (prodObj D' E')).map (Prod.mkHom (cellApp η x)
        ((box D' E').map (Prod.mkHom (cellApp θ y) (cellApp κ z)))) :=
    (tensorHom₂_app η _ x _).trans
      (congrArg (fun t => (box C' (prodObj D' E')).map
        (Prod.mkHom (cellApp η x) t)) (tensorHom₂_app θ κ y z))
  have hR := (tensorHom₂_app (tensorHom₂ η θ) κ ((box C D).obj (x, y)) z).trans
    (congrArg (fun t => (box (prodObj C' D') E').map
      (Prod.mkHom t (cellApp κ z))) (tensorHom₂_app η θ x y))
  exact (congrArg (linFunctor (assocInvHom C' D' E')).map hL).trans
    ((assocInvHom_map_box _ _ _).trans hR.symm)


end HandleCalculus.CompletedTensor.Completed
