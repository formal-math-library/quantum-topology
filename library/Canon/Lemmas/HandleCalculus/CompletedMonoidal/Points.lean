/-
The completed product of two Cauchy complete linear categories and the calculus of cells on pure
tensors.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Cells
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.CompletedSum

/-!
# Pure tensors and the cells that are identities on them

* `Completed.prodObj C D`: the completed product of two objects of `TwoVect k`.
* `Completed.tens P Q`: the family `i ↦ P i ⊠ Q i` of pure tensors.
* `Completed.MapsTo F P Q`: the 1-cell `F` carries the family `P` to the family `Q`, as an equality
  of functors; instance search computes `Q` from `F` and `P`.
* `Completed.EqAlong P η`: the components of the 2-cell `η` along `P` are identities up to
  equalities of objects.  Two such cells agree when `P` is dense (`EqAlong.ext`).
* The instances of `EqAlong` show, by instance search, that a composite of structure cells is such
  an identity.
-/

universe v' t u

open CategoryTheory Bicategory Limits TensorCat

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k] {C D E C' D' : TwoVect.{u, u, u + 1} k}

variable (C D) in
/-- The completed product `C ⊠ D`; it is not reducible, so that iterated products stay small. -/
noncomputable def prodObj : TwoVect.{u, u, u + 1} k :=
  ⟨{ carrier := CompletedSum k (Ob C) (Ob D) }⟩

variable (C D) in
/-- The functor `(x, y) ↦ x ⊠ y`. -/
noncomputable def box : Ob C × Ob D ⥤ Ob (prodObj C D) :=
  CompletedSum.box k (Ob C) (Ob D)

variable (C D) in
/-- The functor `x ↦ y ↦ x ⊠ y`. -/
noncomputable def boxCurried : Ob C ⥤ Ob D ⥤ Ob (prodObj C D) :=
  Functor.curry.obj (box C D)

instance boxCurried_bilinear : IsBilinearCurried k (boxCurried C D) :=
  CompletedSum.boxCurried_bilinear k (Ob C) (Ob D)

section Extend

variable {T : Type t} [Category.{v'} T] [Preadditive T] [Linear k T] [HasFiniteBiproducts T]
  [IsIdempotentComplete T] (B : Ob C ⥤ Ob D ⥤ T) [IsBilinearCurried k B]

/-- The extension of a bilinear functor to `C ⊠ D`, which may take functors as values. -/
noncomputable def extend : Ob (prodObj C D) ⥤ T :=
  CompletedSum.extend (k := k) B

instance extend_additive : (extend B).Additive :=
  CompletedSum.extend_additive B

instance extend_linear : (extend B).Linear k :=
  CompletedSum.extend_linear B

/-- The extension restricts to the bilinear functor. -/
theorem box_comp_extend : box C D ⋙ extend B = Functor.uncurry.obj B :=
  CompletedSum.box_comp_extend B

/-- The extension at a pure tensor of morphisms. -/
theorem extend_map_box {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y') :
    (extend B).map ((box C D).map (Prod.mkHom f g)) = (B.map f).app y ≫ (B.obj x').map g :=
  CompletedSum.extend_map_box B f g

end Extend

/-- The extension of a trilinear functor is bilinear. -/
theorem isBilinearCurried_extend {T : Type t} [Category.{v'} T] [Preadditive T] [Linear k T]
    [HasFiniteBiproducts T] [IsIdempotentComplete T] (B : Ob C ⥤ Ob D ⥤ Ob E ⥤ T)
    [IsBilinearCurried k B] (hadd : ∀ x y, ((B.obj x).obj y).Additive)
    (hlin : ∀ x y, ((B.obj x).obj y).Linear k) : IsBilinearCurried k (extend B) :=
  isBilinearCurried_completedExtend B hadd hlin

/-- The pure tensors are dense for linear functors. -/
theorem isLinearDense_box : IsLinearDense k (box C D) :=
  CompletedSum.isLinearDense_box k

/-- The pure tensors of two dense families are dense. -/
theorem isLinearDense_prod {I : Type*} [Category.{u} I] {J : Type*} [Category.{u} J]
    {P : I ⥤ Ob C} {Q : J ⥤ Ob D} (hP : IsLinearDense k P) (hQ : IsLinearDense k Q) :
    IsLinearDense k (P.prod Q ⋙ box C D) :=
  CompletedSum.isLinearDense_prod hP hQ

/-- The 1-cell `C ⊠ D ⟶ E` of a bilinear functor. -/
noncomputable abbrev extendHom (B : Ob C ⥤ Ob D ⥤ Ob E) [IsBilinearCurried k B] :
    prodObj C D ⟶ E :=
  homMk (extend B)

variable {I : Type (u + 1)} [Category.{u} I]

/-- The pure tensors `P i ⊠ Q i`. -/
noncomputable def tens (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    I ⥤ (Ob (prodObj C D)) :=
  P.prod' Q ⋙ box C D

theorem tens_comp_extend (B : (Ob C) ⥤ (Ob D) ⥤ (Ob E)) [IsBilinearCurried k B]
    (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    tens P Q ⋙ (linFunctor (extendHom B)) = P.prod' Q ⋙ Functor.uncurry.obj B :=
  congrArg (P.prod' Q ⋙ ·) (box_comp_extend B)

/-- The functor `F` carries the family `P` to the family `Q`. -/
class MapsTo (F : C ⟶ D) (P : I ⥤ (Ob C)) (Q : outParam (I ⥤ (Ob D))) : Prop where
  /-- The equality of functors. -/
  eq : P ⋙ (linFunctor F) = Q

theorem MapsTo.obj_eq {F : C ⟶ D} {P : I ⥤ (Ob C)} {Q : I ⥤ (Ob D)} [h : MapsTo F P Q]
    (i : I) : (linFunctor F).obj (P.obj i) = Q.obj i :=
  Functor.congr_obj h.eq i

/-- Where nothing else is known a 1-cell carries a family to its composite with it. -/
instance (priority := 10) mapsToComposite (F : C ⟶ D) (P : I ⥤ (Ob C)) :
    MapsTo F P (P ⋙ (linFunctor F)) :=
  ⟨rfl⟩

instance mapsToId (P : I ⥤ (Ob C)) : MapsTo (𝟙 C) P P := ⟨rfl⟩

instance mapsToComp (F : C ⟶ D) (G : D ⟶ E) (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D))
    (R : I ⥤ (Ob E)) [h : MapsTo F P Q] [h' : MapsTo G Q R] : MapsTo (F ≫ G) P R :=
  ⟨(congrArg (· ⋙ (linFunctor G)) h.eq).trans h'.eq⟩

/-- The components of `η` along the family `P` are identities, up to equalities of objects. -/
class EqAlong (P : I ⥤ (Ob C)) {F G : C ⟶ D} (η : F ⟶ G) : Prop where
  /-- The components are identities up to equalities of objects. -/
  out : ∀ i, ∃ h : (linFunctor F).obj (P.obj i) = (linFunctor G).obj (P.obj i),
    cellApp η (P.obj i) = eqToHom h

section EqAlong

variable {P : I ⥤ (Ob C)} {F G H : C ⟶ D}

/-- Two cells with equal components along a dense family are equal. -/
theorem cell_ext (hP : IsLinearDense k P) {η θ : F ⟶ G}
    (h : ∀ i, cellApp η (P.obj i) = cellApp θ (P.obj i)) : η = θ :=
  cell_eq (hP.ext (E := Ob D) (F := linFunctor F) (G := linFunctor G) h)

/-- Two cells that are identities along a dense family are equal. -/
theorem EqAlong.ext (hP : IsLinearDense k P) {η θ : F ⟶ G} (hη : EqAlong P η)
    (hθ : EqAlong P θ) : η = θ :=
  cell_ext hP fun i => by
    obtain ⟨h, e⟩ := hη.out i
    obtain ⟨h', e'⟩ := hθ.out i
    rw [e, e']

instance eqAlong_id (P : I ⥤ (Ob C)) (F : C ⟶ D) : EqAlong P (𝟙 F) := ⟨fun _ => ⟨rfl, rfl⟩⟩

theorem EqAlong.comp {η : F ⟶ G} {θ : G ⟶ H} (hη : EqAlong P η) (hθ : EqAlong P θ) :
    EqAlong P (η ≫ θ) := ⟨fun i => by
  obtain ⟨h, e⟩ := hη.out i
  obtain ⟨h', e'⟩ := hθ.out i
  refine ⟨h.trans h', ?_⟩
  change cellApp η (P.obj i) ≫ cellApp θ (P.obj i) = _
  rw [e, e', eqToHom_trans]⟩

theorem EqAlong.inv {e : F ≅ G} (h : EqAlong P e.hom) : EqAlong P e.inv := ⟨fun i => by
  obtain ⟨h', hh⟩ := h.out i
  refine ⟨h'.symm, ?_⟩
  have h1 : cellApp e.hom (P.obj i) ≫ cellApp e.inv (P.obj i) = 𝟙 _ :=
    congrArg (fun t => cellApp t (P.obj i)) e.hom_inv_id
  rw [hh] at h1
  rw [← cancel_epi (eqToHom h'), h1, eqToHom_trans, eqToHom_refl]⟩

instance EqAlong.trans {e : F ≅ G} {e' : G ≅ H} [h : EqAlong P e.hom] [h' : EqAlong P e'.hom] :
    EqAlong P (e ≪≫ e').hom :=
  h.comp h'

theorem EqAlong.whiskerLeft {Q : I ⥤ (Ob D)} {K : C ⟶ D} [MapsTo K P Q] {F G : D ⟶ E}
    {η : F ⟶ G} (h : EqAlong Q η) : EqAlong P (K ◁ η) := ⟨fun i => by
  obtain ⟨h', e⟩ := h.out i
  have hKQ := MapsTo.obj_eq (F := K) (P := P) i
  refine ⟨(congrArg (linFunctor F).obj hKQ).trans (h'.trans (congrArg (linFunctor G).obj hKQ).symm),
      ?_⟩
  change cellApp η ((linFunctor K).obj (P.obj i)) = _
  have key : ∀ (x y : (Ob D)) (hxy : x = y) (h₀ : (linFunctor F).obj y = (linFunctor G).obj y)
      (_ : cellApp η y = eqToHom h₀), cellApp η x =
        eqToHom ((congrArg (linFunctor F).obj hxy).trans
          (h₀.trans (congrArg (linFunctor G).obj hxy).symm)) :=
    by rintro x _ rfl h₀ e₀; exact e₀
  exact key _ _ hKQ h' e⟩

theorem EqAlong.whiskerRight {η : F ⟶ G} (h : EqAlong P η) (K : D ⟶ E) :
    EqAlong P (η ▷ K) := ⟨fun i => by
  obtain ⟨h', e⟩ := h.out i
  refine ⟨congrArg (linFunctor K).obj h', ?_⟩
  change (linFunctor K).map (cellApp η (P.obj i)) = _
  rw [e, eqToHom_map]⟩

instance EqAlong.whiskerLeftIso {Q : I ⥤ (Ob D)} {K : C ⟶ D} [MapsTo K P Q] {F G : D ⟶ E}
    {e : F ≅ G} [h : EqAlong Q e.hom] : EqAlong P (Bicategory.whiskerLeftIso K e).hom :=
  h.whiskerLeft

instance EqAlong.whiskerRightIso {e : F ≅ G} [h : EqAlong P e.hom] (K : D ⟶ E) :
    EqAlong P (Bicategory.whiskerRightIso e K).hom :=
  h.whiskerRight K

instance eqAlong_associator {E' : TwoVect.{u, u, u + 1} k} (P : I ⥤ (Ob C)) (F : C ⟶ D)
    (G : D ⟶ E) (H : E ⟶ E') : EqAlong P (α_ F G H).hom := ⟨fun _ => ⟨rfl, rfl⟩⟩

instance eqAlong_associator_inv {E' : TwoVect.{u, u, u + 1} k} (P : I ⥤ (Ob C))
    (F : C ⟶ D) (G : D ⟶ E) (H : E ⟶ E') : EqAlong P (α_ F G H).inv := ⟨fun _ => ⟨rfl, rfl⟩⟩

instance eqAlong_leftUnitor (P : I ⥤ (Ob C)) (F : C ⟶ D) : EqAlong P (λ_ F).hom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

instance eqAlong_leftUnitor_inv (P : I ⥤ (Ob C)) (F : C ⟶ D) : EqAlong P (λ_ F).inv :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

instance eqAlong_rightUnitor (P : I ⥤ (Ob C)) (F : C ⟶ D) : EqAlong P (ρ_ F).hom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

instance eqAlong_rightUnitor_inv (P : I ⥤ (Ob C)) (F : C ⟶ D) : EqAlong P (ρ_ F).inv :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

instance eqAlong_refl (P : I ⥤ (Ob C)) (F : C ⟶ D) : EqAlong P (Iso.refl F).hom :=
  ⟨fun _ => ⟨rfl, rfl⟩⟩

instance {η : F ⟶ G} {θ : G ⟶ H} [hη : EqAlong P η] [hθ : EqAlong P θ] :
    EqAlong P (η ≫ θ) :=
  hη.comp hθ

instance {e : F ≅ G} [h : EqAlong P e.hom] : EqAlong P e.inv :=
  h.inv

instance {e : F ≅ G} [h : EqAlong P e.hom] : EqAlong P e.symm.hom :=
  h.inv

instance {Q : I ⥤ Ob D} {K : C ⟶ D} [MapsTo K P Q] {F G : D ⟶ E} {η : F ⟶ G}
    [h : EqAlong Q η] : EqAlong P (K ◁ η) :=
  h.whiskerLeft

instance {η : F ⟶ G} [h : EqAlong P η] (K : D ⟶ E) : EqAlong P (η ▷ K) :=
  h.whiskerRight K

end EqAlong

section Lift

variable {P : I ⥤ (Ob C)} {F G : C ⟶ D}

/-- The invertible cell between two 1-cells which carry a dense family to the same family, with
identities as components along it. -/
noncomputable def pureIso (hP : IsLinearDense k P) {Q : I ⥤ (Ob D)} (F G : C ⟶ D)
    [hF : MapsTo F P Q] [hG : MapsTo G P Q] : F ≅ G :=
  homIsoMk (hP.liftIso (E := Ob D) (F := linFunctor F) (G := linFunctor G)
    (eqToIso (hF.eq.trans hG.eq.symm)))

theorem cellApp_pureIso (hP : IsLinearDense k P) {Q : I ⥤ (Ob D)} (F G : C ⟶ D)
    [hF : MapsTo F P Q] [hG : MapsTo G P Q] (i : I) :
    ∃ h : (linFunctor F).obj (P.obj i) = (linFunctor G).obj (P.obj i),
      cellApp (pureIso hP F G).hom (P.obj i) = eqToHom h :=
  ⟨Functor.congr_obj (hF.eq.trans hG.eq.symm) i,
    (IsLinearDense.lift_app (E := Ob D) (F := linFunctor F) (G := linFunctor G) hP _ i).trans
      (eqToHom_app (hF.eq.trans hG.eq.symm) i)⟩

end Lift

end HandleCalculus.CompletedTensor.Completed
