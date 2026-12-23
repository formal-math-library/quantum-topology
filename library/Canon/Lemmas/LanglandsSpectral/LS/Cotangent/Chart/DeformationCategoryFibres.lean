import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ArrowCylinders
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategory
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibres

/-!
# The fibres of the deformations of an object

For a category `B` whose nerve is a left fibration over algebras and a map `g` of it to the points
of a prestack that is a weak equivalence on fibres, the deformations of an object `A` over a
module `V` are, by a weak equivalence, those of the point `g A` over the constant simplicial
module at `V`: the former are the relative fibre of the nerve of `B` over `K ⊕ V ⟶ K` at `A`.

## Main results

* `LanglandsSpectral.ObjectDeformation.isIso_relativeFibre`.
* `LanglandsSpectral.ObjectDeformation.isWeakEquivalence_fibrePushforward_classify`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat InfinityCat.mapOver
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

namespace LanglandsSpectral.ObjectDeformation

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k) {B : Type (u + 1)} [Category.{u} B]
  (r : B ⥤ CommAlgCat.{u} k) (A : B)

/-- The arrow of a deformation. -/
@[simps]
def arrows : ObjectDeformation K r A ⥤ Arrow B where
  obj x := Arrow.mk x.hom
  map f := Arrow.homMk f.map (𝟙 A) (f.comm.trans (Category.comp_id _).symm)

variable (V : ModuleCat.{u} K)

/-- The augmentation of the extension by a module. -/
abbrev augmentation : (squareZeroOfModule K).obj V ⟶ K :=
  (squareZeroFst K).app V

/-- The deformations over a module. -/
abbrev fibre : SSet.{u + 1} :=
  pullback (nerveMap (forget K r A)) (SSet.const (X := Δ[0]) (nerveEquiv.symm V))

/-- The arrows of the deformations over a module. -/
abbrev fibreArrows : fibre K r A V ⟶ nerve (Arrow B) :=
  pullback.fst _ _ ≫ nerveMap (arrows K r A)

variable {K r A V} (hA : r.obj A = K)

include hA in
/-- The arrow of a deformation lies over the augmentation. -/
theorem arrow_map_hom (x : ObjectDeformation K r A) :
    Arrow.mk (r.map x.hom) = Arrow.mk (augmentation K x.module) := by
  have := x.isHomLift
  exact Arrow.ext (@IsHomLift.domain_eq _ _ _ _ r _ _ _ _ ((squareZeroFst K).app x.module) x.hom
      x.isHomLift) hA
    (@IsHomLift.fac' _ _ _ _ r _ _ _ _ ((squareZeroFst K).app x.module) x.hom x.isHomLift)

/-- Maps of arrows that agree have components that agree. -/
theorem arrow_components_heq {D : Type*} [Category D] {a b a' b' : Arrow D} {f : a ⟶ b}
    {g : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq f g) :
    HEq f.left g.left ∧ HEq f.right g.right := by
  subst ha hb h
  exact ⟨HEq.rfl, HEq.rfl⟩

include hA in
/-- The arrows lie over the augmentation. -/
theorem fibreArrows_mapArrow :
    fibreArrows K r A V ≫ nerveMap r.mapArrow =
      SSet.const (nerveEquiv.symm (Arrow.mk (augmentation K V))) := by
  let Φ : ModuleCat.{u} K ⥤ Arrow (CommAlgCat.{u} k) :=
    { obj := fun W => Arrow.mk ((squareZeroFst K).app W)
      map := fun f => Arrow.homMk ((squareZeroOfModule K).map f) (𝟙 K)
        (((squareZeroFst K).naturality f).trans (congrArg _ (by simp))) }
  have e : arrows K r A ⋙ r.mapArrow = forget K r A ⋙ Φ := by
    refine CategoryTheory.Functor.hext (fun x => arrow_map_hom hA x) fun x y f => ?_
    refine arrow_hom_heq.{u + 1, u} (arrow_map_hom hA x) (arrow_map_hom hA y) ?_ ?_
    · show HEq (r.map f.map) ((squareZeroOfModule K).map f.linear)
      rw [@IsHomLift.fac' _ _ _ _ r _ _ _ _ ((squareZeroOfModule K).map f.linear) f.map f.isHomLift]
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    · show HEq (r.map (𝟙 A)) (𝟙 K)
      rw [r.map_id]
      subst hA
      rfl
  have e' : fibreArrows K r A V ≫ nerveMap r.mapArrow =
      pullback.fst (nerveMap (forget K r A)) _ ≫ nerveMap (forget K r A) ≫ nerveMap Φ := by
    rw [fibreArrows, Category.assoc]
    exact congrArg (pullback.fst _ _ ≫ ·) (congrArg nerveMap e)
  rw [e', pullback.condition_assoc]
  refine ((congrArg (pullback.snd _ _ ≫ ·) (SSet.const_comp _ _)).trans
    (SSet.comp_const _ _)).trans ?_
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The arrows end at `A`. -/
theorem fibreArrows_right :
    fibreArrows K r A V ≫ nerveMap Arrow.rightFunc = SSet.const (nerveEquiv.symm A) :=
  ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·)
    (nerveMap_const A))).trans (SSet.comp_const _ _)

variable (K r A V) in
/-- The arrows, as a family of paths. -/
abbrev fibreEdges : (Δ[1] : SSet.{u + 1}) ⊗ fibre K r A V ⟶ nerve B :=
  (β_ _ _).hom ≫ nerveArrowCylinder.{u + 1, u} (fibreArrows K r A V)

include hA in
/-- The paths lie over the augmentation. -/
theorem fibreEdges_proj :
    fibreEdges K r A V ≫ nerveMap r = fst _ _ ≫ arrowMap (augmentation K V) := by
  rw [fibreEdges, Category.assoc, nerveArrowCylinder_comp.{u + 1, u}, fibreArrows_mapArrow hA,
    nerveArrowCylinder_const.{u + 1, u}, ← Category.assoc, braiding_hom_snd]

/-- The paths end at `A`. -/
theorem lift_fibreEdges :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ fibreEdges K r A V =
      SSet.const (nerveEquiv.symm A) := by
  have h' : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (fibre K r A V)) ≫
      (β_ (Δ[1] : SSet.{u + 1}) (fibre K r A V)).hom = ι₁ := by
    ext n x <;> rfl
  rw [fibreEdges, reassoc_of% h', ι₁_nerveArrowCylinder.{u + 1, u}, fibreArrows_right]

/-- A deformation, as a point of the relative fibre of the nerve. -/
def toRelFibre :
    fibre K r A V ⟶ relFibre (arrowMap_app_one (augmentation K V)) (Over.mk (nerveMap r))
      (fibrePointOfObj r hA) :=
  relativeLift (F := Over.mk (nerveMap r)) (arrowMap_app_one (augmentation K V))
    (fibrePointOfObj r hA) (fibreEdges K r A V) (fibreEdges_proj hA) (by
      rw [lift_fibreEdges]
      exact (SSet.comp_const _ _).symm.trans
        (congrArg (stdSimplex.isTerminalObj₀.from _ ≫ ·) (fibrePointOfObj_fst r hA).symm))

/-- The paths of a point of the relative fibre. -/
theorem whiskerLeft_toRelFibre :
    ((Δ[1] : SSet.{u + 1}) ◁ (toRelFibre hA ≫ pullback.fst _ _)) ≫
        ev (arrowMap (augmentation K V)) (nerveMap r) = fibreEdges K r A V := by
  have e : toRelFibre (V := V) hA ≫ pullback.fst _ _ =
      InfinityCat.mapOver.curry (arrowMap (augmentation K V)) (Over.mk (nerveMap r)).hom
        (fibreEdges K r A V) (fibreEdges_proj hA) :=
    pullback.lift_fst _ _ _
  rw [e]
  exact whiskerLeft_curry_ev _ _ _ _

/-- **Deformations are determined by their modules and arrows.** -/
theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ ObjectDeformation K r A}
    (h₁ : F ⋙ forget K r A = G ⋙ forget K r A) (h₂ : F ⋙ arrows K r A = G ⋙ arrows K r A) :
    F = G := by
  have hobj : ∀ j, F.obj j = G.obj j := fun j => by
    have e₁ := Functor.congr_obj h₁ j
    have e₂ := Functor.congr_obj h₂ j
    change (F.obj j).module = (G.obj j).module at e₁
    change Arrow.mk (F.obj j).hom = Arrow.mk (G.obj j).hom at e₂
    generalize F.obj j = x, G.obj j = y at e₁ e₂ ⊢
    obtain ⟨M, a, h, hh⟩ := x
    obtain ⟨M', a', h', hh'⟩ := y
    obtain rfl : M = M' := e₁
    obtain rfl : a = a' := congrArg Comma.left e₂
    obtain rfl : h = h' := eq_of_heq (congr_arg_heq Comma.hom e₂)
    rfl
  refine CategoryTheory.Functor.hext hobj fun j j' f => ?_
  have hl : HEq (F.map f).linear (G.map f).linear := Functor.hcongr_hom h₁ f
  have hm : HEq (F.map f).map (G.map f).map :=
    (arrow_components_heq (Functor.congr_obj h₂ j)
      (Functor.congr_obj h₂ j') (Functor.hcongr_hom h₂ f)).1
  generalize F.map f = φ at hl hm ⊢
  generalize G.map f = ψ at hl hm ⊢
  have hx := hobj j
  have hy := hobj j'
  revert φ ψ
  rw [hx, hy]
  intro φ ψ hl hm
  exact heq_of_eq (hom_ext (eq_of_heq hl) (eq_of_heq hm))

instance mono_fibreArrows : Mono (fibreArrows K r A V) := by
  refine ⟨fun {Z} a b h => pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
  have h' := congrArg (fun φ : Z ⟶ _ => φ.app n z) h
  have c : ∀ c : Z ⟶ fibre K r A V, (c ≫ pullback.fst _ _) ≫ nerveMap (forget K r A) =
      SSet.const (nerveEquiv.symm V) := fun c => by
    rw [Category.assoc, pullback.condition]
    exact (congrArg (c ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
  exact functor_ext
    (congrArg (fun φ : Z ⟶ nerve (ModuleCat.{u} K) => φ.app n z) ((c a).trans (c b).symm)) h'

/-- **A family of arrows over the augmentation with end `A` is one of deformations.** -/
theorem exists_lift_fibreArrows {L : SSet.{u + 1}} (M : L ⟶ nerve (Arrow B))
    (hM : M ≫ nerveMap r.mapArrow = SSet.const (nerveEquiv.symm (Arrow.mk (augmentation K V))))
    (hM' : M ≫ nerveMap Arrow.rightFunc = SSet.const (nerveEquiv.symm A)) :
    ∃ l : L ⟶ fibre K r A V, l ≫ fibreArrows K r A V = M := by
  have hsimp : ∀ {n : SimplexCategoryᵒᵖ} (y : L.obj n),
      ∃ G : ComposableArrows (ObjectDeformation K r A) n.unop.len,
        G ⋙ forget K r A = (Functor.const _).obj V ∧ G ⋙ arrows K r A = M.app n y := by
    intro n y
    have h₁ : M.app n y ⋙ r.mapArrow = (Functor.const _).obj (Arrow.mk (augmentation K V)) :=
      congrArg (fun φ : L ⟶ nerve (Arrow (CommAlgCat.{u} k)) => φ.app n y) hM
    have h₂ : M.app n y ⋙ Arrow.rightFunc = (Functor.const _).obj A :=
      congrArg (fun φ : L ⟶ nerve B => φ.app n y) hM'
    generalize M.app n y = F at h₁ h₂ ⊢
    have hr : ∀ i, (F.obj i).right = A := fun i => Functor.congr_obj h₂ i
    have hl : ∀ i, r.IsHomLift (augmentation K V) ((F.obj i).hom ≫ eqToHom (hr i)) := fun i => by
      have e := Functor.congr_obj h₁ i
      have el : r.obj (F.obj i).left = (squareZeroOfModule K).obj V := congrArg Comma.left e
      have er : r.obj (F.obj i).right = K := congrArg Comma.right e
      have := IsHomLift.of_fac' r (augmentation K V) (F.obj i).hom el er
        (by simpa using (Arrow.mk_eq_mk_iff _ _).1 e |>.2.2)
      infer_instance
    let o : Fin (n.unop.len + 1) → ObjectDeformation K r A := fun i =>
      ⟨V, (F.obj i).left, (F.obj i).hom ≫ eqToHom (hr i), hl i⟩
    let m : ∀ {i j} (f : i ⟶ j), o i ⟶ o j := fun {i j} f =>
      { linear := 𝟙 V
        map := (F.map f).left
        isHomLift := by
          have hf : HEq (r.map (F.map f).left) (𝟙 ((squareZeroOfModule K).obj V)) :=
            (arrow_components_heq (Functor.congr_obj h₁ i)
              (Functor.congr_obj h₁ j) (Functor.hcongr_hom h₁ f)).1
          rw [CategoryTheory.Functor.map_id]
          refine IsHomLift.of_fac' _ _ _ (congrArg Comma.left (Functor.congr_obj h₁ i))
            (congrArg Comma.left (Functor.congr_obj h₁ j)) (eq_of_heq (hf.trans ?_))
          exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
        comm := by
          have hf : (F.map f).right = eqToHom (hr i) ≫ eqToHom (hr j).symm := by
            exact (Functor.congr_hom h₂ f).trans (congrArg (eqToHom _ ≫ ·) (Category.id_comp _))
          show (F.map f).left ≫ (F.obj j).hom ≫ eqToHom (hr j) = (F.obj i).hom ≫ eqToHom (hr i)
          rw [Arrow.w_assoc, hf]
          simp }
    let G : ComposableArrows (ObjectDeformation K r A) n.unop.len :=
      { obj := o
        map := m
        map_id := fun i => hom_ext rfl (congrArg (fun φ => φ.left) (F.map_id i))
        map_comp := fun f g =>
          hom_ext (Category.comp_id _).symm (congrArg (fun φ => φ.left) (F.map_comp f g)) }
    refine ⟨G, rfl, ?_⟩
    refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
    · exact Arrow.ext rfl (hr i).symm (Category.id_comp _).symm
    · refine arrow_hom_heq.{u + 1, u} (Arrow.ext rfl (hr i).symm (Category.id_comp _).symm)
        (Arrow.ext rfl (hr j).symm (Category.id_comp _).symm) HEq.rfl ?_
      exact (Functor.hcongr_hom h₂ f).symm
  choose G hG₁ hG₂ using @hsimp
  let l₀ : L ⟶ nerve (ObjectDeformation K r A) :=
    { app := fun n => ↾(fun y => G y)
      naturality := fun n m φ => ConcreteCategory.hom_ext _ _ fun y => by
        refine functor_ext ((hG₁ _).trans ?_) ((hG₂ _).trans ?_)
        · exact (congrArg (fun X => (SimplexCategory.toCat.map φ.unop).toFunctor ⋙ X)
            (hG₁ y)).symm
        · refine (NatTrans.naturality_apply M φ y).trans ?_
          exact (congrArg (fun X => (SimplexCategory.toCat.map φ.unop).toFunctor ⋙ X)
            (hG₂ y)).symm }
  refine ⟨pullback.lift l₀ (stdSimplex.isTerminalObj₀.from L) ?_, ?_⟩
  · refine Eq.trans ?_ (SSet.comp_const _ _).symm
    exact NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => hG₁ y)
  · rw [fibreArrows, pullback.lift_fst_assoc]
    exact NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => hG₂ y)

/-- **The deformations over a module are the relative fibre of the nerve.** -/
theorem isIso_relativeFibre : IsIso (toRelFibre (V := V) hA) := by
  let L := relFibre (arrowMap_app_one (augmentation K V)) (Over.mk (nerveMap r))
    (fibrePointOfObj r hA)
  let p : L ⟶ mapOver (arrowMap (augmentation K V)) (nerveMap r) := pullback.fst _ _
  have hp : p ≫ evalTo (nerveMap r) (arrowMap_app_one (augmentation K V)) =
      pullback.snd _ _ ≫ fibrePointOfObj r hA := pullback.condition
  let H : (Δ[1] : SSet.{u + 1}) ⊗ L ⟶ nerve B :=
    ((Δ[1] : SSet.{u + 1}) ◁ p) ≫ ev (arrowMap (augmentation K V)) (nerveMap r)
  let M : L ⟶ nerve (Arrow B) := arrowFamily.{u + 1, u} ((β_ L _).hom ≫ H)
  have hM : M ≫ nerveMap r.mapArrow =
      SSet.const (nerveEquiv.symm (Arrow.mk (augmentation K V))) := by
    refine nerveArrowCylinder_injective.{u + 1, u} ?_
    rw [← nerveArrowCylinder_comp.{u + 1, u}, arrowFamily_homotopy.{u + 1, u},
      nerveArrowCylinder_const.{u + 1, u}, Category.assoc, Category.assoc, ev_comp,
      whiskerLeft_fst_assoc, ← Category.assoc, braiding_hom_fst]
  have hM' : M ≫ nerveMap Arrow.rightFunc = SSet.const (nerveEquiv.symm A) := by
    have h' : ι₁ ≫ (β_ L (Δ[1] : SSet.{u + 1})).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 L) := by
      ext n x <;> rfl
    have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) p ≫
        ev (arrowMap (augmentation K V)) (nerveMap r) = p ≫
          evalTo (nerveMap r) (arrowMap_app_one (augmentation K V)) ≫ pullback.fst _ _ := by
      refine ((congrArg (p ≫ ·) (evalTo_fst (nerveMap r) _)).trans ?_).symm
      rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
    rw [arrowFamily_rightFunc.{u + 1, u}, reassoc_of% h', lift_whiskerLeft_assoc, Category.id_comp,
      e, reassoc_of% hp, fibrePointOfObj_fst]
    exact SSet.comp_const _ _
  obtain ⟨l, hl⟩ := exists_lift_fibreArrows M hM hM'
  have hlt : l ≫ toRelFibre hA = 𝟙 L := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans (Category.assoc _ _ _) (mapOver.hom_ext _ _ ?_)
    refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ◁ l ≫ ·) (whiskerLeft_toRelFibre hA)).trans ?_
    rw [fibreEdges, BraidedCategory.braiding_naturality_right_assoc,
      ← comp_whiskerRight_assoc, hl]
    refine (congrArg ((β_ (Δ[1] : SSet.{u + 1}) L).hom ≫ ·)
      (arrowFamily_homotopy.{u + 1, u} ((β_ L _).hom ≫ H))).trans ?_
    exact SymmetricCategory.symmetry_assoc _ _ _
  have hmono : ∀ {Z : SSet.{u + 1}} (a b : Z ⟶ fibre K r A V),
      a ≫ toRelFibre hA = b ≫ toRelFibre hA → a = b := fun {Z} a b h => by
    refine (cancel_mono (fibreArrows K r A V)).1 (nerveArrowCylinder_injective.{u + 1, u} ?_)
    refine (cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Z).hom).1 ?_
    have key : ∀ c : Z ⟶ fibre K r A V, (β_ (Δ[1] : SSet.{u + 1}) Z).hom ≫
        nerveArrowCylinder.{u + 1, u} (c ≫ fibreArrows K r A V) =
          (((Δ[1] : SSet.{u + 1}) ◁ c)) ≫ fibreEdges K r A V := fun c => by
      rw [fibreEdges, BraidedCategory.braiding_naturality_right_assoc]
      exact congrArg (_ ≫ ·) (comp_whiskerRight_assoc _ _ _ _)
    rw [key, key, ← whiskerLeft_toRelFibre hA, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h]
  exact ⟨⟨l, hmono _ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hlt).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))), hlt⟩⟩

/-- The augmentation of a constant simplicial module, from that of the module. -/
theorem arrowMap_augmentation_comp :
    arrowMap (augmentation K V) ≫ nerveMap (Functor.const SimplexCategoryᵒᵖ) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k =
      augmentationPath ((Functor.const SimplexCategoryᵒᵖ).obj V) := by
  let M := (Functor.const SimplexCategoryᵒᵖ).obj V
  have h' : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (moduleVertex M)) ≫
      (β_ (Δ[1] : SSet.{u + 1}) (nerve (SimplicialObject (ModuleCat.{u} K)))).hom =
        lift (SSet.const (moduleVertex M)) (𝟙 _) := by
    ext n x <;> rfl
  rw [augmentationPath, augmentations, MonoidalClosed.uncurry_curry, reassoc_of% h',
    ← Category.assoc, ← Category.assoc (lift _ _), arrowMap_nerveMap]
  refine congrArg (· ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k)
    (SSet.yonedaEquiv.injective ?_)
  refine ((SSet.yonedaEquiv.apply_symm_apply _).trans ?_).trans
    (component_nerveHomotopy (simplicialAugmentation K) M).symm
  have e₁ : (Functor.const SimplexCategoryᵒᵖ).obj ((squareZeroOfModule K).obj V) =
      ((Functor.whiskeringRight _ _ _).obj (squareZeroOfModule K)).obj M :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp [M]
  refine (mk₁_eq_mk₁_iff _ _).2 ⟨e₁, rfl, NatTrans.ext (funext fun n => ?_)⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {Y : Prestack k} {g : (nerve B : SSet.{u + 1}) ⟶ Y.points}
  (hg : g ≫ Y.proj = nerveMap (r ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  {σ : Y.points _⦋0⦌} (hσ : g.app (op ⦋0⦌) (nerveEquiv.symm A) = σ)

include hA hg hσ in
/-- The point of `A` lies over `K`. -/
theorem proj_app_point : Y.proj.app _ σ = pointVertex K := by
  subst hσ hA
  exact (congrArg (fun φ : (nerve B : SSet.{u + 1}) ⟶ animatedAlgebras k =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm A)) hg).trans
      (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))

/-- **The deformations of an object are those of its point**, over the constant simplicial
modules. -/
theorem isWeakEquivalence_fibrePushforward_classify
    (hr : SSet.leftFibrations (nerveMap r))
    (hfib : ∀ c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
      HigherCat.IsWeakEquivalence (fibrePushforward (P := Over.mk (nerveMap r)) (F := Y.obj)
        (w := nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k) g hg rfl
        (a := c)))
    (a : (nerve (ModuleCat.{u} K) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibrePushforward (P := Over.mk (nerveMap (forget K r A)))
      (F := deformationsOver K Y σ)
      (w := nerveMap (Functor.const SimplexCategoryᵒᵖ : ModuleCat.{u} K ⥤ _))
      (classify K r A hg hσ hA) (classify_comp K r A hg hσ hA) rfl (a := a)) := by
  obtain ⟨V, rfl⟩ := nerveEquiv.symm.surjective a
  let M := (Functor.const SimplexCategoryᵒᵖ).obj V
  have hY := proj_app_point hA hg hσ
  let w := nerveMap (Functor.const SimplexCategoryᵒᵖ : CommAlgCat.{u} k ⥤ _) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k
  have hb : w.app (op ⦋0⦌) (nerveEquiv.symm K) = pointVertex K := rfl
  have hx : fibrePointOfObj r hA ≫
      fibrePushforward (P := Over.mk (nerveMap r)) (F := Y.obj) (w := w) g hg hb =
        deformationPoint hY := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ((Category.assoc _ _ _).trans (congrArg (fibrePointOfObj r hA ≫ ·)
      (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (deformationPoint_fst hY).symm)
    rw [← Category.assoc]
    refine (congrArg (· ≫ g) (fibrePointOfObj_fst r hA)).trans ?_
    exact (SSet.const_comp _ _).trans (congrArg SSet.const hσ)
  let m := relativeMap (P := Over.mk (nerveMap r)) (F := Y.obj) (w := w)
    (arrowMap_app_one (augmentation K V)) (augmentationPath_one M) (fibrePointOfObj r hA) g hg
    arrowMap_augmentation_comp hb
  let c := (pullback.congrHom (f₁ := evalTo Y.obj.hom (augmentationPath_one M)) rfl hx).hom
  have hm : HigherCat.IsWeakEquivalence m :=
    isWeakEquivalence_relativeMap _ _ _ _ _ _ hb hr Y.property hfib
  have := isIso_relativeFibre (V := V) hA
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (deformationFibreHom M hY)) ?_
  have key : fibrePushforward (P := Over.mk (nerveMap (forget K r A)))
      (F := deformationsOver K Y σ)
      (w := nerveMap (Functor.const SimplexCategoryᵒᵖ : ModuleCat.{u} K ⥤ _))
      (classify K r A hg hσ hA) (classify_comp K r A hg hσ hA) rfl (a := nerveEquiv.symm V) ≫
        deformationFibreHom M hY = toRelFibre hA ≫ m ≫ c := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine mapOver.hom_ext _ _ ?_
    let F := fibrePushforward (P := Over.mk (nerveMap (forget K r A)))
      (F := deformationsOver K Y σ)
      (w := nerveMap (Functor.const SimplexCategoryᵒᵖ : ModuleCat.{u} K ⥤ _))
      (classify K r A hg hσ hA) (classify_comp K r A hg hσ hA) rfl (a := nerveEquiv.symm V)
    have hF : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ classify K r A hg hσ hA :=
      pullback.lift_fst _ _ _
    have eL : ((Δ[1] : SSet.{u + 1}) ◁ ((F ≫ deformationFibreHom M hY) ≫ pullback.fst _ _)) ≫
        ev (augmentationPath M) Y.obj.hom = fibreEdges K r A V ≫ g := by
      refine (congrArg (fun φ => ((Δ[1] : SSet.{u + 1}) ◁ φ) ≫ ev (augmentationPath M) Y.obj.hom)
        ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) (deformationFibreHom_fst M hY)))).trans ?_
      refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).trans
        ((congrArg (_ ≫ ·) (whiskerLeft_curry_ev _ _ _ _)).trans ?_)
      rw [deformationEdges]
      refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_
      have h₁ : F ≫ pullback.fst _ _ ≫ (deformations K Y σ).ι ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ classifyEdges K r A g := by
        rw [reassoc_of% hF]
        exact congrArg (pullback.fst _ _ ≫ ·) (classify_fst K r A hg hσ hA)
      refine (congrArg MonoidalClosed.uncurry h₁).trans ?_
      rw [classifyEdges, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry,
        BraidedCategory.braiding_naturality_right_assoc, fibreEdges, Category.assoc]
      refine congrArg ((β_ _ _).hom ≫ ·) ?_
      refine Eq.trans ?_ ((congrArg (· ≫ g) (congrArg
        (· ≫ InfinityCat.nerveHomotopy.{u, u + 1} (Arrow.leftToRight (C := B)))
        (comp_whiskerRight _ _ _))).trans ((Category.assoc _ _ _).trans
          (Category.assoc _ _ _))).symm
      refine congrArg (pullback.fst _ _ ▷ _ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _))
      exact congrArg (· ≫ g)
        (nerveMap_whiskerRight_nerveHomotopy (arrows K r A) Arrow.leftToRight).symm
    have hc : (toRelFibre (V := V) hA ≫ m ≫ c) ≫ pullback.fst _ _ =
        (toRelFibre hA ≫ pullback.fst _ _) ≫
          pushforward (P := Over.mk (nerveMap r)) (F := Y.obj) (w := w) g hg
            arrowMap_augmentation_comp := by
      simp only [m, c, Category.assoc, pullback.congrHom_hom, pullback.map, pullback.lift_fst,
        Category.comp_id]
    refine eL.trans ((congrArg (fun φ => ((Δ[1] : SSet.{u + 1}) ◁ φ) ≫
      ev (augmentationPath M) Y.obj.hom) hc).trans ?_).symm
    refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (whiskerLeft_pushforward_ev _ _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (whiskerLeft_toRelFibre hA))
  rw [key]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (hm.comp (HigherCat.isWeakEquivalence_of_isIso c))

end LanglandsSpectral.ObjectDeformation

end
