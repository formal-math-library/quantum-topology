import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# The collage of a simplicial presheaf on a category

For a category `E` and a simplicial presheaf `M` on it, the collage of `M` is the simplicial
category with the objects of `E` and one more object, the tip: the maps between objects of `E` are
those of `E`, the maps from `e` to the tip are the simplices of `M e`, the tip has only its
identity and no maps back.  A simplicial functor out of it is a functor on `E` with a natural
family of maps from `M` to the maps into a fixed object, so simplices of its coherent nerve that
end at the tip are homotopy coherent cones with coefficients in `M`.

## Main definitions

* `CoherentNerve.Collage M`, with its simplicial category structure.
* `CoherentNerve.Collage.desc`: the simplicial functor out of a collage.
-/

universe v u u'

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory

namespace CoherentNerve

variable {E : Type u} [Category.{v} E]

/-- The objects of the collage of a simplicial presheaf: those of the category and the tip. -/
inductive Collage (M : Eᵒᵖ ⥤ SSet.{v}) : Type u
  /-- An object of the category. -/
  | base (e : E)
  /-- The tip. -/
  | tip

namespace Collage

variable {M : Eᵒᵖ ⥤ SSet.{v}}

variable (M) in
/-- The mapping objects of the collage. -/
def homObj : Collage M → Collage M → SSet.{v}
  | base a, base b => (Functor.const _).obj (a ⟶ b)
  | base a, tip => M.obj (op a)
  | tip, base _ => (Functor.const _).obj PEmpty.{v + 1}
  | tip, tip => (Functor.const _).obj PUnit.{v + 1}

/-- The identity simplex of an object in a given dimension. -/
def idApp : ∀ (X : Collage M) (d : SimplexCategoryᵒᵖ), (homObj M X X).obj d
  | base a, _ => 𝟙 a
  | tip, _ => PUnit.unit

/-- The composition of simplices of the mapping objects. -/
def compApp : ∀ {X Y Z : Collage M} {d : SimplexCategoryᵒᵖ},
    (homObj M X Y).obj d → (homObj M Y Z).obj d → (homObj M X Z).obj d
  | base _, base _, base _, _, f, g => f ≫ g
  | base _, base _, tip, d, f, m => (M.map f.op).app d m
  | base _, tip, base _, _, _, e => PEmpty.elim e
  | base _, tip, tip, _, m, _ => m
  | tip, base _, _, _, e, _ => PEmpty.elim e
  | tip, tip, base _, _, _, e => PEmpty.elim e
  | tip, tip, tip, _, _, _ => PUnit.unit

theorem idApp_compApp : ∀ {X Y : Collage M} {d : SimplexCategoryᵒᵖ} (f : (homObj M X Y).obj d),
    compApp (idApp X d) f = f
  | base _, base _, _, f => Category.id_comp f
  | base a, tip, d, m => by
    show (M.map (𝟙 a).op).app d m = m
    rw [op_id, M.map_id]
    rfl
  | tip, base _, _, e => PEmpty.elim e
  | tip, tip, _, _ => rfl

theorem compApp_idApp : ∀ {X Y : Collage M} {d : SimplexCategoryᵒᵖ} (f : (homObj M X Y).obj d),
    compApp f (idApp Y d) = f
  | base _, base _, _, f => Category.comp_id f
  | base _, tip, _, _ => rfl
  | tip, base _, _, e => PEmpty.elim e
  | tip, tip, _, _ => rfl

theorem compApp_assoc : ∀ {X Y Z W : Collage M} {d : SimplexCategoryᵒᵖ}
    (f : (homObj M X Y).obj d) (g : (homObj M Y Z).obj d) (h : (homObj M Z W).obj d),
    compApp (compApp f g) h = compApp f (compApp g h)
  | base _, base _, base _, base _, _, f, g, h => Category.assoc f g h
  | base a, base b, base c, tip, d, f, g, h => by
    show (M.map ((show a ⟶ b from f) ≫ (show b ⟶ c from g)).op).app d h =
      (M.map (show a ⟶ b from f).op).app d ((M.map (show b ⟶ c from g).op).app d h)
    rw [op_comp, M.map_comp]
    rfl
  | base _, base _, tip, base _, _, _, _, e => PEmpty.elim e
  | base _, base _, tip, tip, _, _, _, _ => rfl
  | base _, tip, base _, _, _, _, e, _ => PEmpty.elim e
  | base _, tip, tip, base _, _, _, _, e => PEmpty.elim e
  | base _, tip, tip, tip, _, _, _, _ => rfl
  | tip, base _, _, _, _, e, _, _ => PEmpty.elim e
  | tip, tip, base _, _, _, _, e, _ => PEmpty.elim e
  | tip, tip, tip, base _, _, _, _, e => PEmpty.elim e
  | tip, tip, tip, tip, _, _, _, _ => rfl

theorem idApp_map : ∀ (X : Collage M) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d'),
    (homObj M X X).map θ (idApp X d) = idApp X d'
  | base _, _, _, _ => rfl
  | tip, _, _, _ => rfl

theorem compApp_map : ∀ {X Y Z : Collage M} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (f : (homObj M X Y).obj d) (g : (homObj M Y Z).obj d),
    (homObj M X Z).map θ (compApp f g) =
      compApp ((homObj M X Y).map θ f) ((homObj M Y Z).map θ g)
  | base _, base _, base _, _, _, _, _, _ => rfl
  | base a, base b, tip, _, _, θ, f, m =>
    (NatTrans.naturality_apply (M.map (show a ⟶ b from f).op) θ m).symm
  | base _, tip, base _, _, _, _, _, e => PEmpty.elim e
  | base _, tip, tip, _, _, _, _, _ => rfl
  | tip, base _, _, _, _, _, e, _ => PEmpty.elim e
  | tip, tip, base _, _, _, _, _, e => PEmpty.elim e
  | tip, tip, tip, _, _, _, _, _ => rfl

/-- The category underlying the collage. -/
instance category : Category.{v} (Collage M) where
  Hom X Y := (homObj M X Y) _⦋0⦌
  id X := idApp X _
  comp f g := compApp f g
  id_comp f := idApp_compApp f
  comp_id f := compApp_idApp f
  assoc f g h := compApp_assoc f g h

/-- The collage as a simplicial category. -/
noncomputable instance simplicialCategory : SimplicialCategory (Collage M) where
  Hom X Y := homObj M X Y
  id X := (SSet.unitHomEquiv _).symm (idApp X _)
  comp X Y Z :=
    { app := fun _ => ↾fun p => compApp p.1 p.2
      naturality := fun _ _ θ => by
        ext ⟨f, g⟩
        exact (compApp_map θ f g).symm }
  id_comp X Y := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f => ?_)
    exact (congrArg (compApp · f) (idApp_map X _)).trans (idApp_compApp f)
  comp_id X Y := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f => ?_)
    exact (congrArg (compApp f) (idApp_map Y _)).trans (compApp_idApp f)
  assoc X Y Z W := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact compApp_assoc p.1 p.2.1 p.2.2
  homEquiv {X Y} := (SSet.unitHomEquiv (homObj M X Y)).symm
  homEquiv_id _ := rfl
  homEquiv_comp {X Y Z} f g := by
    apply (SSet.unitHomEquiv _).injective
    refine (SSet.unitHomEquiv (homObj M X Z)).apply_symm_apply _ |>.trans ?_
    exact congrArg₂ compApp ((SSet.unitHomEquiv (homObj M X Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (homObj M Y Z)).apply_symm_apply g).symm

section desc

variable {C : Type u'} [Category.{v} C] [SimplicialCategory C] (F : E ⥤ C) (x : C)
  (α : ∀ a : E, M.obj (op a) ⟶ sHom (F.obj a) x)

/-- The value on objects of a simplicial functor out of a collage. -/
def descObj : Collage M → C
  | base a => F.obj a
  | tip => x

/-- The value on simplices of a simplicial functor out of a collage. -/
noncomputable def descApp : ∀ {X Y : Collage M} (d : SimplexCategoryᵒᵖ),
    (homObj M X Y).obj d → (sHom (descObj F x X) (descObj F x Y)).obj d
  | base _, base _, d, f => constSimplex (F.map f) d
  | base a, tip, d, m => (α a).app d m
  | tip, base _, _, e => PEmpty.elim e
  | tip, tip, d, _ => constSimplex (𝟙 x) d

theorem descApp_map : ∀ {X Y : Collage M} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (f : (homObj M X Y).obj d),
    (sHom _ _).map θ (descApp F x α d f) = descApp F x α d' ((homObj M X Y).map θ f)
  | base _, base _, _, _, θ, f => map_constSimplex (F.map f) θ
  | base a, tip, _, _, θ, m => (NatTrans.naturality_apply (α a) θ m).symm
  | tip, base _, _, _, _, e => PEmpty.elim e
  | tip, tip, _, _, θ, _ => map_constSimplex (𝟙 x) θ

variable (hα : ∀ {a b : E} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ) (m : (M.obj (op b)).obj d),
  (α a).app d ((M.map f.op).app d m) =
    (sHomComp _ _ _).app d (constSimplex (F.map f) d, (α b).app d m))

include hα in
theorem descApp_compApp : ∀ {X Y Z : Collage M} {d : SimplexCategoryᵒᵖ}
    (f : (homObj M X Y).obj d) (g : (homObj M Y Z).obj d),
    descApp F x α d (compApp f g) =
      (sHomComp _ _ _).app d (descApp F x α d f, descApp F x α d g)
  | base _, base _, base _, d, f, g => by
    refine Eq.trans ?_ (sHomComp_constSimplex (F.map f) (F.map g) d).symm
    exact congrArg (constSimplex · d) (F.map_comp f g)
  | base _, base _, tip, d, f, m => hα f d m
  | base _, tip, base _, _, _, e => PEmpty.elim e
  | base a, tip, tip, d, m, _ => by
    show (α a).app d m = (sHomComp _ _ _).app d ((α a).app d m, constSimplex (𝟙 x) d)
    rw [constSimplex_id]
    exact (sComp_id _).symm
  | tip, base _, _, _, e, _ => PEmpty.elim e
  | tip, tip, base _, _, _, e => PEmpty.elim e
  | tip, tip, tip, d, _, _ => by
    show constSimplex (𝟙 x) d = (sHomComp _ _ _).app d (constSimplex (𝟙 x) d, constSimplex (𝟙 x) d)
    rw [constSimplex_id]
    exact (sId_comp _).symm

/-- The simplicial functor out of a collage given by a functor on the category and a natural
family of maps of simplicial sets from the presheaf to the maps into an object. -/
noncomputable def desc : EnrichedFunctor SSet.{v} (Collage M) C where
  obj := descObj F x
  map X Y :=
    { app := fun d => ↾fun f => descApp F x α d f
      naturality := fun _ _ θ => by
        ext f
        exact (descApp_map F x α θ f).symm }
  map_id X := by
    apply (SSet.unitHomEquiv _).injective
    show descApp F x α (op ⦋0⦌) ((SSet.unitHomEquiv (homObj M X X))
      ((SSet.unitHomEquiv _).symm (idApp X _))) = _
    rw [Equiv.apply_symm_apply]
    refine Eq.trans ?_ (homEquiv'_id _)
    cases X with
    | base a =>
      show constSimplex (F.map (𝟙 a)) _ = _
      rw [F.map_id, constSimplex_zero]
      rfl
    | tip =>
      show constSimplex (𝟙 x) _ = _
      rw [constSimplex_zero]
      rfl
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact descApp_compApp F x α hα p.1 p.2

end desc

end Collage

end CoherentNerve
