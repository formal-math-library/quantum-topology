import Canon.Lemmas.InfinityCat.CoherentSliceNerve

/-!
# Families of diagrams from functors of two variables

A functor `F : A ⥤ B ⥤ C` into the category underlying a simplicial category gives a family of
diagrams of shape `nerve A` in the coherent nerve, parametrised by `nerve B`, whose member at an
object is the diagram of the functor in the first variable.

## Main definitions and results

* `CoherentNerve.nerveFamily`: the family.
* `CoherentNerve.nerveFamily_at`, `CoherentNerve.nerveFamily_section`: its members and its
  restrictions to one object of `A`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {A B : Type (max u v)} [Category.{max u v} A] [Category.{max u v} B]

/-- The family of diagrams of a functor of two variables. -/
def nerveFamily (F : A ⥤ B ⥤ C) : nerve A ⊗ nerve B ⟶ SimplicialNerve C where
  app d := ↾fun σ => (ofNerve C).app d
    (Functor.prod' (σ.1 : ComposableArrows A d.unop.len) (σ.2 : ComposableArrows B d.unop.len) ⋙
      Functor.uncurry.obj F)
  naturality d d' θ := by
    ext σ
    exact NatTrans.naturality_apply (ofNerve C) θ (show (nerve C).obj d from
      Functor.prod' (σ.1 : ComposableArrows A d.unop.len) (σ.2 : ComposableArrows B d.unop.len) ⋙
        Functor.uncurry.obj F)

variable (F : A ⥤ B ⥤ C)

/-- The member of the family at an object. -/
theorem nerveFamily_at (b : B) :
    lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ b : (nerve B) _⦋0⦌)) ≫ nerveFamily F =
      nerveFunctor (F.flip.obj b) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (F.map _).app b ≫ (F.obj _).map (𝟙 b) = (F.map _).app b
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The restriction of the family to an object of the shape. -/
theorem nerveFamily_section (a : A) :
    lift (SSet.const (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) (𝟙 _) ≫ nerveFamily F =
      nerveFunctor (F.obj a) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine congrArg ((ofNerve C).app d) (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (F.map (𝟙 a)).app _ ≫ (F.obj a).map _ = (F.obj a).map _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

end CoherentNerve
