import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CatLimits.StrictCone
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Diagrams of a coherent nerve from functors, and their cones

A functor `G : J ⥤ C` into the category underlying a simplicial category gives a diagram in the
coherent nerve on every shape over the nerve of `J`, and a family of maps out of one object into
the values of `G`, natural on the values met by the shape, gives a strict cone over it.

## Main definitions and results

* `CoherentNerve.shapeDiagram G q`, `CoherentNerve.natCone`: the diagram and the cones.
* `CoherentNerve.nerveUnlift`, `CoherentNerve.liftedDiagram G`: the diagram on the nerve in the
  universe of the coherent nerve.
* `CategoryTheory.leftAnodyne_const_asSmall`: the vertex of an initial object is left anodyne.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite

noncomputable section

namespace CoherentNerve

variable {J : Type} [SmallCategory J]

/-- The objects of a simplex of a shape over the nerve of `J`. -/
abbrev shapeObj {K : SSet.{v}} (q : K ⟶ nerve (AsSmall.{v} J)) {e : SimplexCategoryᵒᵖ}
    (σ : K.obj e) (j : Fin (e.unop.len + 1)) : J :=
  AsSmall.down.obj ((q.app e σ : ComposableArrows (AsSmall.{v} J) e.unop.len).obj j)

/-- The nerve of `J` in a larger universe is the lifted nerve. -/
def nerveUnlift : nerve (AsSmall.{max u v} J) ⟶
    SSet.uliftFunctor.{max u v, v}.obj (nerve (AsSmall.{v} J)) where
  app d := ↾fun x => ULift.up
    (((x : ComposableArrows (AsSmall.{max u v} J) d.unop.len) ⋙ AsSmall.down ⋙ AsSmall.up :) :
      (nerve (AsSmall.{v} J)).obj d)
  naturality _ _ _ := rfl

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (G : J ⥤ C)

/-- The diagram of a functor on a shape over the nerve of its source. -/
def shapeDiagram {K : SSet.{v}} (q : K ⟶ nerve (AsSmall.{v} J)) :
    SSet.uliftFunctor.{max u v, v}.obj K ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d
    ((q.app d x.down : ComposableArrows (AsSmall.{v} J) d.unop.len) ⋙ AsSmall.down ⋙ G)
  naturality d d' θ := by
    ext x
    exact (congrArg (fun y : (nerve (AsSmall.{v} J)).obj d' => (ofNerve C).app d'
        ((y : ComposableArrows (AsSmall.{v} J) d'.unop.len) ⋙ AsSmall.down ⋙ G))
        (NatTrans.naturality_apply q θ x.down)).trans
      (NatTrans.naturality_apply (ofNerve C) θ
        ((q.app d x.down : ComposableArrows (AsSmall.{v} J) d.unop.len) ⋙ AsSmall.down ⋙ G))

/-- The diagram of a functor on the nerve of its source. -/
def liftedDiagram : nerve (AsSmall.{max u v} J) ⟶ SimplicialNerve C :=
  nerveUnlift.{v, u} ≫ shapeDiagram G (𝟙 _)

/-- Restricting the shape restricts the diagram. -/
theorem map_comp_shapeDiagram {K K' : SSet.{v}} (q : K ⟶ nerve (AsSmall.{v} J)) (f : K' ⟶ K)
    {q' : K' ⟶ nerve (AsSmall.{v} J)} (h : f ≫ q = q') :
    SSet.uliftFunctor.{max u v, v}.map f ≫ shapeDiagram G q = shapeDiagram G q' := by
  subst h
  rfl

variable {K : SSet.{v}} (q : K ⟶ nerve (AsSmall.{v} J)) {a : C} {P : J → Prop}

/-- The images of equal objects under a family of maps out of `a`. -/
theorem sigma_constSimplex_natCone (η : ∀ z, P z → (a ⟶ G.obj z)) {z z' : J} (e : z = z')
    (hz : P z) (hz' : P z') (d : SimplexCategoryᵒᵖ) :
    (⟨G.obj z, constSimplex (η z hz) d⟩ : Σ b : C, (sHom a b).obj d) =
      ⟨G.obj z', constSimplex (η z' hz') d⟩ := by
  subst e
  rfl

/-- The strict cone of a family of maps out of `a` that is natural on the values of a shape. -/
def natCone (hq : ∀ {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j), P (shapeObj q σ j))
    (η : ∀ z, P z → (a ⟶ G.obj z))
    (hη : ∀ {z z' : J} (hz : P z) (hz' : P z') (f : z ⟶ z'), η z hz ≫ G.map f = η z' hz') :
    StrictCone (shapeDiagram G q) a where
  app {_} σ j {d} _ := constSimplex (η _ (hq σ j.down)) d
  app_map {_} σ j {_ _} θ _ := (map_constSimplex _ θ).symm
  app_comp {e} σ i j {d} s w := by
    have hij : i.down ≤ j.down := (w.obj 0).left_le j (w.obj 0).right
    refine Eq.trans ?_ (congrArg (sComp _) (constMap_app
      (CoherentNerve.down.{v} _ ⋙
        (q.app e σ : ComposableArrows (AsSmall.{v} J) e.unop.len) ⋙ AsSmall.down ⋙ G)
      (SimplicialThickening.mk i) (SimplicialThickening.mk j) hij d w)).symm
    refine Eq.trans ?_ (sHomComp_constSimplex _ _ d).symm
    exact congrArg (constSimplex · d) (hη (hq σ i.down) (hq σ j.down) _).symm
  app_push {e e'} φ σ j {d} _ :=
    (sigma_constSimplex_natCone G η
      (congrArg (fun y : (nerve (AsSmall.{v} J)).obj e' =>
        AsSmall.down.obj ((y : ComposableArrows (AsSmall.{v} J) e'.unop.len).obj j.down))
        (NatTrans.naturality_apply q φ σ))
      (hq (K.map φ σ) j.down) (hq σ (φ.unop.toOrderHom j.down)) d :)

end CoherentNerve

namespace CategoryTheory

open Limits

/-- The vertex of an initial object is left anodyne in the nerve of a lifted category. -/
theorem leftAnodyne_const_asSmall {J : Type} [SmallCategory J] {z : J} (hz : IsInitial z) :
    SSet.leftAnodyne (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z)) :
      (Δ[0] : SSet.{w}) ⟶ nerve (AsSmall.{w} J)) := by
  let I := AsSmall.{w} (Discrete PUnit.{1})
  let T : I ⥤ AsSmall.{w} J := (Functor.const I).obj (AsSmall.up.obj z)
  let R : AsSmall.{w} J ⥤ I := (Functor.const _).obj (AsSmall.up.obj ⟨PUnit.unit⟩)
  have h : T ⋙ R = 𝟭 I :=
    Functor.ext (fun i => ULift.ext _ _ (Subsingleton.elim _ _))
      fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
  let ε : R ⋙ T ⟶ 𝟭 (AsSmall.{w} J) :=
    { app := fun e => ⟨hz.to ((AsSmall.down : AsSmall.{w} J ⥤ J).obj e)⟩
      naturality := fun _ _ _ => ULift.ext _ _ (hz.hom_ext _ _) }
  have hT : SSet.leftAnodyne (nerveMap T) :=
    InfinityCat.leftAnodyne_nerveMap_of_coreflection h ε fun _ => ULift.ext _ _ (hz.hom_ext _ _)
  have hsub : ∀ n, Subsingleton ((nerve I).obj n) := fun n =>
    ⟨fun a b => Functor.ext (fun i => ULift.ext _ _ (Subsingleton.elim _ _))
      fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  have : IsIso (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj ⟨PUnit.unit⟩)) :
      (Δ[0] : SSet.{w}) ⟶ nerve I) := by
    have : ∀ n, IsIso ((SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj ⟨PUnit.unit⟩)) :
        (Δ[0] : SSet.{w}) ⟶ nerve I).app n) := fun n => (isIso_iff_bijective _).2
      ⟨fun a b _ => SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.isTerminalZero.hom_ext _ _),
        fun y => ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
          (hsub n).elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have e : (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj z)) :
        (Δ[0] : SSet.{w}) ⟶ nerve (AsSmall.{w} J)) =
      (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj ⟨PUnit.unit⟩)) :
        (Δ[0] : SSet.{w}) ⟶ nerve I) ≫ nerveMap T := by
    ext n a
    rfl
  rw [e]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.leftAnodyne _ _).2 hT

end CategoryTheory

end
