import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.FurtherNotions.AffineLine.ConeDiagram

/-!
# The push of a relative nerve to the value at the end

For a diagram `G` of simplicial sets on a category `A` with a new terminal object, the relative
nerve of `G` over `A` has a homotopy in that of `G`, from the inclusion to the value at the new
object.

## Main definitions and results

* `FurtherNotions.reindex`: the relative nerve of a restricted diagram.
* `FurtherNotions.pushToStar G`: the homotopy.
* `FurtherNotions.starValue G`: its end.
* `FurtherNotions.ι₁_pushToStar`, `FurtherNotions.ι₀_valueIncl_pushToStar`: the two ends.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat
open InfinityCat.Monadicity (valueIncl nerveMapNat)
open InfinityCat.RelativeLocalization (nerveDownIso liftFunctor)
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace FurtherNotions

section

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- The relative nerve of a restricted diagram, in that of the diagram. -/
def reindex (H : I ⥤ J) (G : J ⥤ SSet.{u}) : relativeNerve (H ⋙ G) ⟶ relativeNerve G where
  app n := ↾fun s =>
    have s : RelativeNerveSimplex (H ⋙ G) n.unop := s
    (show RelativeNerveSimplex G n.unop from
      { chain := s.chain ⋙ H
        family := s.family
        compat := s.compat })
  naturality _ _ _ := rfl

/-- An identity before an operator changes nothing. -/
theorem family_id_comp {F : I ⥤ SSet.{u}} {n k : SimplexCategory} (s : RelativeNerveSimplex F n)
    (θ : k ⟶ n) : s.family k (𝟙 k ≫ θ) = s.family k θ :=
  eq_of_heq (congr_arg_heq (s.family k) (Category.id_comp θ))

/-- An equality of an object with itself acts trivially on its value. -/
theorem map_eqToHom_self (H : I ⥤ SSet.{u}) {i : I} (h : i = i)
    {k : SimplexCategoryᵒᵖ} (x : (H.obj i).obj k) : (H.map (eqToHom h)).app k x = x := by
  rw [eqToHom_refl, H.map_id]
  rfl

/-- The values of a restricted diagram. -/
theorem valueIncl_reindex (H : I ⥤ J)
    (G : J ⥤ SSet.{u}) (i : I) :
    valueIncl (H ⋙ G) i ≫ reindex H G = valueIncl G (H.obj i) := by
  ext n s
  refine Monadicity.simplex_ext ?_ fun m θ => ?_
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      (H.map_id i).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (map_eqToHom_self G _ _).trans (Eq.trans ?_ (map_eqToHom_self G _ _).symm)
    exact map_eqToHom_self (H ⋙ G) _ _

end

variable {A : Type (u + 1)} [Category.{u} A]

/-- A chain with a map to the interval, as a chain of the product. -/
def chainProd : nerve (ULiftHom.{u + 1} A) ⊗ Δ[1] ⟶ nerve (ULiftHom.{u + 1} (Fin 2 × A)) where
  app n := ↾fun q => ((SimplexCategory.toCat.map (stdSimplex.objEquiv q.2)).toFunctor.prod'
    ((q.1 : ComposableArrows (ULiftHom.{u + 1} A) n.unop.len) ⋙ ULiftHom.down) ⋙ ULiftHom.up :
      ComposableArrows (ULiftHom.{u + 1} (Fin 2 × A)) n.unop.len)
  naturality _ _ _ := rfl

/-- The relative nerve times an interval, over the product with the interval. -/
def spread (F : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}) :
    relativeNerve F ⊗ Δ[1] ⟶
      relativeNerve (liftFunctor (CategoryTheory.Prod.snd (Fin 2) A) ⋙ F) where
  app n := ↾fun q =>
    have s : RelativeNerveSimplex F n.unop := q.1
    (show RelativeNerveSimplex (liftFunctor (CategoryTheory.Prod.snd (Fin 2) A) ⋙ F) n.unop from
    { chain := chainProd.app n (s.chain, q.2)
      family := s.family
      compat := s.compat })
  naturality _ _ _ := rfl

variable (A) in
/-- The morphisms to the new terminal object, at the end of the interval. -/
def toCollapse : CategoryTheory.Prod.snd (Fin 2) A ⋙ WithTerminal.incl ⟶ collapse A where
  app x := match x with
    | (0, a) => 𝟙 (WithTerminal.of a)
    | (1, a) => WithTerminal.starTerminal.from (WithTerminal.of a)
  naturality x y f := match x, y, f with
    | (0, a), (0, a'), (h, f) => by
      exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
    | (0, a), (1, a'), (h, f) => WithTerminal.starTerminal.hom_ext _ _
    | (1, _), (0, _), (h, _) => absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
    | (1, a), (1, a'), (h, f) => WithTerminal.starTerminal.hom_ext _ _

variable (G : ULiftHom.{u + 1} (WithTerminal A) ⥤ SSet.{u + 1})

/-- The diagram without the new object. -/
abbrev baseDiagram : ULiftHom.{u + 1} A ⥤ SSet.{u + 1} :=
  liftFunctor WithTerminal.incl ⋙ G

/-- The push to the end, on the categories with lifted morphisms. -/
def pushTransformation : liftFunctor (CategoryTheory.Prod.snd (Fin 2) A) ⋙ baseDiagram G ⟶
    liftFunctor (collapse A) ⋙ G :=
  Functor.whiskerRight (Functor.whiskerLeft ULiftHom.down
    (Functor.whiskerRight (toCollapse A) ULiftHom.up) :
      liftFunctor (CategoryTheory.Prod.snd (Fin 2) A ⋙ WithTerminal.incl) ⟶
        liftFunctor (collapse A)) G

/-- At the end of the interval the push is the map to the value at the new object. -/
theorem pushTransformation_one (a : A) : (pushTransformation G).app (ULiftHom.up.obj (1, a)) =
    G.map (ULiftHom.up.map (WithTerminal.starTerminal.from (WithTerminal.incl.obj a))) :=
  rfl

/-- At the start of the interval the push does nothing. -/
theorem pushTransformation_zero (a : A) : (pushTransformation G).app (ULiftHom.up.obj (0, a)) =
    𝟙 (G.obj (ULiftHom.up.obj (WithTerminal.of a))) :=
  G.map_id _

/-- The homotopy that pushes simplices to the value at the new object. -/
def pushToStar : relativeNerve (baseDiagram G) ⊗ Δ[1] ⟶ relativeNerve G :=
  spread (baseDiagram G) ≫ nerveMapNat (pushTransformation G) ≫ reindex (liftFunctor (collapse A)) G

/-- The homotopy lies over the chains with their ends collapsed. -/
theorem pushToStar_proj :
    pushToStar G ≫ relativeNerve.proj G =
      relativeNerve.proj (baseDiagram G) ▷ Δ[1] ≫ chainProd ≫ nerveMap (liftFunctor (collapse A)) :=
  rfl

/-- The value of a simplex at the new object. -/
def starValue : relativeNerve (baseDiagram G) ⟶ G.obj (ULiftHom.up.obj WithTerminal.star) where
  app n := ↾fun s =>
    have s : RelativeNerveSimplex (baseDiagram G) n.unop := s
    (G.map (ULiftHom.up.map (WithTerminal.starTerminal.from
      (WithTerminal.incl.obj (ULiftHom.down.obj (s.chain.obj (Fin.last _))))))).app n
        (s.family n.unop (𝟙 _))
  naturality n m f := by
    ext s
    let s' : RelativeNerveSimplex (baseDiagram G) n.unop := s
    have h := s'.compat n.unop m.unop f.unop (𝟙 _)
    refine Eq.trans ?_ (NatTrans.naturality_apply (G.map _) f (s'.family n.unop (𝟙 _)))
    refine Eq.trans ?_ (congrArg (fun y => (G.map (ULiftHom.up.map
      (WithTerminal.starTerminal.from (WithTerminal.incl.obj
        (ULiftHom.down.obj (s'.chain.obj (Fin.last _))))))).app m y) h)
    refine Eq.trans ?_ (Monadicity.map_map_apply G _ _ _).symm
    refine congrArg (fun φ => (G.map (ULiftHom.up.map φ)).app m
      (s'.family m.unop (f.unop ≫ 𝟙 _))) ?_
    exact WithTerminal.starTerminal.hom_ext _ _

/-- At its end the homotopy is the value at the new object. -/
theorem ι₁_pushToStar : ι₁ ≫ pushToStar G = starValue G ≫ valueIncl G _ := by
  ext n s
  refine Monadicity.simplex_ext ?_ fun m θ => ?_
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ULift.ext _ _ (WithTerminal.starTerminal.hom_ext _ _)
  · refine (map_eqToHom_self G _ _).trans (Eq.trans ?_ (map_eqToHom_self G _ _).symm)
    refine Eq.trans ?_ (NatTrans.naturality_apply (starValue G) θ.op s)
    let s' : RelativeNerveSimplex (baseDiagram G) n.unop := s
    let a := ULiftHom.down.obj (s'.chain.obj (θ.toOrderHom (Fin.last _)))
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pushTransformation_one G a) (op m)) (s'.family m θ)
    refine Eq.trans h ?_
    exact congrArg ((G.map (ULiftHom.up.map (WithTerminal.starTerminal.from
      (WithTerminal.incl.obj a)))).app (op m))
        (family_id_comp s' θ).symm

/-- On one value the homotopy starts at the inclusion of the value. -/
theorem ι₀_valueIncl_pushToStar (a : A) :
    ι₀ ≫ valueIncl (baseDiagram G) (ULiftHom.up.obj a) ▷ Δ[1] ≫ pushToStar G =
      valueIncl G (ULiftHom.up.obj (WithTerminal.of a)) := by
  ext n s
  refine Monadicity.simplex_ext ?_ fun m θ => ?_
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((liftFunctor (collapse A)).map_id (ULiftHom.up.obj (0, a))).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (map_eqToHom_self G _ _).trans (Eq.trans ?_ (map_eqToHom_self G _ _).symm)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pushTransformation_zero G a) (op m))
      _).trans (map_eqToHom_self (baseDiagram G) _ _)

/-- The value of one value at the new object. -/
theorem valueIncl_starValue (a : A) :
    valueIncl (baseDiagram G) (ULiftHom.up.obj a) ≫ starValue G =
      G.map (ULiftHom.up.map (WithTerminal.starTerminal.from (WithTerminal.of a))) := by
  ext n s
  exact congrArg ((G.map (ULiftHom.up.map (WithTerminal.starTerminal.from _))).app n)
    ((map_eqToHom_self (baseDiagram G) _ _).trans
      (((baseDiagram G).obj (ULiftHom.up.obj a)).map_id_apply n s))

end FurtherNotions
