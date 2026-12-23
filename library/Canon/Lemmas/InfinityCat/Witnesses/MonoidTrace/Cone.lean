import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.Lemmas.InfinityCat.MonoidTrace.NerveCones
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Circle
import Canon.Models.FoundationalLemmas.FamilyPushforward

/-!
# The trace of a monoid in sets

The trace of a monoid `M` in sets with the cartesian product is the set of elements up to
`x y ∼ y x`.
-/

open CategoryTheory SSet Simplicial Opposite FoundationalLemmas SimplexCategory.Circle HigherCat

noncomputable section

namespace InfinityCat.MonoidTrace

variable (M : Type) [Monoid M]

/-- The values of a monoid at the circles made from the doubles of intervals. -/
abbrev circleFamily : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd :=
  DeltaN.doubleCircle ⋙ tuples M

/-- The folding of the circles, under the values of a monoid. -/
def folding : circleFamily M ⋙ TypeProd.index ⟶
    (DeltaN.bar.{1} ⋙ (DeltaN.cellular DeltaN.two).ι ⋙ Over.forget _).op ⋙ DeltaN.cut 1 where
  app X := DeltaN.circleFolding.{1}.app X
  naturality _ _ f := DeltaN.circleFolding.{1}.naturality f

/-- The two-sided bar construction of a monoid as a bimodule over itself. -/
abbrev barFamily : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd :=
  pushFamily (circleFamily M) (folding M)

/-- The set of classes as a family of one set. -/
abbrev classes : TypeProd :=
  ⟨1, fun _ ↦ Classes M⟩

/-- The product of all members of the bar construction around the circle. -/
theorem existsUnique_leg (X : (DeltaN.{1} 1)ᵒᵖ) :
    ∃! l : (barFamily M).obj X ⟶ classes M, l.index = (fun _ ↦ some 0) ∧
      (toPushFamily (circleFamily M) (folding M)).app X ≫ l = circleLeg M _ :=
  TypeProd.existsUnique_of_bijective ((toPushFamily (circleFamily M) (folding M)).app X)
    (fun _ ↦ Function.bijective_id) (circleLeg M _) (fun _ ↦ some (0 : Fin 1)) rfl

/-- The leg of the cone: the product around the circle. -/
def leg (X : (DeltaN.{1} 1)ᵒᵖ) : (barFamily M).obj X ⟶ classes M :=
  (existsUnique_leg M X).choose

theorem leg_index (X : (DeltaN.{1} 1)ᵒᵖ) : (leg M X).index = fun _ ↦ some 0 :=
  (existsUnique_leg M X).choose_spec.1.1

theorem toPushFamily_comp_leg (X : (DeltaN.{1} 1)ᵒᵖ) :
    (toPushFamily (circleFamily M) (folding M)).app X ≫ leg M X = circleLeg M _ :=
  (existsUnique_leg M X).choose_spec.1.2

/-- The product around the circle does not change along the circles. -/
theorem map_comp_circleLeg' {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y) :
    (circleFamily M).map f ≫ circleLeg M _ = circleLeg M _ :=
  map_comp_circleLeg M (DeltaN.double.map f.unop 0).toOrderHom

/-- The legs are natural. -/
theorem map_comp_leg {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y) :
    (barFamily M).map f ≫ leg M Y = leg M X := by
  refine hom_ext_of_bijective ((toPushFamily (circleFamily M) (folding M)).app X)
    (fun _ ↦ Function.bijective_id) ?_ ?_
  · refine (TypeProd.index.map_comp _ _).trans (funext fun i ↦ ?_)
    change (TypeProd.index.map ((barFamily M).map f) i).bind (leg M Y).index = (leg M X).index i
    rw [index_pushFamily_map, leg_index, leg_index]
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive
      (f := (DeltaN.barOver.map f.unop).left) (fun k ↦ ⟨rfl, DeltaN.barFun_last _⟩) i)
    exact congrArg (Option.bind · _) hj
  · rw [toPushFamily_comp_leg, ← Category.assoc, ← (toPushFamily _ _).naturality, Category.assoc,
      toPushFamily_comp_leg]
    exact map_comp_circleLeg' M f

/-- The cone of the classes on the bar construction. -/
def cone : Join (DeltaN.{1} 1)ᵒᵖ (Fin 1) ⥤ TypeProd :=
  Join.mkFunctor (barFamily M) ((Functor.const _).obj (classes M))
    { app := fun p ↦ leg M p.1
      naturality := fun _ _ f ↦ (map_comp_leg M f.1).trans (Category.comp_id _).symm }

end InfinityCat.MonoidTrace
