import Canon.Lemmas.InfinityCat.CoherentRestrictedApex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.InfinityCat.CatInfty

/-!
# Full parts of infinity-categories in their simplicial category

The full part of an infinity-category on a set of objects is a subobject in the simplicial category
of infinity-categories: simplices of functors factor through it in at most one way, and they do if
their values lie in it.

## Main definitions and results

* `InfinityCat.CatObj.fullPart`, `InfinityCat.CatObj.fullPartι`
* `InfinityCat.CatObj.isStrictMono_fullPartι`
* `InfinityCat.CatObj.exists_sComp_fullPartι`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat.CatObj

variable (C : CatObj.{u}) (E : Set (C.carrier _⦋0⦌))

/-- The full part of an infinity-category on a set of objects. -/
def fullPart : CatObj.{u} :=
  ⟨(fullSubcomplex C.carrier E : SSet.{u}), quasicategory_fullSubcomplex _⟩

/-- The inclusion of a full part. -/
def fullPartι : fullPart C E ⟶ C :=
  show (fullSubcomplex C.carrier E : SSet.{u}) ⟶ C.carrier from (fullSubcomplex C.carrier E).ι

/-- Simplices of functors factor through a full part in at most one way. -/
theorem isStrictMono_fullPartι : IsStrictMono (fullPartι C E) := fun X d _ _ h =>
  Subtype.ext (Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (congrArg (fun s : (mappingSpace X C : SSet.{u}).obj d => s.1.app c f x) h))

variable {C E} {X : CatObj.{u}} {d : SimplexCategoryᵒᵖ}

/-- A simplex of functors whose values lie in a full part factors through it. -/
theorem exists_sComp_fullPartι (s : (sHom X C).obj d)
    (h : ∀ (i : d ⟶ op ⦋0⦌) (x : X.carrier _⦋0⦌),
      (show (mappingSpace X C : SSet.{u}).obj d from s).1.app (op ⦋0⦌) i x ∈ E) :
    ∃ y : (sHom X (fullPart C E)).obj d, sComp y (constSimplex (fullPartι C E) d) = s := by
  let s' : (mappingSpace X C : SSet.{u}).obj d := s
  have hm (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : X.carrier.obj c) :
      s'.1.app c f x ∈ (fullSubcomplex C.carrier E).obj c := fun v => by
    have := ConcreteCategory.congr_hom (s'.1.naturality v.op f) x
    exact this ▸ h (f ≫ v.op) (X.carrier.map v.op x)
  let t : (sHom X.carrier (fullPart C E).carrier).obj d :=
    { app c f := ↾fun x => ⟨s'.1.app c f x, hm c f x⟩
      naturality g f := ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (ConcreteCategory.congr_hom (s'.1.naturality g f) x) }
  have ht : t ∈ (core (sHom X.carrier (fullPart C E).carrier)).obj d := fun e => by
    refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun y => ?_)
    refine (isInvertibleEdge_iff_edge (Edge.mk' _)).1 (isInvertibleEdge_fullSubcomplex _ ?_)
    have hs := (s'.2 e).map (evalAt C.carrier y)
    refine isInvertibleEdge_of_edge_eq ?_ hs
    rfl
  exact ⟨⟨t, ht⟩, rfl⟩

end InfinityCat.CatObj

end
