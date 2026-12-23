import Canon.Lemmas.InfinityCat.MapsOutUniversal
import Canon.Lemmas.InfinityCat.SpacesTimes.MemberProduct
import Canon.Lemmas.FurtherNotions.MappingSpectrum.TensorAdjoint

/-!
# The empty family of spaces

The product of the empty family is a point, and a morphism from the empty family to a family of
spaces is a point of the product of its members.  So the empty family, with the point of its
product, is an initial object of the families of spaces with a point of their product.

## Main results

* `InfinityCat.SpaceFamily.isUniversalHom_toEmpty`
* `InfinityCat.SpacesTimes.exists_isStronglyInitial_memberProduct`
-/

universe u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory CoherentNerve
open InfinityFoundations (classifiedFibration)

noncomputable section

namespace InfinityCat

namespace SpaceFamily

/-- The family with no member. -/
def empty : SpaceFamily.{u} :=
  ⟨⟨0, Fin.elim0⟩, fun i => i.elim0⟩

/-- The map to the product of the empty family. -/
def toEmpty (P : Kan.{u}) : P ⟶ memberProduct.obj empty :=
  ObjectProperty.homMk (piSSetLift fun i : Fin 0 => i.elim0)

/-- The morphisms from the empty family to a family are the points of its product. -/
theorem isUniversalHom_toEmpty {P : Kan.{u}} [∀ c, Unique (P.obj.obj c)] :
    IsUniversalHom memberProduct (toEmpty P) := fun Z d => by
  have (α : Fin empty.obj.card → Option (Fin Z.obj.card)) (j) (c : SimplexCategoryᵒᵖ) :
      Unique ((empty.obj.inputs α j).obj c) :=
    ⟨⟨fun i => Fin.elim0 i.1⟩, fun _ => funext fun i => Fin.elim0 i.1⟩
  have key (s : (sHom empty Z).obj d) : pointValue (Z := P.obj) (X := piSSet Z.obj.member)
      (sComp (constSimplex (toEmpty P) d) ((memberProduct.map empty Z).app d s)) =
        fun j => pointValue (Z := empty.obj.inputs s.1 j) (s.2 j).1 := funext fun j =>
    congrArg ((s.2 j).1.app d (𝟙 d)) (Subsingleton.elim _ _)
  refine ⟨fun s t h => ?_, fun w => ?_⟩
  · have h' := (key s).symm.trans ((congrArg _ h).trans (key t))
    obtain ⟨α, s⟩ := s
    obtain ⟨β, t⟩ := t
    obtain rfl : α = β := funext fun i => Fin.elim0 i
    refine Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_))
    exact (pointSimplex_pointValue _).symm.trans
      ((congrArg pointSimplex (congrFun h' j)).trans (pointSimplex_pointValue _))
  · let s : (sHom empty Z).obj d := ⟨Fin.elim0, fun j =>
      ⟨pointSimplex ((pointValue (Z := P.obj) (X := piSSet Z.obj.member) w) j), by
        have := Z.property j
        have : KanComplex (sHom (empty.obj.inputs Fin.elim0 j) (Z.obj.member j)) :=
          inferInstanceAs (KanComplex ((ihom _).obj (Z.obj.member j)))
        exact range_le_core_of_kanComplex (𝟙 _) _ ⟨_, rfl⟩⟩⟩
    exact ⟨s, (pointSimplex_pointValue (Z := P.obj) (X := piSSet Z.obj.member) _).symm.trans
      ((congrArg pointSimplex ((key s).trans (funext fun j => pointValue_pointSimplex _))).trans
        (pointSimplex_pointValue _))⟩

end SpaceFamily

/-- The empty family, with the point of its product, is an initial object of the families of spaces
with a point of their product. -/
theorem SpacesTimes.exists_isStronglyInitial_memberProduct :
    ∃ v, (classifiedFibration.proj memberProduct.{u}).app _ v =
      CoherentNerve.vertexOf SpaceFamily.empty ∧ IsStronglyInitial v := by
  have := KanNerveConstColimit.kanComplex_sHom.{u}
  let P : Kan.{u} := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
  have hP : ∀ c, Unique (P.obj.obj c) := fun _ => stdSimplex.objEquiv.unique
  have hv : ∀ {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D] (X : D),
      objVertex X = CoherentNerve.vertexOf X := fun X => eq_vertexOf_obj (objVertex X)
  obtain ⟨e, he⟩ : ∃ e : Edge kanComplexNerve.point.{u}
      (memberProduct.app _ (CoherentNerve.vertexOf SpaceFamily.empty)),
      IsUniversalArrow memberProduct e := by
    rw [eq_vertexOf_obj kanComplexNerve.point.{u}]
    exact ⟨Edge.mk (nerveEdge (SpaceFamily.toEmpty P)).edge
      ((nerveEdge _).src_eq.trans (hv P)) ((nerveEdge _).tgt_eq.trans ((hv _).trans
        (eq_vertexOf_obj (memberProduct.app _ (CoherentNerve.vertexOf SpaceFamily.empty))).symm)),
      SpaceFamily.isUniversalHom_toEmpty.isUniversalArrow _ rfl⟩
  exact FurtherNotions.MappingSpectrum.exists_isStronglyInitial_of_isUniversalArrow he

end InfinityCat

end
