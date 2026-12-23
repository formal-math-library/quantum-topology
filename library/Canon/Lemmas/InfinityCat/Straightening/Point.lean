import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace
import Canon.Lemmas.InfinityCat.Thickening
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# CoCartesian fibrations over a point

An ∞-category is a coCartesian fibration over a point, and every map between two of them carries
coCartesian edges to coCartesian edges, so forgetting the map to the point identifies the
∞-category of coCartesian fibrations over a point with the ∞-category of ∞-categories.  In
particular the latter is a quasicategory.

## Main results

* `InfinityCat.Straightening.isIso_pointCoCartesianFibrationsToCatInfty`.
* `InfinityCat.Straightening.quasicategory_catInfty`.
* `InfinityCat.Straightening.isEquivalence_pointCoCartesianFibrationsToCatInfty`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory SimplicialCategory Opposite InfinityFoundations

namespace InfinityCat.Straightening

/-- An ∞-category is a coCartesian fibration over a point: coCartesian lifts are degenerate. -/
theorem isCoCartesianFibration_toPoint (Z : SSet.{u}) [Quasicategory Z] :
    IsCoCartesianFibration (stdSimplex.isTerminalObj₀.from Z) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have h := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from Z)
    stdSimplex.isTerminalObj₀).1 inferInstance
  exact ⟨h, fun z _ _ ↦ ⟨Z.σ 0 z, δ_comp_σ_succ_apply 0 z,
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _), isCoCartesianEdge_σ h z⟩⟩

/-- Over a point every map carries coCartesian edges to coCartesian edges. -/
theorem preservesCoCartesianEdges_of_point {A B : Over (Δ[0] : SSet.{u})}
    (hA : IsCoCartesianFibration A.hom) (hB : IsCoCartesianFibration B.hom) (F : A ⟶ B) :
    PreservesCoCartesianEdges F := by
  intro e he
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have := hA.1
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate (s := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    he (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  exact isCoCartesianEdge_of_isInvertibleEdge hB.1 ((Edge.mk' e).map F.left)
    ⟨(I.map F.left).ofEq rfl⟩

/-- An ∞-category as an object of the category of coCartesian fibrations over a point. -/
noncomputable def pointObject (C : CatObj.{u}) :
    (coCartesianSubcategory (Δ[0] : SSet.{u})).Obj :=
  ⟨Over.mk (stdSimplex.isTerminalObj₀.from C.carrier), isCoCartesianFibration_toPoint C.carrier⟩

/-- Every simplex of maps lies over the point. -/
def toOverPoint (A B : Over (Δ[0] : SSet.{u})) : sHom A.left B.left ⟶ SSet.overSHom A B :=
  Subfunctor.lift (𝟙 (sHom A.left B.left)) fun _ _ _ _ _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- The simplicial functor from ∞-categories to coCartesian fibrations over a point. -/
noncomputable def catEnrichedFunctor :
    EnrichedFunctor SSet.{u} CatObj.{u} (coCartesianSubcategory (Δ[0] : SSet.{u})).Obj where
  obj := pointObject
  map C D := Subcomplex.lift
    ((CatObj.mappingSpace C D).ι ≫ toOverPoint (pointObject C).1 (pointObject D).1) (by
      rintro d _ ⟨a, rfl⟩
      exact ⟨fun e ↦ isInvertibleEdge_of_edge_eq
        (NatTrans.naturality_apply (toOverPoint (pointObject C).1 (pointObject D).1) e.op a.1)
        ((a.2 e).map (toOverPoint (pointObject C).1 (pointObject D).1)), fun _ ↦
          preservesCoCartesianEdges_of_point (pointObject C).2 (pointObject D).2 _⟩)
  map_id C := by
    ext n x
    rfl
  map_comp C D E := by
    ext n x
    rfl

/-- A coCartesian fibration over a point is determined by its total space. -/
theorem pointCoCartesianFunctor_obj_injective :
    Function.Injective (pointCoCartesianFunctor.{u}).obj := by
  rintro ⟨⟨X, ⟨⟨⟩⟩, p⟩, hp⟩ ⟨⟨Y, ⟨⟨⟩⟩, q⟩, hq⟩ h
  obtain rfl : X = Y := congrArg ObjectProperty.FullSubcategory.obj h
  obtain rfl : p = q := stdSimplex.isTerminalObj₀.hom_ext _ _
  rfl

/-- **The identification of the coCartesian fibrations over a point with the ∞-categories is an
isomorphism.** -/
theorem isIso_pointCoCartesianFibrationsToCatInfty :
    IsIso pointCoCartesianFibrationsToCatInfty.{u} := by
  have : ∀ n, IsIso ((pointCoCartesianFibrationsToCatInfty.{u}).app n) := fun n ↦ by
    rw [isIso_iff_bijective]
    refine ⟨?_, fun σ ↦ ⟨EnrichedFunctor.comp SSet σ catEnrichedFunctor, rfl⟩⟩
    rintro ⟨obj, map, _, _⟩ ⟨obj', map', _, _⟩ h
    change EnrichedFunctor.mk _ _ _ _ = EnrichedFunctor.mk _ _ _ _ at h
    simp only [EnrichedFunctor.mk.injEq] at h
    obtain rfl : obj = obj' := funext fun i ↦
      pointCoCartesianFunctor_obj_injective (congrFun h.1 i)
    obtain rfl : map = map' := by
      funext i j
      refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (Subtype.ext ?_))
      have e := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrFun (congrFun (eq_of_heq h.2) i) j) d) x
      exact congrArg (fun z : (CatObj.mappingSpace (pointCoCartesianFunctor.obj (obj i))
        (pointCoCartesianFunctor.obj (obj j)) : SSet.{u}).obj d ↦ z.1) e
    rfl
  exact NatIso.isIso_of_isIso_app _

/-- The ∞-category of ∞-categories is a quasicategory. -/
theorem quasicategory_catInfty : Quasicategory CatInfty.{u} :=
  have := isIso_pointCoCartesianFibrationsToCatInfty.{u}
  have := quasicategory_coCartesianFibrationCategory (Δ[0] : SSet.{u})
  quasicategory_of_iso (asIso pointCoCartesianFibrationsToCatInfty.{u})

/-- **The identification of the coCartesian fibrations over a point with the ∞-categories is an
equivalence.** -/
theorem isEquivalence_pointCoCartesianFibrationsToCatInfty :
    IsEquivalence pointCoCartesianFibrationsToCatInfty.{u} :=
  have := isIso_pointCoCartesianFibrationsToCatInfty.{u}
  have := quasicategory_coCartesianFibrationCategory (Δ[0] : SSet.{u})
  isEquivalence_of_isIso _

end InfinityCat.Straightening
