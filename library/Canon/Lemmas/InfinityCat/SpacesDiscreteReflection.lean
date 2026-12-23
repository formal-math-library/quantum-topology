import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.StationaryTransformation

/-!
# The reflection of spaces onto constant spaces

Call a Kan complex constant when it is the constant space of its components.  A change of the
discrete space of components by isomorphisms gives a simplicial endofunctor of Kan complexes that
fixes the constant ones, and a homotopy from the identity of spaces to it that is stationary on
the constant ones and inverted by it.

## Main definitions and results

* `InfinityCat.discretise`: the endofunctor.
* `InfinityCat.discretiseHomotopy`, with `InfinityCat.discretiseHomotopy_app_of_constant`.
* `InfinityCat.isIso_discretise_discretiseUnit`: the endofunctor inverts the homotopy.
* `InfinityCat.isIso_lift_discretise`: it preserves products.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet CoherentNerve DerivedGeometry

noncomputable section

namespace InfinityCat

/-- A Kan complex is the constant space of its components. -/
abbrev IsConstantSpace (X : Kan.{u}) : Prop :=
  IsIso (componentsUnit X)

/-- The map of components given by the map to the constant space of components is bijective. -/
theorem isIso_componentsFunctor_componentsUnit (X : Kan.{u}) :
    IsIso (componentsFunctor.map (componentsUnit X)) := by
  have h : componentsFunctor.map (componentsUnit X) ≫
      componentsConstantIso.hom.app (componentsFunctor.obj X) = 𝟙 _ := by
    ext c
    induction c using π₀.rec with
    | mk a => exact NerveComponents.comp_vertex a
  rw [show componentsFunctor.map (componentsUnit X) =
      (componentsConstantIso.app (componentsFunctor.obj X)).inv from
    (Iso.comp_hom_eq_id (componentsConstantIso.app (componentsFunctor.obj X))).1 h]
  infer_instance

/-- The constant space of a set is constant. -/
theorem isConstantSpace_discreteKanComplex (T : Type u) :
    IsConstantSpace (discreteKanComplex.obj T) := by
  have h : componentsUnit (discreteKanComplex.obj T) ≫
      (discreteKanComplex.mapIso (componentsConstantIso.app T)).hom = 𝟙 _ := by
    ext n t
    change (componentsConstantIso.hom.app T) (NerveComponents.comp _ t) = t
    rw [← NerveComponents.comp_map (SimplexCategory.const ⦋0⦌ n.unop 0).op,
      NerveComponents.comp_vertex]
    rfl
  rw [IsConstantSpace, show componentsUnit (discreteKanComplex.obj T) =
      (discreteKanComplex.mapIso (componentsConstantIso.app T)).inv from
    (Iso.comp_hom_eq_id (discreteKanComplex.mapIso (componentsConstantIso.app T))).1 h]
  infer_instance

/-- The endofunctor of Kan complexes that fixes the constant ones and takes every other one to
the constant space of its components. -/
abbrev discretise : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} :=
  stationaryFunctor (F := discreteComponents.{u}) componentsUnit

/-- The map to the discretisation. -/
abbrev discretiseUnit (X : Kan.{u}) : X ⟶ discretise.obj X :=
  stationaryUnit (F := discreteComponents.{u}) componentsUnit X

/-- The comparison of the constant space of components with the discretisation. -/
abbrev discretiseIso (X : Kan.{u}) :
    discreteKanComplex.obj (componentsFunctor.obj X) ≅ discretise.obj X :=
  stationaryIso (F := discreteComponents.{u}) componentsUnit X

/-- A discretisation is constant. -/
theorem isConstantSpace_discretise (X : Kan.{u}) : IsConstantSpace (discretise.obj X) := by
  by_cases h : IsConstantSpace X
  · exact (show discretise.obj X = X from if_pos h).symm ▸ h
  · exact (show discretise.obj X = discreteKanComplex.obj (componentsFunctor.obj X) from
      if_neg h).symm ▸ isConstantSpace_discreteKanComplex _

/-- The value of the discretisation at a map, by the components. -/
theorem underlying_discretise_map {X Y : Kan.{u}} (f : X ⟶ Y) :
    (CoherentNerve.underlying discretise).map f = (discretiseIso X).inv ≫
      discreteKanComplex.map (componentsFunctor.map f) ≫ (discretiseIso Y).hom := by
  rw [CoherentNerve.underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  change sComp (constSimplex (discretiseIso X).inv (op ⦋0⦌))
    (sComp (constSimplex (discreteKanComplex.map (vertexComponents (homEquiv' X Y f))) (op ⦋0⦌))
      (constSimplex (discretiseIso Y).hom (op ⦋0⦌))) = _
  rw [sComp_constSimplex, sComp_constSimplex, constSimplex_zero]
  refine congrArg _ ?_
  congr 3

/-- The discretisation inverts the map to it. -/
theorem isIso_discretise_discretiseUnit (X : Kan.{u}) :
    IsIso ((CoherentNerve.underlying discretise).map (discretiseUnit X)) := by
  rw [underlying_discretise_map]
  have := isIso_componentsFunctor_componentsUnit X
  have : IsIso (componentsFunctor.map (discretiseUnit X)) := by
    change IsIso (componentsFunctor.map (componentsUnit X ≫ (discretiseIso X).hom))
    rw [Functor.map_comp]
    infer_instance
  have : IsIso (discreteKanComplex.map (componentsFunctor.map (discretiseUnit X))) :=
    Functor.map_isIso _ _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _)
    (@IsIso.comp_isIso _ _ _ _ _ _ _ this (Iso.isIso_hom _))

/-- The homotopy from the identity of spaces to the discretisation. -/
def discretiseHomotopy :
    (SimplicialNerve Kan.{u} : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve Kan.{u} :=
  transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := discretise.{u})
    discretiseUnit (isNatural_stationaryUnit _ isNatural_componentsUnit)

/-- The homotopy starts at the identity. -/
theorem ι₀_discretiseHomotopy : ι₀ ≫ discretiseHomotopy.{u} = 𝟙 _ :=
  (ι₀_comp_transformation _ _).trans mapOfEnriched_id

/-- The homotopy ends at the discretisation. -/
theorem ι₁_discretiseHomotopy : ι₁ ≫ discretiseHomotopy.{u} = mapOfEnriched discretise :=
  ι₁_comp_transformation _ _

/-- The homotopy is stationary on the simplices with constant vertices. -/
theorem discretiseHomotopy_app_of_constant {d : SimplexCategoryᵒᵖ}
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      Kan.{u}) (τ : (Δ[1] : SSet.{u + 1}).obj d) (h : ∀ i, IsConstantSpace (S.obj i)) :
    discretiseHomotopy.app d ((S : (SimplicialNerve Kan.{u}).obj d), τ) = S :=
  transformation_stationaryUnit_app (C := Kan.{u}) (F := discreteComponents.{u}) componentsUnit
    isNatural_componentsUnit (d := d) S τ h

section product

/-- The discretisation takes a product decomposition to one. -/
theorem isIso_lift_discretise {A B C : Kan.{u}} (i : C ⟶ A) (j : C ⟶ B)
    (h : IsHomotopyEquivalence (lift i.hom j.hom)) :
    IsIso (lift ((CoherentNerve.underlying discretise).map i).hom ((CoherentNerve.underlying discretise).map j).hom) := by
  rw [underlying_discretise_map, underlying_discretise_map, NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  have e : ∀ X : Kan.{u}, Function.Bijective ((discretiseIso X).hom.hom.app d) := fun X => by
    have : IsIso ((discretiseIso X).hom.hom) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _).map (discretiseIso X).hom))
    exact (isIso_iff_bijective _).1 inferInstance
  have e' : Function.Bijective ((discretiseIso C).inv.hom.app d) := by
    have : IsIso ((discretiseIso C).inv.hom) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _).map (discretiseIso C).inv))
    exact (isIso_iff_bijective _).1 inferInstance
  exact ((e A).prodMap (e B)).comp ((bijective_mapπ₀_pair h).comp e')

end product

end InfinityCat
