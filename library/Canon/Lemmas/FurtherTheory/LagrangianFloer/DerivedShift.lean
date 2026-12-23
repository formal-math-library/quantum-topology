/-
Shifts of morphisms of derived categories.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedMap
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Shifts of morphisms of derived categories

A morphism of a derived category between two complexes has shifts, which are morphisms between the
shifted complexes.  Exact functors commute with them.

## Main definitions

* `FurtherTheory.LagrangianFloer.derivedShift`: the shift of a morphism between two complexes.

## Main results

* `FurtherTheory.LagrangianFloer.derivedMap_derivedShift`: exact functors commute with shifts.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C] [Category D] [Abelian D]
  [HasDerivedCategory D] {K V W : CochainComplex C ℤ}

/-- The shift of a morphism of the derived category between two complexes. -/
def derivedShift (φ : Q.obj K ⟶ Q.obj V) (a : ℤ) : Q.obj (K⟦a⟧) ⟶ Q.obj (V⟦a⟧) :=
  (Q.commShiftIso a).hom.app K ≫ φ⟦a⟧' ≫ (Q.commShiftIso a).inv.app V

/-- The shift of a map of complexes. -/
theorem derivedShift_map (f : K ⟶ V) (a : ℤ) : derivedShift (Q.map f) a =
    Q.map ((shiftFunctor _ a).map f) := by
  have h := (Q.commShiftIso (C := CochainComplex C ℤ) a).hom.naturality f
  simp only [Functor.comp_map] at h
  rw [derivedShift, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

theorem derivedShift_comp (φ : Q.obj K ⟶ Q.obj V) (ψ : Q.obj V ⟶ Q.obj W) (a : ℤ) :
    derivedShift (φ ≫ ψ) a = derivedShift φ a ≫ derivedShift ψ a := by
  simp [derivedShift]

theorem derivedShift_id (a : ℤ) : derivedShift (𝟙 (Q.obj K)) a = 𝟙 _ := by
  simp [derivedShift]

/-- The shift of an isomorphism of the derived category between two complexes. -/
@[simps]
def derivedShiftIso (φ : Q.obj K ≅ Q.obj V) (a : ℤ) : Q.obj (K⟦a⟧) ≅ Q.obj (V⟦a⟧) where
  hom := derivedShift φ.hom a
  inv := derivedShift φ.inv a
  hom_inv_id := by rw [← derivedShift_comp, φ.hom_inv_id, derivedShift_id]
  inv_hom_id := by rw [← derivedShift_comp, φ.inv_hom_id, derivedShift_id]

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact functors commute with shifts** of morphisms of derived categories. -/
theorem derivedMap_derivedShift (φ : Q.obj K ⟶ Q.obj V) (a : ℤ) :
    derivedMap F (derivedShift φ a) ≫
        Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app V) =
      Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app K) ≫
        derivedShift (derivedMap F φ) a := by
  have h {K V : CochainComplex C ℤ} (f : K ⟶ V) : derivedMap F (derivedShift (Q.map f) a) ≫
        Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app V) =
      Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app K) ≫
        derivedShift (derivedMap F (Q.map f)) a := by
    rw [derivedShift_map, derivedMap_map, derivedMap_map, derivedShift_map, ← Q.map_comp,
      ← Q.map_comp]
    exact congrArg Q.map
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.naturality f)
  obtain ⟨Z, s, hs, g, rfl⟩ := right_fac φ
  have e := h s
  let σ := asIso (Q.map s)
  have h₁ : derivedMap F (derivedShift (inv (Q.map s)) a) ≫
        Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app Z) =
      Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app K) ≫
        derivedShift (derivedMap F (inv (Q.map s))) a := by
    refine (cancel_epi (derivedIso F (derivedShiftIso σ a)).hom).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (derivedIso F (derivedShiftIso σ a)).hom_inv_id).trans ((Category.id_comp _).trans ?_))
    refine Eq.trans ?_ ((congrArg (· ≫ _) e).symm.trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((congrArg (_ ≫ ·) (derivedShiftIso (derivedIso F σ) a).hom_inv_id).trans
      (Category.comp_id _)).symm
  rw [derivedShift_comp, derivedMap_comp, derivedMap_comp, derivedShift_comp, Category.assoc, h,
    ← Category.assoc, h₁, Category.assoc]

/-- A commutative square of maps of complexes. -/
theorem map_of_comp_eq {K' V' : CochainComplex D ℤ} {f : K ⟶ V} {f' : K' ⟶ V'}
    {p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K'}
    {q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj V ⟶ V'}
    (h : p ≫ f' = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ q) :
    Q.map p ≫ Q.map f' = derivedMap F (Q.map f) ≫ Q.map q := by
  rw [derivedMap_map, ← Q.map_comp, ← Q.map_comp, h]

/-- The shift of a commutative square of an exact functor. -/
theorem map_comp_derivedShift {K' V' : CochainComplex D ℤ} {α : Q.obj K ⟶ Q.obj V}
    {α' : Q.obj K' ⟶ Q.obj V'} {p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K'}
    {q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj V ⟶ V'}
    (h : Q.map p ≫ α' = derivedMap F α ≫ Q.map q) (a : ℤ) :
    Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app K ≫
        (shiftFunctor _ a).map p) ≫
        derivedShift α' a = derivedMap F (derivedShift α a) ≫
      Q.map (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app V ≫
        (shiftFunctor _ a).map q) := by
  rw [Q.map_comp, Q.map_comp, Category.assoc, ← derivedShift_map, ← derivedShift_map,
    ← derivedShift_comp, h, derivedShift_comp, ← Category.assoc, ← derivedMap_derivedShift,
    Category.assoc]

end FurtherTheory.LagrangianFloer

end
