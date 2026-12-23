import Canon.Lemmas.CategoryTheory.UniversalArrowShift
import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek

/-!
# Shriek images of the translates of connections

Over a smooth algebra with coordinates the translates of a module over the operators which is
finite over the functions are built from the free module, and along every map to a smooth algebra
with coordinates they have shriek images, again built from the free module.

## Main results

* `DerivedGeometry.CoordinateSystem.prop_shift_single_of_finite`: built from the free module;
* `DerivedGeometry.CoordinateSystem.exists_shriek_shift_of_finite`: the shriek images.
-/

noncomputable section

open CategoryTheory Category Limits MulOpposite

universe u

namespace DerivedGeometry.CoordinateSystem

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
  {d : ℕ} (c' : CoordinateSystem k B (Fin d))
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  (M : ModuleCat.{u} (differentialOperators k B)) [Module B M]
  (hsmul : ∀ (b : B) (m : M), b • m = c'.differentialFrame.coeff b • m) [Module.Finite B M]
  (j : ℤ)

include c' hsmul in
/-- **A translate of a connection is built from the free module.** -/
theorem prop_shift_single_of_finite
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k B))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    (hP : P (DerivedCategory.freeObject _)) :
    P (((DerivedCategory.singleFunctor _ 0).obj M)⟦j⟧) := by
  have : IsRegularRing B := (Algebra.smooth_iff_isRegularRing k B).1 inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have := c'.isNoetherianRing_differentialOperators.1
  have : Module.Finite (differentialOperators k B) M :=
    (c'.differentialFrame.hasCharDimLE_of_finite hsmul (CoordinateSystem.ringKrullDim_le c')).1
  exact P.le_shift j _ (DerivedCategory.prop_single_of_hasProjectiveDimensionLT P hP (d + 1) M
    (DifferentialFrame.hasProjectiveDimensionLT c'.isCoordinate_differentialFrame
      (fun _ _ => inferInstance) (fun Q _ => c'.height_add_ringKrullDim_quotient_mvPolynomial Q) M))

include c' hsmul in
/-- **A translate of a connection has a shriek image built from the free module**, along every
map to a smooth algebra with coordinates. -/
theorem exists_shriek_shift_of_finite {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [Algebra A B] [IsScalarTower k A B] {n : ℕ} (c : CoordinateSystem k A (Fin n))
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
    (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
    [G.CommShift ℤ] [G.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
    (e : G.obj (DerivedCategory.freeObject (differentialOperators k A)) ≅ transferObject k A B)
    (he : ∀ r : differentialOperators k A,
      G.map ((DerivedCategory.singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫
          e.hom = e.hom ≫ (DerivedCategory.singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
          (op r))) :
    ∃ (S : DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
      (η : ((DerivedCategory.singleFunctor _ 0).obj M)⟦j⟧ ⟶ G.obj S),
      G.IsUniversalArrowTo η ∧
      ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
        [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
          P (DerivedCategory.freeObject _) → P S := by
  obtain ⟨S, η, hη, -, hS⟩ := c.exists_shriek_of_finite c' G e he M hsmul
  exact ⟨S⟦j⟧, η⟦j⟧' ≫ (G.commShiftIso j).inv.app S, hη.shift j,
    fun P _ _ _ hP => P.le_shift j _ (hS P hP)⟩

end DerivedGeometry.CoordinateSystem

end
