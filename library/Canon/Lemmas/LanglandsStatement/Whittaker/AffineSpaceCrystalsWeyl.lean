import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.LanglandsStatement.FrameWeylAlgebra
import Canon.Lemmas.LanglandsStatement.Whittaker.StructureSheafCompact
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The structure sheaf over the differential operators of affine space is compact

The coordinates of `k[x₁, …, xₙ]` identify its differential operators with the Weyl algebra and
the polynomials, as a module over the operators, with the structure sheaf.  So this module lies in
every triangulated class of the derived category that contains the operators, and is compact.

## Main definitions and results

* `DerivedGeometry.polynomialWeylEquiv`: the differential operators are the Weyl algebra.
* `DerivedGeometry.functionsAsOperatorModule`: the functions as a module over the operators.
* `DerivedGeometry.factorsFiniteSums_functionsAsOperatorModule`: it is compact for polynomials.
-/

universe w u

open CategoryTheory CategoryTheory.Triangulated.CompactThick DerivedCategory KaehlerDifferential

noncomputable section

namespace DerivedGeometry

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The functions as a module over the differential operators. -/
abbrev functionsAsOperatorModule : ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.of (differentialOperators k R) R

end DerivedGeometry

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- The coordinates of affine space. -/
def polynomialCoordinates : CoordinateSystem k (MvPolynomial (Fin n) k) (Fin n) where
  coord := MvPolynomial.X
  basis := mvPolynomialBasis k (Fin n)
  basis_apply i := (mvPolynomialBasis k (Fin n)).repr.injective (by simp)

omit [CharZero k] in
/-- The coordinate derivations are dual to the coordinates. -/
theorem polynomialCoordinates_deriv_coord (i j : Fin n) :
    (polynomialCoordinates k n).deriv i ((polynomialCoordinates k n).coord j) =
      if i = j then 1 else 0 := by
  refine ((polynomialCoordinates k n).deriv_coord i j).trans ?_
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl]
  · rw [if_neg h]

/-- **The differential operators of polynomials are the Weyl algebra.** -/
def polynomialWeylEquiv :
    WeylAlgebra k (Fin n) ≃ₐ[k] differentialOperators k (MvPolynomial (Fin n) k) :=
  AlgEquiv.ofBijective
    ((polynomialCoordinates k n).differentialFrame.weylHom (polynomialCoordinates k n).coord
      (polynomialCoordinates_deriv_coord k n))
    ((polynomialCoordinates k n).differentialFrame.weylHom_bijective
      (fun a => mulOperator.commutes a)
      _ _ (by
        rw [show (polynomialCoordinates k n).coord = MvPolynomial.X from rfl,
          MvPolynomial.aeval_X_left]
        exact Function.bijective_id))

omit [CharZero k] in
/-- The coordinate derivations are the partial derivatives. -/
theorem polynomialCoordinates_deriv (i : Fin n) :
    (polynomialCoordinates k n).deriv i = MvPolynomial.pderiv i := by
  refine MvPolynomial.derivation_ext fun j => ?_
  rw [MvPolynomial.pderiv_X]
  refine (polynomialCoordinates_deriv_coord k n i j).trans ?_
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The functions over the operators are the structure sheaf over the Weyl algebra. -/
theorem nonempty_functionsAsOperatorModule_iso :
    Nonempty (functionsAsOperatorModule k (MvPolynomial (Fin n) k) ≅
      (ModuleCat.restrictScalars (polynomialWeylEquiv k n).symm.toRingEquiv.toRingHom).obj
        (AffineDModule.structureSheaf k (Fin n))) := by
  let e := polynomialWeylEquiv k n
  let O := AffineDModule.structureSheaf k (Fin n)
  have hmul : ∀ q p : MvPolynomial (Fin n) k,
      WeylAlgebra.ofPolynomial q • AffineDModule.functionSection p =
        AffineDModule.functionSection (q * p) := fun q p =>
    AffineDModule.Connection.ofPolynomial_smul_section
      (N := ModuleCat.of (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) _ q p
  have key : ∀ (a : WeylAlgebra k (Fin n)) (p : MvPolynomial (Fin n) k),
      AffineDModule.functionSection (e a • p) = a • AffineDModule.functionSection p := by
    intro a
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k (Fin n)) a
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro p
      rw [AlgHom.commutes, AlgEquiv.commutes,
        ← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)), hmul]
      exact Algebra.smul_def r p
    | grade1 a =>
      intro p
      rcases a with i | i
      · show AffineDModule.functionSection (e (WeylAlgebra.X i) • p) =
          WeylAlgebra.X i • AffineDModule.functionSection p
        rw [← WeylAlgebra.ofPolynomial_X, hmul,
          WeylAlgebra.ofPolynomial_X,
          show e (WeylAlgebra.X i) = mulOperator (MvPolynomial.X i : MvPolynomial (Fin n) k) from
            (polynomialCoordinates k n).differentialFrame.weylHom_X _ _ i]
        rfl
      · show AffineDModule.functionSection (e (WeylAlgebra.D i) • p) =
          WeylAlgebra.D i • AffineDModule.functionSection p
        rw [AffineDModule.D_smul_functionSection,
          show e (WeylAlgebra.D i) = (polynomialCoordinates k n).derivOperator i from
            (polynomialCoordinates k n).differentialFrame.weylHom_D _ _ i,
          ← polynomialCoordinates_deriv]
        rfl
    | mul x y hx hy =>
      intro p
      rw [map_mul, map_mul, mul_smul, mul_smul, hx, hy]
    | add x y hx hy =>
      intro p
      rw [map_add, map_add, add_smul, add_smul, ← hx, ← hy]
      rfl
  exact ⟨({ toFun := fun p => p
            map_add' := fun _ _ => rfl
            map_smul' := fun a p => by
              have h := key (e.symm a) p
              rw [e.apply_symm_apply] at h
              exact h
            invFun := fun p => p
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } :
    (functionsAsOperatorModule k (MvPolynomial (Fin n) k)) ≃ₗ[
      differentialOperators k (MvPolynomial (Fin n) k)]
        ((ModuleCat.restrictScalars (R := differentialOperators k (MvPolynomial (Fin n) k))
          e.symm.toRingEquiv.toRingHom).obj O)).toModuleIso⟩

/-- The functions lie in every triangulated class of the derived category of modules over the
operators that contains the operators. -/
theorem functionsAsOperatorModule_mem
    [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k)))]
    (P : ObjectProperty
      (DerivedCategory (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k)))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : P ((DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of (differentialOperators k (MvPolynomial (Fin n) k))
        (differentialOperators k (MvPolynomial (Fin n) k))))) :
    P ((DerivedCategory.singleFunctor _ 0).obj
      (functionsAsOperatorModule k (MvPolynomial (Fin n) k))) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (WeylAlgebra k (Fin n)))
  let f := (polynomialWeylEquiv k n).symm.toRingEquiv
  let G := ModuleCat.restrictScalars.{u}
    (R := differentialOperators k (MvPolynomial (Fin n) k)) f.toRingHom
  obtain ⟨i⟩ := nonempty_functionsAsOperatorModule_iso k n
  let j : (ModuleCat.of (differentialOperators k (MvPolynomial (Fin n) k))
      (differentialOperators k (MvPolynomial (Fin n) k)) : ModuleCat.{u} _) ≅
      G.obj (ModuleCat.of (WeylAlgebra k (Fin n)) (WeylAlgebra k (Fin n))) :=
    ({ toFun := fun d => f d
       map_add' := map_add f
       map_smul' := fun a w => map_mul f a w
       invFun := fun w => f.symm w
       left_inv := f.symm_apply_apply
       right_inv := f.apply_symm_apply } :
      (ModuleCat.of (differentialOperators k (MvPolynomial (Fin n) k))
        (differentialOperators k (MvPolynomial (Fin n) k)) : ModuleCat.{u} _) ≃ₗ[
          differentialOperators k (MvPolynomial (Fin n) k)]
        (G.obj (ModuleCat.of (WeylAlgebra k (Fin n)) (WeylAlgebra k (Fin n))))).toModuleIso
  refine P.prop_of_iso ((G.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso i.symm) ?_
  exact AffineDModule.structureSheaf_mem (P.inverseImage G.mapDerivedCategory)
    (P.prop_of_iso ((DerivedCategory.singleFunctor _ 0).mapIso j ≪≫
      ((G.mapDerivedCategorySingleFunctor 0).app _).symm) hP)

/-- Every map in the derived category from the functions to a coproduct factors through finitely
many summands. -/
theorem factorsFiniteSums_functionsAsOperatorModule
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k)))] :
    factorsFiniteSums.{u}
      (DerivedCategory (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k))))
      ((DerivedCategory.singleFunctor _ 0).obj
        (functionsAsOperatorModule k (MvPolynomial (Fin n) k))) :=
  functionsAsOperatorModule_mem k n _ factorsFiniteSums_free

end DerivedGeometry

end
