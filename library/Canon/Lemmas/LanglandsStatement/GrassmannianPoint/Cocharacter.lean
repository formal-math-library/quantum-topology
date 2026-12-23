import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan

/-!
# Values of cocharacters at units

The value of a cocharacter at a unit is multiplicative in the unit and natural in the algebra.

## Main results

* `LanglandsStatement.GrassmannianPoint.testPointsEquiv_cocharacter`: the value as a map of schemes.
* `LanglandsStatement.GrassmannianPoint.cocharacterUnitPoint_mul`: its value at a product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open LanglandsTheory (testPointsEquiv cocharacterUnitPoint)
open scoped MonObj LaurentPolynomial

namespace LanglandsStatement.GrassmannianPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ)

/-- The value of a cocharacter at a unit, read in an isomorphic algebra. -/
theorem testPointsEquiv_cocharacter {R : CommAlgCat.{u} k} {L : Type u} [CommRing L]
    [Algebra k L] (φ : R ≃ₐ[k] L) (l : Λ →+ ℤ) (v : (R : Type u)ˣ) :
    testPointsEquiv (H := H) φ (testHom (CommAlgCat.ofHom ((AddMonoidAlgebra.lift k R ℤ
        ((Units.coeHom R).comp (zpowersHom (R : Type u)ˣ v))).comp
          (P.cocharacterHom l : H →ₐ[k] k[T;T⁻¹])) : CommAlgCat.of k H ⟶ R)) =
      cocharacterUnitPoint P l (Units.map (φ : R →* L) v) := by
  refine (LanglandsTheory.testPointsEquiv_algHomEquivSpec φ _).trans ?_
  rw [cocharacterUnitPoint, torusPoint]
  refine congrArg (Points.ofAlgHom k H) ((AlgHom.comp_assoc _ _ _).symm.trans ?_)
  refine congrArg (AlgHom.comp · _) (algHom_ext_single fun n => ?_)
  change φ (AddMonoidAlgebra.lift k R ℤ _ (AddMonoidAlgebra.single n 1)) =
    AddMonoidAlgebra.lift k L ℤ _ (AddMonoidAlgebra.single n 1)
  simp only [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, Units.coeHom_apply,
    zpowersHom_apply, ← map_zpow]
  rfl

/-- The value of a cocharacter at a product. -/
theorem cocharacterUnitPoint_mul (l : Λ →+ ℤ) {R : Type*} [CommRing R] [Algebra k R] (v w : Rˣ) :
    cocharacterUnitPoint P l (v * w) = cocharacterUnitPoint P l v * cocharacterUnitPoint P l w := by
  rw [cocharacterUnitPoint, cocharacterUnitPoint, cocharacterUnitPoint, ← torusPoint_mul]
  refine congrArg _ (MonoidHom.ext_mint ?_)
  simp

/-- The value of a cocharacter at one. -/
theorem cocharacterUnitPoint_one (l : Λ →+ ℤ) {R : Type*} [CommRing R] [Algebra k R] :
    cocharacterUnitPoint P l (1 : Rˣ) = 1 :=
  mul_eq_left.1 ((cocharacterUnitPoint_mul P l 1 1).symm.trans (by rw [mul_one]))

/-- The value of the zero cocharacter. -/
theorem cocharacterUnitPoint_zero {R : Type*} [CommRing R] [Algebra k R] (v : Rˣ) :
    cocharacterUnitPoint P 0 v = 1 := by
  rw [← torusPoint_one P.torus]
  refine Points.toAlgHom_injective ?_
  rw [cocharacterUnitPoint, torusPoint, torusPoint, Points.toAlgHom_ofAlgHom,
    Points.toAlgHom_ofAlgHom]
  have h : (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ v))).comp
      (AddMonoidAlgebra.mapDomainBialgHom k (0 : Λ →+ ℤ) :
        AddMonoidAlgebra k Λ →ₐ[k] LaurentPolynomial k) = AddMonoidAlgebra.lift k R Λ 1 :=
    algHom_ext_single fun x => by simp [-LaurentPolynomial.single_eq_C_mul_T]
  exact congrArg (fun f => f.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) h

end LanglandsStatement.GrassmannianPoint
