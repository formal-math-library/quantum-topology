import Canon.Lemmas.Anyon.FibonacciVacuum
import Canon.Lemmas.FusionMat.FibonacciConjugate
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Mathlib.NumberTheory.Real.GoldenRatio
import Canon.Lemmas.YangLee.FibonacciUnitary
import Canon.TensorCat.UnitarySpherical

/-!
# The Fibonacci category with its canonical spherical structure

With the conjugate transpose, duals chosen to be compatible with it and the pivotal structure of
the twist `e^{4πi/5}`, the complex Fibonacci category is a unitary fusion category with its
canonical spherical structure.

## Main results

* `FurtherTheory.StringNet.exists_isUnitarySphericalFusion_fib`: the structures exist, and the
  simple class other than the unit has the golden ratio as its dimension.
-/

open CategoryTheory MonoidalCategory TensorCat DaggerCategory FSymbol.Fibonacci

namespace FurtherTheory.StringNet

attribute [local instance] Fib.isFusion

/-- The complex Fibonacci category is a unitary fusion category with its canonical spherical
structure for suitable duals. It has exactly one simple class other than the unit, and its
dimension is the golden ratio. -/
theorem exists_isUnitarySphericalFusion_fib :
    ∃ (_ : RigidCategory (Fib complexDatum)) (_ : PivotalCategoryB (Fib complexDatum)),
      IsUnitarySphericalFusion (Fib complexDatum) ∧
        ∃ τ, τ ≠ SimpleClass.unit ℂ (Fib complexDatum) ∧
          ∀ i : SimpleClass (Fib complexDatum), i ≠ SimpleClass.unit ℂ (Fib complexDatum) →
            i = τ ∧ PivotalCategoryB.scalarDim ℂ i.out = (Real.goldenRatio : ℂ) := by
  obtain ⟨R₀⟩ := Fib.nonempty_rigidCategory complexDatum
  have hdual : ∀ X : Fib complexDatum, ∃ (X' : Fib complexDatum) (_ : ExactPairing X X'),
      dagger (η_ X X') = (Fib.twist complexDatum zeta zeta_cyclotomic).hom.app X ▷ X' ≫
        (β_ X X').hom ≫ ε_ X X' := fun X => by
    obtain ⟨X', P, h, -⟩ := (Fib.isUnitaryRibbon_complex).2.2.2.1 X
    exact ⟨X', P, h⟩
  choose dual P hP using hdual
  let R : RigidCategory (Fib complexDatum) :=
    { toRightRigidCategory := { rightDual := fun X => @HasRightDual.mk _ _ _ X (dual X) (P X) }
      toLeftRigidCategory := R₀.toLeftRigidCategory }
  have hθ := (Fib.isUnitaryRibbon_complex).2.1
  let Q : PivotalCategoryB (Fib complexDatum) :=
    twistPivotal (Fib.twist complexDatum zeta zeta_cyclotomic) hθ.1
  have := Fib.simple_tau
  refine ⟨R, Q, ?_, SimpleClass.mk (Fib.obj complexDatum 1), Fib.tau_ne_unit.symm, fun i hi => ?_⟩
  · have := Fib.isCStarFusion
    exact { leftTrace_eq_rightTrace := (isSpherical_twistPivotal hθ).leftTrace_eq_rightTrace
            dagger_coevaluation := fun X => by
              refine (hP X).trans ?_
              change _ = (_ ≫ drinfeldMorphism X) ▷ _ ≫ _
              rw [comp_whiskerRight, Category.assoc]
              exact congrArg (_ ≫ ·) (drinfeldMorphism_whiskerRight_comp_evaluation X).symm }
  obtain ⟨s, ⟨e⟩⟩ :=
    (Fib.realization complexDatum).exists_iso_of_simple
        (Fib.realization_generates complexDatum) i.out
  have h : PivotalCategoryB.scalarDim ℂ i.out = if s = 1 then complexDatum.a⁻¹ else 1 :=
    (PivotalCategoryB.scalarDim_eq_of_iso ℂ e).symm.trans
      ((congrArg (endScalar ℂ) (hθ.ribbonTrace_eq_leftTrace_twistPivotal (𝟙 _)).symm).trans
        (Fib.ribbonScalarDim_obj complexDatum zeta_cyclotomic rfl s))
  rcases eq_or_ne s 1 with rfl | hs
  · have h2 : (Real.goldenRatio - 1)⁻¹ = Real.goldenRatio :=
      inv_eq_of_mul_eq_one_right (by nlinarith [Real.goldenRatio_sq])
    refine ⟨(Quotient.out_eq i).symm.trans (Quotient.sound ⟨e.symm⟩), ?_⟩
    rw [h, if_pos rfl, complexDatum_a, ← Complex.ofReal_inv, h2]
  · obtain rfl : s = 0 := by omega
    exact absurd (SimpleClass.eq_of_nonempty_out_iso
      ⟨e.symm ≪≫ (SimpleClass.nonempty_unit_out_iso ℂ (C := Fib complexDatum)).some.symm⟩) hi

end FurtherTheory.StringNet
