/-
A representation with a positive multiple of the invariant form as its trace form.
-/
import Canon.ClassicalLanglands.BasicLineBundle
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.FurtherProofs.AffineModules.RootVectors

/-!
# Dynkin indices

The trace form of the adjoint representation of a simple group is the Killing form, the normalised
invariant form times twice the dual Coxeter number.

## Main results

* `HopfAlgebra.traceForm_adjointComodule`: the trace form of the adjoint representation.
* `LieAlgebra.AffineDatum.exists_traceForm_eq`: a positive multiple of the form is a trace form.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- The trace form of the adjoint representation is the Killing form. -/
theorem HopfAlgebra.traceForm_adjointComodule (k : Type u) [Field k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] :
    (adjointComodule k H).traceForm = killingForm k (PointDerivation k H) := by
  have h (ξ : PointDerivation k H) :
      PointDerivation.differential (adjointComodule k H) ξ = LieAlgebra.ad k _ ξ :=
    LinearMap.ext fun η => lieAction_adjointComodule ξ η
  refine LinearMap.ext₂ fun ξ η => ?_
  exact congrArg (LinearMap.trace k (PointDerivation k H)) (congrArg₂ (· ∘ₗ ·) (h ξ) (h η))

/-- Some representation has a positive multiple of the invariant form as its trace form. -/
theorem LieAlgebra.AffineDatum.exists_traceForm_eq {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.FiniteType ℂ H] [LieAlgebra.IsSimple ℂ (HopfAlgebra.PointDerivation ℂ H)]
    [FiniteDimensional ℂ (HopfAlgebra.PointDerivation ℂ H)] {I : Type*} [Fintype I]
    (A : LieAlgebra.AffineDatum I (HopfAlgebra.PointDerivation ℂ H)) :
    ∃ (V : FDComod.{0, 0} ℂ H) (m : ℕ), m ≠ 0 ∧ V.traceForm = m • A.form :=
  ⟨HopfAlgebra.adjointComodule ℂ H, 2 * A.coxeter, by simp [coxeter], by
    refine (HopfAlgebra.traceForm_adjointComodule ℂ H).trans (LinearMap.ext₂ fun ξ η => ?_)
    rw [A.killingForm_apply, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]⟩

end
