/-
The adjoint representation of a surface group on the trace-free matrices.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Periods

/-!
# The adjoint representation on trace-free matrices

The adjoint representation of a surface group at an irreducible representation has no invariant
vectors in the space of trace-free matrices, and it commutes with taking the adjoint of a matrix.

## Main definitions

* `FurtherTheory.Faithful.traceFreeSpace`: the trace-free matrices.
* `FurtherTheory.Faithful.starVec`: the adjoint of a matrix, on vectors.

## Main result

* `FurtherTheory.Faithful.eq_zero_of_adjointRep`: there are no invariant vectors.
-/

open Complex Matrix FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

variable (n) in
/-- The trace-free matrices, as vectors. -/
def traceFreeSpace : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin n)) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ toVec.symm.toLinearMap)

/-- A vector is in the space when its matrix is trace-free. -/
theorem mem_traceFreeSpace {v : EuclideanSpace ℂ (Fin n × Fin n)} :
    v ∈ traceFreeSpace n ↔ Matrix.trace (toVec.symm v) = 0 :=
  Iff.rfl

/-- The adjoint representation preserves the trace. -/
theorem trace_symm_adjointRep (ρ : IrreducibleRep g n d) (γ : RelatorGroup g)
    (v : EuclideanSpace ℂ (Fin n × Fin n)) :
    Matrix.trace (toVec.symm (adjointRep ρ γ v)) = Matrix.trace (toVec.symm v) := by
  induction γ using PresentedGroup.induction_on with
  | _ w =>
    obtain ⟨A, rfl⟩ := toVec.surjective v
    rw [adjointRep_mk, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      Matrix.trace_mul_cycle, mul_eq_one_comm.1 (ρ.holonomy_mul_star _), one_mul]

/-- The adjoint representation preserves the trace-free matrices. -/
theorem adjointRep_mem_traceFreeSpace (ρ : IrreducibleRep g n d) (γ : RelatorGroup g)
    {v : EuclideanSpace ℂ (Fin n × Fin n)} (hv : v ∈ traceFreeSpace n) :
    adjointRep ρ γ v ∈ traceFreeSpace n := by
  rwa [mem_traceFreeSpace, trace_symm_adjointRep]

/-- **There are no invariant trace-free matrices** at an irreducible representation. -/
theorem eq_zero_of_adjointRep (ρ : IrreducibleRep g n d) {v : EuclideanSpace ℂ (Fin n × Fin n)}
    (hv : v ∈ traceFreeSpace n) (h : ∀ γ, adjointRep ρ γ v = v) : v = 0 := by
  obtain ⟨A, rfl⟩ := toVec.surjective v
  rw [mem_traceFreeSpace, LinearEquiv.symm_apply_apply] at hv
  obtain ⟨μ, rfl⟩ := exists_eq_smul_one (isIrreducible_tuple ρ) (Y := A) fun x => by
    have h2 := congrArg (· * ρ.holonomy (FreeGroup.of x)) (toVec.injective
      ((adjointRep_mk ρ (FreeGroup.of x) A).symm.trans (h (PresentedGroup.mk _ (FreeGroup.of x)))))
    simp only [mul_assoc, mul_eq_one_comm.1 (ρ.holonomy_mul_star _), mul_one] at h2
    rwa [IrreducibleRep.holonomy, FreeGroup.lift_apply_of] at h2
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ρ.2.1.ne'
  have hμ : μ = 0 := by simpa [hn] using hv
  simp [hμ]

variable (n) in
/-- The adjoint of a matrix, on vectors. -/
def starVec : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => toVec (star (toVec.symm v))
      map_add' := fun v w => by rw [map_add, star_add, map_add]
      map_smul' := fun r v => by
        ext ⟨i, j⟩
        simp [Matrix.star_apply] }

/-- The adjoint of a matrix, on vectors. -/
theorem starVec_toVec (A : Matrix (Fin n) (Fin n) ℂ) : starVec n (toVec A) = toVec (star A) :=
  rfl

/-- The adjoint is antilinear. -/
theorem starVec_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin n × Fin n)) :
    starVec n (c • v) = conj c • starVec n v := by
  ext ⟨i, j⟩
  simp [starVec, Matrix.star_apply]

/-- The adjoint is an involution. -/
theorem starVec_starVec (v : EuclideanSpace ℂ (Fin n × Fin n)) : starVec n (starVec n v) = v := by
  obtain ⟨A, rfl⟩ := toVec.surjective v
  rw [starVec_toVec, starVec_toVec, star_star]

/-- The adjoint commutes with the adjoint representation. -/
theorem starVec_adjointRep (ρ : IrreducibleRep g n d) (γ : RelatorGroup g)
    (v : EuclideanSpace ℂ (Fin n × Fin n)) :
    starVec n (adjointRep ρ γ v) = adjointRep ρ γ (starVec n v) := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  obtain ⟨A, rfl⟩ := toVec.surjective v
  rw [adjointRep_mk, starVec_toVec, starVec_toVec, adjointRep_mk]
  simp [mul_assoc]

end FurtherTheory.Faithful
