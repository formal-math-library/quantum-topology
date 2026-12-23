import Canon.Lemmas.Links.QuantumLattice.ProductState
import Canon.Lemmas.Quantum.Lattice.ProductState

/-!
# The vacuum of a quantum lattice system as a product state

On a quantum lattice with `n ≥ 1` levels at every site, `Quantum.Lattice.IsVacuum` is the predicate
of the state with the value one on the projections onto the configurations that are zero at every
site of a finite volume. It is the pure product state `Published.QuantumLattice.IsPureProductState`
of the first basis vector at every site.

## Main results

* `Published.Links.VacuumState.isVacuum_iff`: the two predicates agree.
-/

open Quantum.Lattice

namespace Published.Links.VacuumState

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n]

/-- The projection onto the zero configuration of a volume is the projection onto the product of the
first basis vectors. -/
theorem productProj_single (X : Finset V) :
    Published.QuantumLattice.productProj (fun _ => EuclideanSpace.single (0 : Fin n) (1 : ℂ)) X =
      vacuumProj n X :=
  congrArg productOp <| funext fun _ => by
    rw [Matrix.single_eq_single_vecMulVec_single]
    simp

/-- **The vacuum is a product state.** A functional on the quasi-local algebra is the vacuum
`Quantum.Lattice.IsVacuum` exactly when it is the pure product state
`Published.QuantumLattice.IsPureProductState` of the first basis vector at every site. -/
theorem isVacuum_iff {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (ω : A →ₗ[ℂ] ℂ) :
    IsVacuum ι ω ↔ Published.QuantumLattice.IsPureProductState hι
      (fun _ => EuclideanSpace.single 0 1) ω := by
  rw [Published.QuantumLattice.isPureProductState_iff]
  simp only [productProj_single]
  exact ⟨fun h => ⟨fun _ => by simp, h.isState, h.apply_proj⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

end Published.Links.VacuumState
