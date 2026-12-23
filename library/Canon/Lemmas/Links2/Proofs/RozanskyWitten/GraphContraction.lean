/-
Contractions of tensors along a trivalent graph, in the proofs and officially.
-/
import Canon.Lemmas.RozanskyWitten.ContractedFields
import Canon.Lemmas.RozanskyWitten.Ihx
import Canon.Published2.RozanskyWitten.GraphContraction

/-!
# Contractions along a trivalent graph

The proofs about Rozansky-Witten invariants contract tensors at the vertices of a graph along its
edges, with one-forms at vertices of any valence.  The official contractions are for trivalent
graphs.

## Main results

* `Published2.Links.RozanskyWitten.fullContraction_eq_fullSum`: the contraction of covariant
  tensors.
* `Published2.Links.RozanskyWitten.contractedForm_eq_contractForm`: the contraction of tensor valued
  one-forms.
* `Published2.Links.RozanskyWitten.contractedField_eq_contractField`: the same on a manifold with a
  holomorphic symplectic form.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Published2.Links.RozanskyWitten

variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] {m q : ℕ}

/-- **The full contraction.**  For every closed trivalent graph with at least two vertices, all
covariant tensors of rank three at its vertices and every matrix on its edges the number of the
proofs is the official full contraction of the components of the tensors. -/
theorem fullContraction_eq_fullSum [DecidableEq J] (edge : J × Fin 2 ≃ H)
    (slot : Fin (q + 2) × Fin 3 ≃ H) (π : Fin m → Fin m → ℂ)
    (t : Fin (q + 2) → CovariantTensor (Coord m) 3) :
    Published2.RozanskyWitten.fullContraction edge slot (Matrix.of π)
        (fun i k => t i fun s => EuclideanSpace.single (k s) (1 : ℂ)) = fullSum π edge slot t :=
  rfl

/-- **The contracted form.**  For every closed trivalent graph and all one-forms with values in the
covariant tensors of rank three the official contracted form is the one of the proofs for three
slots at each vertex. -/
theorem contractedForm_eq_contractForm (edge : J × Fin 2 ≃ H) (slot : Fin q × Fin 3 ≃ H)
    (π : Fin m → Fin m → ℂ) (φ : Fin q → Coord m →L[ℝ] CovariantTensor (Coord m) 3) :
    Published2.RozanskyWitten.contractedForm edge slot (Matrix.of π)
        (fun i => ContinuousAlternatingMap.ofSubsingleton ℝ (Coord m)
          (CovariantTensor (Coord m) 3) (0 : Fin 1) (φ i)) =
      contractForm (fun _ => 3) π edge (fun i s => slot (i, s)) φ := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [contractForm_apply, Published2.RozanskyWitten.contractedForm,
    ContinuousMultilinearMap.alternatization_apply_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [contraction_apply]
  simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- **The contraction on a manifold.**  For every holomorphic symplectic form, every closed
trivalent graph and all one-forms with values in the covariant tensors of rank three at its vertices
the official form is the one of the proofs for three slots at each vertex. -/
theorem contractedField_eq_contractField (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (edge : J × Fin 2 ≃ H) (slot : Fin q × Fin 3 ≃ H)
    (Φ : Fin q → (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ]
      CovariantTensor (Coord m) 3) :
    Published2.RozanskyWitten.contractedField σ hσ edge slot Φ =
      contractField σ (fun _ => 3) edge (fun i s => slot (i, s)) fun i => slotOfForm (Φ i) := by
  funext x
  refine Eq.trans ?_ (contractedForm_eq_contractForm edge slot _ fun i => slotOfForm (Φ i) x)
  congr 1
  funext i y
  exact (Equiv.apply_symm_apply (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord m)
    (CovariantTensor (Coord m) 3) (0 : Fin 1)) _).symm

end Published2.Links.RozanskyWitten
