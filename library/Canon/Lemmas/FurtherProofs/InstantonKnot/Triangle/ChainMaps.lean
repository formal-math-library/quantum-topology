/-
The chain maps of bordisms with one end on each side.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.HomologyMap
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Matrices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.MatrixValues

/-!
# Chain maps of bordisms

The matrix of a bordism with one end on each side is a map of the chains.  If it is a chain map,
then the values of the matrix are those of the map of the homologies.

## Main definition

* `FurtherProofs.InstantonKnot.Entries.chainMap`: the map of the chains.

## Main results

* `FurtherProofs.InstantonKnot.Entries.chainMap_differentialRight`,
  `FurtherProofs.InstantonKnot.Entries.chainMap_differentialLeft`: the differentials.
* `FurtherProofs.InstantonKnot.Entries.value_eq_homologyMap`: the values.
-/

open Function Finset InstantonFloer.Admissible FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot.Entries

variable {N N' : FloerSlice} (c : Entries (fun _ : Unit => N) fun _ : Unit => N')

/-- The map of the chains with the matrix `c`. -/
def chainMap : (N.Generator →₀ ℂ) →ₗ[ℂ] N'.Generator →₀ ℂ :=
  mapOfMatrix fun s t => c (fun _ => s) fun _ => t

private theorem mapOfMatrix_differential (N : FloerSlice) :
    mapOfMatrix (fun s t => N.differential s t) = N.orientation.differential :=
  N.matrix_injective <| Matrix.ext fun _ _ => (mapOfMatrix_single_apply _ _ _ _).trans (one_mul _)

theorem chainMap_differentialRight (r : Unit → ℕ) :
    (c.differentialRight r).chainMap = c.chainMap ∘ₗ N.orientation.differential := by
  rw [← mapOfMatrix_differential, chainMap, chainMap, mapOfMatrix_comp]
  congr! with s t
  simp [differentialRight, signedSum, degreeSign, update_eq_const_of_subsingleton]
  rfl

theorem chainMap_differentialLeft (r : Unit → ℕ) :
    (c.differentialLeft r).chainMap = N'.orientation.differential ∘ₗ c.chainMap := by
  rw [← mapOfMatrix_differential, chainMap, chainMap, mapOfMatrix_comp]
  congr! with s t
  simp [differentialLeft, signedSum, degreeSign, update_eq_const_of_subsingleton, mul_comm]
  rfl

/-- **The values of a chain map** are those of the map of the homologies. -/
theorem value_eq_homologyMap (ρ : ∀ N : FloerSlice, N.Retraction)
    (h : N'.orientation.differential ∘ₗ c.chainMap = c.chainMap ∘ₗ N.orientation.differential)
    (x ξ) : c.value ρ x ξ = ξ () (homologyMap c.chainMap h (x ())) := by
  have h1 := (ρ N).differential_lift (x ())
  have h2 : homologyMap c.chainMap h (x ()) = (ρ N').proj (c.chainMap ((ρ N).lift (x ()))) := by
    conv_lhs => rw [← (ρ N).proj_lift (x ()), (ρ N).proj_apply ⟨_, h1⟩]
    exact ((ρ N').proj_apply ⟨_, mem_ker_of_comp_eq h _ h1⟩).symm
  have h3 (w : N'.Generator →₀ ℂ) :
      ξ () ((ρ N').proj w) = ∑ t, w t * (ρ N').cochain (ξ ()) t := by
    conv_lhs => rw [← Finsupp.univ_sum_single w, map_sum, map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_one (w t), ← smul_eq_mul (w t), ← Finsupp.smul_single, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_one]
    rfl
  rw [h2, h3, value_apply, evaluation_apply, sum_comm, ← (Equiv.funUnique Unit _).symm.sum_comp]
  refine sum_congr rfl fun t _ => ?_
  rw [← (Equiv.funUnique Unit _).symm.sum_comp, chainMap, mapOfMatrix_apply, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [univ_unique, prod_singleton, prod_singleton, mul_comm (c _ _)]
  rfl

end FurtherProofs.InstantonKnot.Entries
