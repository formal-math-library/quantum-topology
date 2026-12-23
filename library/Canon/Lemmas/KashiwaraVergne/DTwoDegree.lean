/-
The differential of tuples in two variables: tangential derivations, degrees, homogeneous parts.
-/
import Canon.Lemmas.KashiwaraVergne.TupleDegree

/-!
# The differential on tuples in two variables keeps degrees

The differential `d u = u^{2,3} - u^{12,3} + u^{1,23} - u^{1,2}` of Alekseev and Torossian, from
tuples in two variables to tuples in three variables (`KV.dTwo`), is a combination of the maps
`KV.ins`. Hence it carries tuples of tangential derivations to tuples of tangential derivations
(`KV.dTwo_mem_tder`), tuples that start in degree `d` to tuples that start in degree `d`
(`KV.dTwo_mem_tupleDegGE`), and homogeneous tuples of degree `d` to homogeneous tuples of degree
`d` (`KV.dTwo_mem_tupleHom`).
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- The differential of a tuple in two variables whose members start in degree `d` has members
that start in degree `d`. -/
theorem dTwo_mem_tupleDegGE {v : Fin 2 → Ass K (Fin 2)} {d : ℕ} (hv : v ∈ tupleDegGE K 2 d) :
    dTwo v ∈ tupleDegGE K 3 d := by
  rw [dTwo_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (ins_mem_tupleDegGE _ hv)
    (ins_mem_tupleDegGE _ hv)) (ins_mem_tupleDegGE _ hv)) (ins_mem_tupleDegGE _ hv)

/-- The differential of a tuple of tangential derivations in two variables is a tuple of
tangential derivations in three variables. -/
theorem dTwo_mem_tder {v : Fin 2 → Ass K (Fin 2)} (hv : v ∈ tder K 2) : dTwo v ∈ tder K 3 := by
  rw [dTwo_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (ins_mem_tder _ hv)
    (ins_mem_tder _ hv)) (ins_mem_tder _ hv)) (ins_mem_tder _ hv)

/-- The differential of a homogeneous tuple of degree `d` in two variables is homogeneous of
degree `d`. -/
theorem dTwo_mem_tupleHom {v : Fin 2 → Ass K (Fin 2)} {d : ℕ} (hv : v ∈ tupleHom K 2 d) :
    dTwo v ∈ tupleHom K 3 d := by
  rw [dTwo_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (ins_mem_tupleHom _ hv)
    (ins_mem_tupleHom _ hv)) (ins_mem_tupleHom _ hv)) (ins_mem_tupleHom _ hv)

end KV
