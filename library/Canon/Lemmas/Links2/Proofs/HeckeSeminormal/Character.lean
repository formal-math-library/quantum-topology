/-
Block traces of the seminormal matrices and the official characters of Hecke algebras.
-/
import Canon.Lemmas.Hecke.Seminormal.RevTrace
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Published2.HeckeSeminormal.Character

/-!
# The characters of Hecke algebras

The proofs have one matrix of a Hecke algebra element, with rows and columns for all standard
tableaux, and take the trace of the block that belongs to a Young diagram. Officially each diagram
has its own representation, and its character is the trace.

## Main results

* `Published2.Links.HeckeSeminormal.representation_apply`: the official representations are the
  blocks, transposed, at the element with reversed words;
* `Published2.Links.HeckeSeminormal.blockTraceMap_eq_character`: the traces agree.
-/

noncomputable section

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open Published2.HeckeSeminormal

namespace Published2.Links.HeckeSeminormal

variable {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) {n : ℕ} {μ : YoungDiagram}

/-- The official representation is a block of the seminormal matrices of the library, transposed,
at the element with reversed words. -/
theorem representation_apply (x : HeckeAlgebraB R ((t : R) - 1) t n) (U V : StandardTableau n μ) :
    representation ht n μ x U V = seminormalRep ht n (rev _ _ x) V.1 U.1 := by
  induction x using HeckeAlgebraB.induction_on generalizing U V with
  | scalar r =>
    rw [AlgHom.commutes, rev_algebraMap, AlgHom.commutes, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply]
    simp only [Subtype.ext_iff, eq_comm]
  | gen i =>
    rw [representation, HeckeTower.lift, HeckeAlgebraB.lift_T, generatorMatrix_apply ht, rev_T]
  | mul x y hx hy =>
    rw [map_mul, rev_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun W hW => ?_) fun W => ?_
    · rw [seminormalRep_apply_of_shape_ne ht _ _ _ fun h => hW ⟨⟨W, h.symm.trans V.2⟩, rfl⟩,
        zero_mul]
    · rw [hx, hy, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, hx, hy]

/-- Reversing the words of an element does not change its block traces. -/
private theorem blockTraceMap_rev [DecidableEq YoungDiagram]
    (x : HeckeAlgebraB R ((t : R) - 1) t n) :
    LMOV.Congruence.blockTraceMap ht n μ (rev _ _ x) = LMOV.Congruence.blockTraceMap ht n μ x := by
  have hφ := fun x y => blockTrace_seminormalRep_mul_comm ht (m := n) x y μ
  rw [LMOV.Congruence.trace_eq_sum_blockTrace ht (LMOV.Congruence.blockTraceMap ht n μ) hφ x]
  refine (LMOV.Congruence.trace_eq_sum_blockTrace ht
    (LMOV.Congruence.blockTraceMap ht n μ ∘ₗ rev _ _) (fun x y => ?_) x).trans
    (Finset.sum_congr rfl fun A hA => ?_)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, rev_mul, rev_mul]
    exact hφ _ _
  · obtain ⟨U, -, hU⟩ := LMOV.Congruence.exists_shapeIdem_eq ht
      (LMOV.mem_diagramsOfSize.1 hA)
    rw [LinearMap.comp_apply, hU, rev_matUnit_self]

/-- **The block traces are the official characters.** -/
theorem blockTraceMap_eq_character [DecidableEq YoungDiagram] :
    LMOV.Congruence.blockTraceMap ht n μ = character ht n μ := by
  ext x
  rw [← blockTraceMap_rev, LMOV.Congruence.blockTraceMap_apply, Matrix.blockTrace]
  refine (Finset.sum_subtype _ (fun U => ?_) _).trans
    (Finset.sum_congr rfl fun U _ => (representation_apply ht x U U).symm)
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ U)]

end Published2.Links.HeckeSeminormal
