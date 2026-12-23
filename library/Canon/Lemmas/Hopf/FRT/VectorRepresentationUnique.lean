/-
The vector representations of the quantised classical groups exist and are unique.
-/
import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.Hopf.FRT.VectorRep.Classical
import Canon.Lemmas.QuantumGroup.RootLatticePresentation

/-!
# The vector representation of a quantised enveloping algebra of a classical series

## Main results

* `ClassicalSeries.existsUnique_isVectorRepresentation`: every classical series has exactly one
  vector representation.
-/

universe u

open QuantumGroup

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}

/-- **Each of the series `A`, `B`, `C` and `D` has exactly one vector representation** in every
rank, the parameter being no fourth root of one. -/
theorem existsUnique_isVectorRepresentation (hn : S.minParam ≤ n) (ht : t ^ 4 ≠ 1) :
    ∃! π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k, S.IsVectorRepresentation n t π := by
  refine existsUnique_of_exists_of_unique ?_ fun π π' h h' => Uq.hom_ext_rootLattice
    (fun i => (h i).2.1.trans (h' i).2.1.symm) (fun i => (h i).2.2.trans (h' i).2.2.symm)
      fun i => (h i).1.trans (h' i).1.symm
  obtain rfl | hS := eq_or_ne S A
  · have ht' : t ^ 2 ≠ 1 := fun h => ht (by rw [pow_mul t 2 2, h, one_pow])
    obtain ⟨-, π, hπ, -⟩ := exists_slRep_A (n := n) ht'
    exact ⟨π, hπ⟩
  · obtain ⟨π, hπ, -⟩ := exists_isVectorRepresentation hS hn ht
    exact ⟨π, hπ⟩

end ClassicalSeries
