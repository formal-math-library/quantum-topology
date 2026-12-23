import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Blocks of Webster's tensor product algebra that are not zero

Over a ring `k` that is not zero, the block of `T^λ` without black strands is not zero, and
neither is the block with one black strand with label `i` for one red strand with `λ^i = 2`.
-/

universe u v

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] [Nontrivial k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The block without black strands is not the zero ring. -/
theorem one_ne_zero_of_zero {l : ℕ} (lam : Fin l → I → ℕ) :
    (1 : TensorProductAlgebra Q lam (0 : Multiset I)) ≠ 0 := by
  intro h
  have h1 : algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)) 1 =
      algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)) 0 := by
    rw [map_one, map_zero, h]
  exact one_ne_zero ((algebraMap_zero_bijective Q lam).1 h1)

/-- For one red strand with `λ^i = 2`, the block with one black strand with label `i` is not the
zero ring. -/
theorem one_ne_zero_of_singleton (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2) :
    (1 : TensorProductAlgebra Q lam ({i} : Multiset I)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => TrivSqZeroExt.fst (dualRep Q lam i hlam x)) h
  simp at h1

end TensorProductAlgebra

end KLR
