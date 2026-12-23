import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Basic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.HeckeAlgebra.NormalForm
import Canon.Published2.HeckeTower.CosetBasis

/-!
# The coset words of the Hecke algebras

The Hecke algebra on `n + 1` strands is a free right module over the one on `n` strands, with a
basis of the products `T_j T_(j+1) ⋯ T_(n-1)`.  The coordinates `Canon.HeckeAlgebra.coordEquiv` of
the proofs are the official ones.
-/

namespace Published2.Links.HeckeAlgebra

open HeckeTower

variable {R : Type*} [CommRing R] {a b : R} {n : ℕ}

/-- The products of generators agree. -/
theorem algEquiv_cosetWord (j : Fin (n + 1)) :
    algEquiv a b (n + 1) (Canon.HeckeAlgebra.cosetWord a b n j) = cosetWord a b n j := by
  rw [cosetWord_eq_cw, HeckeAlgebraB.Induced.cw, Canon.HeckeAlgebra.cosetWord, map_list_prod,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have h : i < n := by
    have := (List.mem_range'_1.1 hi).2
    omega
  rw [Function.comp_apply, Canon.HeckeAlgebra.gen_eq_T (Nat.succ_lt_succ h), algEquiv_T]
  exact (HeckeAlgebraB.Induced.gen_of_lt h).symm

/-- **The coordinates agree** for all rings, parameters and numbers of strands, through the
isomorphisms of the Hecke algebras that keep the generators. -/
theorem algEquiv_coordEquiv (x : Canon.HeckeAlgebra a b (n + 1)) (j : Fin (n + 1)) :
    algEquiv a b n (Canon.HeckeAlgebra.coordEquiv a b n x j) =
      (cosetEquiv a b n).symm (algEquiv a b (n + 1) x) j := by
  refine congrFun ((LinearEquiv.eq_symm_apply _).2 ?_ :
    (fun j => algEquiv a b n (Canon.HeckeAlgebra.coordEquiv a b n x j)) = _) j
  conv_rhs => rw [← (Canon.HeckeAlgebra.coordEquiv a b n).symm_apply_apply x]
  change ∑ i : Fin (n + 1), _ = algEquiv a b (n + 1) (Canon.HeckeAlgebra.ofCoords a b n _)
  rw [Canon.HeckeAlgebra.ofCoords_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, algEquiv_cosetWord, algEquiv_ofLE]

end Published2.Links.HeckeAlgebra
