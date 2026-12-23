import Canon.Lemmas.FoamCategories.Bending.Interpolation
import Canon.Lemmas.Soergel.Demazure

/-!
# Merging a strand into a block

Crossing one strand through a block of strands of the same colour acts on polynomials by a chain
of divided differences. On the polynomials in the variable of that strand with coefficients
symmetric in the whole block, the chain is the residue functional of the polynomial whose roots
are the variables of the block.

## Main results

* `FoamCat.chain_eval`: the chain is the residue functional.
-/

open Polynomial

namespace FoamCat

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- The chain `∂_{n-1} ∘ ⋯ ∘ ∂_0` of divided differences in the neighbours of the variables
`v 0, …, v n`. -/
noncomputable def chain (v : ℕ → σ) : ℕ → MvPolynomial σ k →ₗ[k] MvPolynomial σ k
  | 0 => LinearMap.id
  | n + 1 => (Soergel.demazure (v n) (v (n + 1))).comp (chain v n)

/-- The polynomial with the roots `X (v 0), …, X (v (n - 1))`. -/
noncomputable def blockPoly (v : ℕ → σ) (n : ℕ) : (MvPolynomial σ k)[X] :=
  ∏ i ∈ Finset.range n, (X - C (MvPolynomial.X (v i)))

omit [DecidableEq σ] in
/-- The polynomial of a block is monic. -/
theorem monic_blockPoly (v : ℕ → σ) (n : ℕ) : (blockPoly (k := k) v n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

omit [DecidableEq σ] in
/-- The degree of the polynomial of a block is the number of its variables. -/
theorem natDegree_blockPoly [Nontrivial k] (v : ℕ → σ) (n : ℕ) :
    (blockPoly (k := k) v n).natDegree = n := by
  rw [blockPoly, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

omit [DecidableEq σ] in
/-- The polynomial of a block and its successor. -/
theorem blockPoly_succ (v : ℕ → σ) (n : ℕ) :
    blockPoly (k := k) v (n + 1) = blockPoly v n * (X - C (MvPolynomial.X (v n))) :=
  Finset.prod_range_succ _ _

/-- The residue functional of `X - c` is the evaluation at `c`. -/
theorem res_X_sub_C {A : Type*} [CommRing A] (c : A) (h : A[X]) :
    res (X - C c) h = h.eval c := by
  nontriviality A
  simp [res, topCoeff, modByMonic_X_sub_C_eq_C_eval]

/-- **Merging a strand into a block.** On a polynomial in `X (v 0)` whose coefficients are
invariant under the exchanges of neighbours in the block `v 0, …, v n`, the chain of divided
differences is the residue functional of the block. -/
theorem chain_eval (v : ℕ → σ) : ∀ (n : ℕ) (P : (MvPolynomial σ k)[X]),
    (∀ i ≤ n, ∀ j ≤ n, v i = v j → i = j) →
    (∀ i < n, P.map (MvPolynomial.rename (Equiv.swap (v i) (v (i + 1)))).toRingHom = P) →
    chain v n (P.eval (MvPolynomial.X (v 0))) = res (blockPoly v (n + 1)) P
  | 0, P, _, _ => by simp [chain, blockPoly, res_X_sub_C]
  | n + 1, P, hv, hP => by
    have hne : v n ≠ v (n + 1) := fun h => by
      have := hv n (by omega) (n + 1) le_rfl h
      omega
    have hblock : (blockPoly (k := k) v n).map
        (MvPolynomial.rename (Equiv.swap (v n) (v (n + 1)))).toRingHom = blockPoly v n := by
      rw [blockPoly, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [Polynomial.map_sub, map_X, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := hv i (by omega) n (by omega) h
        omega
      · intro h
        have := hv i (by omega) (n + 1) le_rfl h
        omega
    rw [chain, LinearMap.comp_apply,
      chain_eval v n P (fun i hi j hj => hv i (by omega) j (by omega))
        fun i hi => hP i (by omega)]
    refine Soergel.demazure_eq_of_mul_eq hne ?_
    have hs : MvPolynomial.rename (Equiv.swap (v n) (v (n + 1)))
        (res (blockPoly v (n + 1)) P) =
          res (blockPoly v n * (X - C (MvPolynomial.X (v (n + 1))))) P := by
      refine (map_res (MvPolynomial.rename (Equiv.swap (v n) (v (n + 1)))).toRingHom
        (monic_blockPoly v (n + 1)) P).trans ?_
      rw [hP n (by omega), blockPoly_succ, Polynomial.map_mul, hblock]
      simp
    rw [hs, blockPoly_succ v n, res_sub_res (monic_blockPoly v n), blockPoly_succ v (n + 1),
      blockPoly_succ v n]

end FoamCat
