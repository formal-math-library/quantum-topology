/-
The multi-step Jones projections of a tracial λ-lattice.
-/
import Canon.Lemmas.LambdaLattice.MultiStep
import Canon.Published2.JonesProjection.MultiStep

/-!
# The multi-step Jones projections of a tracial λ-lattice

The word that gives the `k`-step Jones projection satisfies a recursion in `k`.  In the row `0` of a
λ-lattice it is the multi-step Jones projection of the lemmas on λ-lattices.

## Main results

* `Published2.LambdaLattice.multiStepJonesProjection_succ`: the recursion.
* `Published2.LambdaLattice.multiStepJonesProjection_zero_left`: the row `0`.
-/

namespace Published2.LambdaLattice

open _root_.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- A descending word of Jones projections is the adjoint of an ascending one. -/
theorem prod_descending (j k : ℕ) :
    ((List.range k).map fun s => L.e (j + k - s)).prod = star (L.asc j k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, asc_succ, star_mul,
      (L.e_isStarProjection (j + k + 1) (by omega)).isSelfAdjoint.star_eq, ← ih j]
    congr 3
    funext s
    simp only [Function.comp_apply]
    congr 1
    omega

/-- The multi-step Jones projection, as a product of adjoints of ascending words. -/
theorem multiStepJonesProjection_eq (i k : ℕ) :
    multiStepJonesProjection (L.modulus : ℂ) L.e i k =
      (L.modulus : ℂ) ^ (k * (k - 1)) •
        ((List.range k).map fun r => star (L.asc (i + r) k)).prod := by
  rw [multiStepJonesProjection]
  congr 3
  funext r
  rw [← prod_descending]
  congr 2
  funext s
  congr 1
  omega

/-- The product of the first `m` descending words of length `k` lies in `A i (i + m + k)`. -/
theorem prod_star_asc_mem (i k m : ℕ) :
    ((List.range m).map fun r => star (L.asc (i + r) k)).prod ∈ L.alg i (i + m + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    exact mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) ih)
      (star_mem (L.alg_mono _ _ _ _ (by omega) (by omega) (L.asc_mem (i + m) k)))

/-- One letter more in each descending word. -/
theorem prod_star_asc_succ (i k m : ℕ) :
    ((List.range m).map fun r => star (L.asc (i + r) (k + 1))).prod =
      L.asc (i + k) m * ((List.range m).map fun r => star (L.asc (i + r) k)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : star (L.asc (i + m) (k + 1)) = L.e (i + m + k + 1) * star (L.asc (i + m) k) := by
      rw [asc_succ, star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq]
    have hc := L.e_mul_comm_of_mem (k := i + m + k + 1) le_rfl (prod_star_asc_mem L i k m)
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    rw [ih, he, asc_succ, ← mul_assoc, mul_assoc (L.asc (i + k) m), ← hc,
      show i + k + m + 1 = i + m + k + 1 by omega]
    simp only [mul_assoc]

/-- The recursion for the multi-step Jones projections. -/
theorem multiStepJonesProjection_succ (i k : ℕ) :
    multiStepJonesProjection (L.modulus : ℂ) L.e i (k + 1) = ((L.modulus : ℂ) ^ 2) ^ k •
      (L.asc (i + k) (k + 1) * multiStepJonesProjection (L.modulus : ℂ) L.e i k *
        star (L.asc (i + k) (k + 1))) := by
  have hc := L.e_mul_comm_of_mem (k := i + k + k + 1) le_rfl (prod_star_asc_mem L i k k)
  have he : L.e (i + k + k + 1) * star (L.asc (i + k) (k + 1)) = star (L.asc (i + k) (k + 1)) := by
    have h := congrArg star (L.asc_mul_e (i + k) k)
    rwa [star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq] at h
  have hd : (L.modulus : ℂ) ^ ((k + 1) * (k + 1 - 1)) =
      ((L.modulus : ℂ) ^ 2) ^ k * (L.modulus : ℂ) ^ (k * (k - 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    cases k
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring
  simp only [multiStepJonesProjection_eq, List.range_succ, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton]
  rw [prod_star_asc_succ, mul_smul_comm, smul_mul_assoc, smul_smul, ← hd, asc_succ (i := i + k),
    mul_assoc (L.asc (i + k) k) (L.e _), hc, ← mul_assoc, mul_assoc _ (L.e _), ← asc_succ, he]

/-- In the row `0` the multi-step Jones projections are those of the λ-lattice. -/
theorem multiStepJonesProjection_zero_left (k : ℕ) :
    multiStepJonesProjection (L.modulus : ℂ) L.e 0 k = L.multiJones k := by
  induction k with
  | zero => simp [multiStepJonesProjection, multiJones_zero]
  | succ k ih => rw [multiStepJonesProjection_succ, ih, Nat.zero_add, multiJones_succ]

end Published2.LambdaLattice
