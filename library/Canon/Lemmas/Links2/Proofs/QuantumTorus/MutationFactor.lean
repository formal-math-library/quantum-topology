import Canon.Lemmas.Links2.Proofs.QuantumTorus.DilogConjugation
import Canon.Published2.QuantumTorus.MutationFactor

/-!
# The factors of a quantum mutation and the mutation map

For an integer matrix `L` and a vector `v` the proofs use the rational functions `P n` of the
monomial `M ^ v`, with `P 0 = 1` and `P (n + 1) = P n * (1 + u ^ (-(2 n + 1)) M ^ v)⁻¹`. They are
the official mutation factors of `M ^ v`. For a skew matrix and `v ≠ 0` the map
`M ^ b ↦ P (v L b) * M ^ b` of the proofs, from the quantum torus to its skew field of fractions, is
the restriction of the inverse of the official conjugation by the quantum dilogarithm of the
generator of `v`.

## Main statements

* `Published2.Links.QuantumTorus.mutationProd_eq_mutationFactor`: the factors.
* `Published2.Links.QuantumTorus.mutationHom_basedEquiv`: the mutation map.
-/

namespace Published2.Links.QuantumTorus

open Canon.BasedQuantumTorus (FractionRing toFractionRing monomial mutationProd mutationHom)

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [Fintype ι] {u : Rˣ} {L : Matrix ι ι ℤ}

/-- The rational function `P n` of `M ^ v` in the proofs is the official mutation factor of `M ^ v`,
for every integer `n` and every vector `v`. -/
theorem mutationProd_eq_mutationFactor (v : ι → ℤ) (n : ℤ) :
    mutationProd u L v n =
      Published2.QuantumTorus.mutationFactor u (toFractionRing u L (monomial u L v)) n := by
  have hf : ∀ m : ℤ, toFractionRing u L (Canon.BasedQuantumTorus.mutationFactor u L v m) =
      1 + ((u ^ (-(2 * m + 1)) : Rˣ) : R) • toFractionRing u L (monomial u L v) := fun m => by
    rw [Canon.BasedQuantumTorus.mutationFactor, map_add, map_one, map_smul]
  have hneg : ∀ k : ℕ, Canon.BasedQuantumTorus.mutationNeg u L v k = ((List.range k).map fun j =>
      1 + (u : R) ^ (2 * j + 1) • toFractionRing u L (monomial u L v)).prod := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Canon.BasedQuantumTorus.mutationNeg, ih, hf, List.range_succ, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
      have hk : u ^ (-(2 * (-((k : ℤ) + 1)) + 1)) = u ^ (2 * k + 1) := by
        rw [← zpow_natCast, show -(2 * (-((k : ℤ) + 1)) + 1) = ((2 * k + 1 : ℕ) : ℤ) by omega]
      rw [hk, Units.val_pow_eq_pow_val]
  have hpos : ∀ k : ℕ, Canon.BasedQuantumTorus.mutationPos u L v k = ((List.range k).map fun j =>
      1 + ((u⁻¹ : Rˣ) : R) ^ (2 * j + 1) • toFractionRing u L (monomial u L v)).prod⁻¹ := by
    intro k
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      have hk : u ^ (-(2 * (k : ℤ) + 1)) = u⁻¹ ^ (2 * k + 1) := by
        rw [← zpow_natCast, inv_zpow']
        push_cast
        rfl
      have hc : Commute (1 + ((u⁻¹ : Rˣ) : R) ^ (2 * k + 1) • toFractionRing u L (monomial u L v))
          ((List.range k).map fun j =>
            1 + ((u⁻¹ : Rˣ) : R) ^ (2 * j + 1) • toFractionRing u L (monomial u L v)).prod := by
        refine Commute.list_prod_right _ _ fun y hy => ?_
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
          (((Commute.refl _).smul_left _).smul_right _))
      rw [Canon.BasedQuantumTorus.mutationPos, ih, hf, hk, Units.val_pow_eq_pow_val, ← mul_inv_rev,
        hc.eq, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
  rw [Published2.QuantumTorus.mutationFactor]
  cases n with
  | ofNat k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [if_neg (by simpa using hk.ne')]
      exact hpos k
  | negSucc k =>
    rw [if_pos (Int.negSucc_lt_zero k).le]
    exact hneg (k + 1)

/-- The mutation map of the proofs for a skew matrix and a non-zero vector is the inverse of the
official conjugation by the quantum dilogarithm of the same vector, restricted to the quantum
torus. -/
theorem mutationHom_basedEquiv (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0)
    (x : Skein.QuantumTorus R u (matrixForm L)) :
    mutationHom v hL hv (basedEquiv u L x) =
      basedFractionEquiv u L ((Published2.QuantumTorus.dilogConjugation u (matrixForm_skew hL) v
        one_pos fun _ => Int.one_dvd _).symm
          (Skein.QuantumTorus.toFractionField u (matrixForm L) x)) := by
  rw [← mutationAlgHom_basedFractionEquiv hL v hv, basedFractionEquiv_toFractionField]
  exact (Canon.BasedQuantumTorus.liftFraction_toFractionRing _ _ _).symm

end Published2.Links.QuantumTorus
