/-
One-click rotations and the reflection of a λ-lattice.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.ClickRotation
import Canon.Lemmas.LambdaLattice.Reflection

/-!
# One-click rotations and the reflection

In a standard λ-lattice `n` one-click rotations lead from `A n (2 n)` to `A 0 n`.  They undo the
reflection at the level `n`.
-/

namespace Published2.LambdaLattice

open _root_.LambdaLattice SmallIndexSubfactors FarTopology.Subfactor

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- A family of elements in which each arises from the next by a one-click rotation is carried along
the half word. -/
private theorem mul_halfWord_eq (hL : L.IsStandard) {n : ℕ} {y : ℕ → 𝔄}
    (h : ∀ i < n, y (i + 1) * L.asc i n =
      ((L.modulus : ℂ) ^ (n - 1))⁻¹ • (y i * L.e (i + n))) :
    ∀ k i, i + k = n → ∃ X ∈ L.alg (2 * i) (2 * n),
      star (prefixWord L n i) * X = halfWord L 0 n ∧ y n * halfWord L 0 n =
        (((L.modulus : ℂ) ^ 2) ^ k.choose 2 * (((L.modulus : ℂ) ^ (n - 1))⁻¹) ^ k) •
          (y i * X * halfWord L 0 i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = n := by omega
    exact ⟨1, one_mem _, by rw [mul_one, prefixWord_self, star_star], by simp⟩
  | succ k ih =>
    intro i hi
    obtain ⟨X, hX, hP, hH⟩ := ih (i + 1) (by omega)
    have hback : y (i + 1) * L.asc i (i + 1) =
        (((L.modulus : ℂ) ^ 2) ^ k * ((L.modulus : ℂ) ^ (n - 1))⁻¹) •
          (y i * star (L.asc (2 * i) (n - i))) := by
      rw [asc_succ_eq_smul_mul_star i i k, show i + (k + 1) = n by omega, mul_smul_comm,
        ← mul_assoc, h i (by omega), show i + i = 2 * i by omega, show n - i = k + 1 by omega,
        asc_succ, star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq,
        show 2 * i + k + 1 = i + n by omega, smul_mul_assoc, smul_smul, mul_assoc]
    have hcomm : X * L.asc i (i + 1) = L.asc i (i + 1) * X :=
      (hL i (2 * (i + 1)) (2 * (i + 1)) (2 * n) le_rfl (by omega) (by omega)
        (L.asc i (i + 1)) (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem i (i + 1))) X hX).symm
    refine ⟨star (L.asc (2 * i) (n - i)) * X, mul_mem
      (star_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem _ _)))
      (L.alg_mono _ _ _ _ (by omega) le_rfl hX), ?_, ?_⟩
    · rw [← mul_assoc, ← star_mul]
      exact hP
    · rw [hH, halfWord, Nat.zero_add, ← mul_assoc, mul_assoc (y (i + 1)), hcomm, ← mul_assoc,
        hback, smul_mul_assoc, smul_mul_assoc, smul_smul, pow_succ _ k,
        show (k + 1).choose 2 = k.choose 2 + k by
          rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm], pow_add]
      simp only [mul_assoc]
      congr 1
      ring

/-- If each member of a family arises from the next by a one-click rotation, then the last is the
reflection of the first. -/
theorem reflect_eq_of_step (hL : L.IsStandard) {n : ℕ} {y : ℕ → 𝔄} (hy : y n ∈ L.alg n (2 * n))
    (h : ∀ i < n, y (i + 1) * L.asc i n =
      ((L.modulus : ℂ) ^ (n - 1))⁻¹ • (y i * L.e (i + n))) : L.reflect n (y 0) = y n := by
  obtain ⟨X, -, hP, hH⟩ := mul_halfWord_eq hL h n 0 (Nat.zero_add n)
  have hc : ((L.modulus : ℂ) ^ 2) ^ n.choose 2 * (((L.modulus : ℂ) ^ (n - 1))⁻¹) ^ n = 1 := by
    rw [← pow_mul, inv_pow, ← pow_mul, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, mul_comm n,
      mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))]
  rw [show prefixWord L n 0 = 1 from rfl, star_one, one_mul] at hP
  rw [hP, show halfWord L 0 0 = 1 from rfl, mul_one, hc, one_smul] at hH
  obtain ⟨c, hc⟩ := exists_multiJones_eq_smul_halfWord L n
  refine L.reflect_eq_of_mul_eq hy ?_
  rw [hc, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, hH]

end Published2.LambdaLattice
