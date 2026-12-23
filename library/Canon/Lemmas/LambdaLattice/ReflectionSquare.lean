import Canon.Lemmas.LambdaLattice.Reflection
import Mathlib.Tactic.LinearCombination

/-!
# The square of the reflection of a standard λ-lattice

The reflection at level `k` followed by that at level `2 k` is a half turn twice over. It differs
from the `k`-fold 2-shift by an inner automorphism of `A (2 k) (3 k)`
(`LambdaLattice.IsStandard.exists_reflect_reflect`), so on classes of projections the conjugation
of the vertices of the principal graphs is an involution. The proof compares the product `f * g`
of the multi-step Jones projection `f` of `A 0 (2 k)` and its copy `g` in `A k (3 k)` with a word
`D` that intertwines `A 0 k` with its `k`-fold shift: `f * g = z * D` with `z` invertible in
`A (2 k) (3 k)`.

## Main results

* `LambdaLattice.multiJonesAt`: the multi-step Jones projection of `A i (i + 2 k)`.
* `LambdaLattice.translator`: the word `D`.
* `LambdaLattice.reflect_add_two_shift`: the reflection commutes with the 2-shift.
* `LambdaLattice.IsStandard.exists_reflect_reflect`: the square of the reflection.
-/

open Module

namespace LambdaLattice

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-! ### Multi-step Jones projections at an offset -/

/-- The `k`-step Jones projection of the tower that starts in row `i`. -/
noncomputable def multiJonesAt (L : LambdaLattice 𝔄) (i : ℕ) : ℕ → 𝔄
  | 0 => 1
  | k + 1 => ((L.modulus : ℂ) ^ 2) ^ k •
      (L.asc (i + k) (k + 1) * multiJonesAt L i k * star (L.asc (i + k) (k + 1)))

/-- In row `0` these are the multi-step Jones projections. -/
theorem multiJonesAt_zero_row (L : LambdaLattice 𝔄) (k : ℕ) :
    L.multiJonesAt 0 k = L.multiJones k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [multiJonesAt, ih, multiJones_succ, Nat.zero_add]

/-- Moving to the dual lattice raises the row by one. -/
theorem coe_dual_multiJonesAt (L : LambdaLattice 𝔄) (i k : ℕ) :
    ((L.dual.multiJonesAt i k : L.dualCarrier) : 𝔄) = L.multiJonesAt (i + 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [multiJonesAt, multiJonesAt, L.dual_modulus, SetLike.val_smul, MulMemClass.coe_mul,
      MulMemClass.coe_mul, StarMemClass.coe_star, L.coe_dual_asc, ih,
      show i + k + 1 = i + 1 + k by omega]

/-- The 2-shift raises the row by two. -/
theorem shift_asc (L : LambdaLattice 𝔄) (i m : ℕ) :
    L.shift (L.asc i m) = L.asc (i + 2) m := by
  induction m with
  | zero => exact shift_one
  | succ m ih =>
    rw [asc_succ, asc_succ, shift_mul, ih, shift_e (by omega),
      show i + m + 1 + 2 = i + 2 + m + 1 by omega]

/-- The 2-shift raises the row of a multi-step Jones projection by two. -/
theorem shift_multiJonesAt (L : LambdaLattice 𝔄) (i k : ℕ) :
    L.shift (L.multiJonesAt i k) = L.multiJonesAt (i + 2) k := by
  induction k with
  | zero => exact shift_one
  | succ k ih =>
    rw [multiJonesAt, multiJonesAt, shift_smul, shift_mul, shift_mul, shift_star, L.shift_asc,
      ih, show i + k + 2 = i + 2 + k by omega]

/-- The `k`-step Jones projection of row `i` lies in `A i (i + 2 k)`. -/
theorem multiJonesAt_mem (L : LambdaLattice 𝔄) (i k : ℕ) :
    L.multiJonesAt i k ∈ L.alg i (i + 2 * k) := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    have hu : L.asc (i + k) (k + 1) ∈ L.alg i (i + 2 * (k + 1)) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) (L.asc_mem (i + k) (k + 1))
    rw [multiJonesAt]
    exact (L.alg _ _).smul_mem
      (mul_mem (mul_mem hu (L.alg_mono _ _ _ _ le_rfl (by omega) ih)) (star_mem hu)) _

/-- The Markov property of the `k`-step Jones projection of row `i`. -/
theorem tr_multiJonesAt_mul (L : LambdaLattice 𝔄) {i k : ℕ} {w : 𝔄}
    (hw : w ∈ L.alg (i + k) (i + 2 * k)) :
    L.tr (L.multiJonesAt i k * w) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr w := by
  induction i generalizing 𝔄 with
  | zero =>
    rw [L.multiJonesAt_zero_row]
    exact L.tr_multiJones_mul (by simpa using hw)
  | succ i ih =>
    rw [show i + 1 + k = i + k + 1 by omega, show i + 1 + 2 * k = i + 2 * k + 1 by omega] at hw
    have h := ih L.dual (w := ⟨w, L.alg_succ_le_dualCarrier (i + k) (i + 2 * k) hw⟩) hw
    rw [← L.coe_dual_multiJonesAt]
    exact h

/-- The pull-down for the `k`-step Jones projection of row `i`. -/
theorem exists_mem_mul_multiJonesAt_eq (L : LambdaLattice 𝔄) {i k : ℕ} {y : 𝔄}
    (hy : y ∈ L.alg i (i + 2 * k)) :
    ∃ w ∈ L.alg (i + k) (i + 2 * k), w * L.multiJonesAt i k = y * L.multiJonesAt i k := by
  induction i generalizing 𝔄 with
  | zero =>
    rw [L.multiJonesAt_zero_row, Nat.zero_add, Nat.zero_add]
    exact L.exists_mem_mul_multiJones_eq' (by simpa using hy)
  | succ i ih =>
    rw [show i + 1 + 2 * k = i + 2 * k + 1 by omega] at hy
    obtain ⟨w, hw, h⟩ := ih L.dual (y := ⟨y, L.alg_succ_le_dualCarrier i (i + 2 * k) hy⟩) hy
    refine ⟨w, ?_, ?_⟩
    · rw [show i + 1 + k = i + k + 1 by omega, show i + 1 + 2 * k = i + 2 * k + 1 by omega]
      exact hw
    · rw [← L.coe_dual_multiJonesAt]
      exact congrArg Subtype.val h

/-- The `k`-step Jones projection of row `i` is above the `(k + i)`-step one of row `0`. -/
theorem multiJonesAt_mul_multiJones (L : LambdaLattice 𝔄) (i k : ℕ) :
    L.multiJonesAt i k * L.multiJones (k + i) = L.multiJones (k + i) := by
  induction i generalizing 𝔄 with
  | zero => rw [L.multiJonesAt_zero_row, Nat.add_zero, L.multiJones_mul_self]
  | succ i ih =>
    have h : L.multiJonesAt (i + 1) k * ((L.dual.multiJones (k + i) : L.dualCarrier) : 𝔄) =
        ((L.dual.multiJones (k + i) : L.dualCarrier) : 𝔄) := by
      rw [← L.coe_dual_multiJonesAt, ← MulMemClass.coe_mul, ih L.dual]
    rw [← add_assoc]
    conv_lhs => rw [← L.dual_multiJones_mul_multiJones (k + i), ← mul_assoc, h]
    exact L.dual_multiJones_mul_multiJones (k + i)

/-- The reflection commutes with the 2-shift: at level `k + 2` it sends the shift of `x` to the
shift of the reflection of `x` at level `k`. -/
theorem reflect_add_two_shift (L : LambdaLattice 𝔄) {k : ℕ} {x : 𝔄}
    (hx : x ∈ L.alg 0 (2 * k)) : L.reflect (k + 2) (L.shift x) = L.shift (L.reflect k x) := by
  refine L.reflect_eq_of_mul_eq (L.alg_mono _ _ _ _ le_rfl (by omega)
    (shift_mem (L.reflect_mem_alg k x))) ?_
  have h := congrArg L.shift (L.reflect_mul_multiJones hx)
  rw [shift_mul, shift_mul, ← L.multiJonesAt_zero_row, L.shift_multiJonesAt] at h
  conv_lhs => rw [← L.multiJonesAt_mul_multiJones 2 k, ← mul_assoc, h]
  rw [mul_assoc, L.multiJonesAt_mul_multiJones]

/-- The reflection commutes with the iterates of the 2-shift. -/
theorem reflect_add_iterate_shift (L : LambdaLattice 𝔄) (m : ℕ) {k : ℕ} {x : 𝔄}
    (hx : x ∈ L.alg 0 (2 * k)) :
    L.reflect (k + 2 * m) (L.shift^[m] x) = L.shift^[m] (L.reflect k x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmem : L.shift^[m] x ∈ L.alg 0 (2 * (k + 2 * m)) :=
      L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) ((iterate_shift_mem_iff m).2 hx)
    rw [Function.iterate_succ_apply', show k + 2 * (m + 1) = k + 2 * m + 2 by omega,
      L.reflect_add_two_shift hmem, ih, Function.iterate_succ_apply']

/-! ### The intertwining word -/

/-- The word that intertwines `A 0 n` with its `j`-fold 2-shift and moves the `j`-step Jones
projection of row `n` to that of row `0`. -/
noncomputable def translator (L : LambdaLattice 𝔄) (n : ℕ) : ℕ → 𝔄
  | 0 => 1
  | j + 1 => L.asc j (j + 1) * L.asc (2 * j) (n + 1) * translator L n j *
      star (L.asc (n + j) (j + 1))

/-- The intertwining word lies in `A 0 (n + 2 j)`. -/
theorem translator_mem (L : LambdaLattice 𝔄) (n j : ℕ) :
    L.translator n j ∈ L.alg 0 (n + 2 * j) := by
  induction j with
  | zero => exact one_mem _
  | succ j ih =>
    have h1 : L.asc j (j + 1) ∈ L.alg 0 (n + 2 * (j + 1)) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) (L.asc_mem j (j + 1))
    have h2 : L.asc (2 * j) (n + 1) ∈ L.alg 0 (n + 2 * (j + 1)) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) (L.asc_mem (2 * j) (n + 1))
    have h3 : L.asc (n + j) (j + 1) ∈ L.alg 0 (n + 2 * (j + 1)) :=
      L.alg_mono _ _ _ _ (by omega) (by omega) (L.asc_mem (n + j) (j + 1))
    rw [translator]
    exact mul_mem (mul_mem (mul_mem h1 h2) (L.alg_mono _ _ _ _ le_rfl (by omega) ih))
      (star_mem h3)

/-- In a standard lattice the word intertwines `A 0 n` with its `j`-fold 2-shift. -/
theorem IsStandard.iterate_shift_mul_translator {L : LambdaLattice 𝔄} (hst : L.IsStandard)
    (n j : ℕ) {y : 𝔄} (hy : y ∈ L.alg 0 n) :
    L.shift^[j] y * L.translator n j = L.translator n j * y := by
  induction j with
  | zero => rw [translator, mul_one, one_mul, Function.iterate_zero_apply]
  | succ j ih =>
    have hY : L.shift^[j] y ∈ L.alg (2 * j) (2 * j + n) := by
      have h := (iterate_shift_mem_iff (L := L) j).2 hy
      rwa [Nat.zero_add, add_comm n] at h
    obtain ⟨Y', hY'⟩ := exists_isShift (L := L) (i := 2 * j) (m := n) (x := L.shift^[j] y) hY
    have hshift : L.shift^[j + 1] y = Y' := by
      rw [Function.iterate_succ_apply']
      exact shift_eq hY hY'
    have hu : L.asc j (j + 1) ∈ L.alg j (2 * j + 2) := by
      have := L.asc_mem j (j + 1)
      rwa [show j + (j + 1) + 1 = 2 * j + 2 by omega] at this
    have c1 : Y' * L.asc j (j + 1) = L.asc j (j + 1) * Y' :=
      (hst j (2 * j + 2) (2 * j + 2) (2 * j + n + 2) le_rfl (by omega) (by omega) _ hu Y'
        hY'.1).symm
    have c2 : y * star (L.asc (n + j) (j + 1)) = star (L.asc (n + j) (j + 1)) * y :=
      hst 0 n (n + j) (n + j + (j + 1) + 1) (by omega) (Nat.zero_le n) (by omega) y hy _
        (star_mem (L.asc_mem (n + j) (j + 1)))
    rw [hshift, translator]
    calc Y' * (L.asc j (j + 1) * L.asc (2 * j) (n + 1) * L.translator n j *
          star (L.asc (n + j) (j + 1)))
        = Y' * L.asc j (j + 1) * L.asc (2 * j) (n + 1) * L.translator n j *
            star (L.asc (n + j) (j + 1)) := by simp only [mul_assoc]
      _ = L.asc j (j + 1) * L.asc (2 * j) (n + 1) * (L.shift^[j] y * L.translator n j) *
            star (L.asc (n + j) (j + 1)) := by
          rw [c1, mul_assoc (L.asc j (j + 1)) Y', hY'.2]
          simp only [mul_assoc]
      _ = L.asc j (j + 1) * L.asc (2 * j) (n + 1) * L.translator n j *
            (y * star (L.asc (n + j) (j + 1))) := by
          rw [ih]
          simp only [mul_assoc]
      _ = _ := by rw [c2]; simp only [mul_assoc]

/-- The word is a multiple of a partial isometry from the `j`-step Jones projection of row `n`
to that of row `0`. -/
theorem exists_translator_mul_star (L : LambdaLattice 𝔄) (n j : ℕ) : ∃ c : ℂ, c ≠ 0 ∧
    L.translator n j * star (L.translator n j) = c • L.multiJones j ∧
    star (L.translator n j) * L.translator n j = c • L.multiJonesAt n j := by
  induction j with
  | zero =>
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · rw [translator, multiJones_zero, star_one, one_mul, one_smul]
    · rw [translator, multiJonesAt, star_one, one_mul, one_smul]
  | succ j ih =>
    obtain ⟨c, hc, h1, h2⟩ := ih
    have hu : L.asc j (j + 1) * L.e (2 * j + 1) = L.asc j (j + 1) := by
      have := L.asc_mul_e j j
      rwa [show j + j + 1 = 2 * j + 1 by omega] at this
    have hM : L.e (2 * j + 1) * L.asc (2 * j) (n + 1) = L.asc (2 * j) (n + 1) :=
      L.e_mul_asc (2 * j) n
    have hM' : L.asc (2 * j) (n + 1) * L.e (2 * j + n + 1) = L.asc (2 * j) (n + 1) :=
      L.asc_mul_e (2 * j) n
    have hu' : L.asc (n + j) (j + 1) * L.e (2 * j + n + 1) = L.asc (n + j) (j + 1) := by
      have := L.asc_mul_e (n + j) j
      rwa [show n + j + j + 1 = 2 * j + n + 1 by omega] at this
    have uu : star (L.asc j (j + 1)) * L.asc j (j + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ j • L.e (2 * j + 1) := by
      rw [L.star_asc_mul_asc, show j + j + 1 = 2 * j + 1 by omega]
    have uu' : star (L.asc (n + j) (j + 1)) * L.asc (n + j) (j + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ j • L.e (2 * j + n + 1) := by
      rw [L.star_asc_mul_asc, show n + j + j + 1 = 2 * j + n + 1 by omega]
    have MM := L.asc_mul_star_asc (2 * j) n
    have MM' : star (L.asc (2 * j) (n + 1)) * L.asc (2 * j) (n + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ n • L.e (2 * j + n + 1) := L.star_asc_mul_asc (2 * j) n
    have hD : L.translator n j * L.e (2 * j + n + 1) = L.e (2 * j + n + 1) * L.translator n j :=
      (L.e_mul_comm_of_mem (by omega) (L.translator_mem n j)).symm
    have hf : L.multiJones j * star (L.asc (2 * j) (n + 1)) =
        star (L.asc (2 * j) (n + 1)) * L.multiJones j := by
      have hcomm : ∀ m, L.multiJones j * L.asc (2 * j) m =
          L.asc (2 * j) m * L.multiJones j := by
        intro m
        induction m with
        | zero => rw [asc_zero, one_mul, mul_one]
        | succ m ihm =>
          rw [asc_succ, ← mul_assoc, ihm, mul_assoc,
            ← L.e_mul_multiJones_comm j (by omega), mul_assoc]
      have := congrArg star (hcomm (n + 1))
      rw [star_mul, star_mul, L.star_multiJones] at this
      exact this.symm
    have hl := L.inv_modulus_sq_ne_zero
    refine ⟨((L.modulus : ℂ)⁻¹ ^ 2) ^ (2 * j + n) * c, mul_ne_zero (pow_ne_zero _ hl) hc, ?_, ?_⟩
    · calc L.translator n (j + 1) * star (L.translator n (j + 1))
          = L.asc j (j + 1) * L.asc (2 * j) (n + 1) * L.translator n j *
              (star (L.asc (n + j) (j + 1)) * L.asc (n + j) (j + 1)) *
              star (L.translator n j) * star (L.asc (2 * j) (n + 1)) *
              star (L.asc j (j + 1)) := by
            rw [translator]
            simp only [star_mul, star_star, mul_assoc]
        _ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ j • (L.asc j (j + 1) *
              (L.asc (2 * j) (n + 1) * L.e (2 * j + n + 1)) *
              (L.translator n j * star (L.translator n j)) * star (L.asc (2 * j) (n + 1)) *
              star (L.asc j (j + 1))) := by
            rw [uu']
            simp only [mul_smul_comm, smul_mul_assoc]
            congr 1
            rw [mul_assoc (L.asc j (j + 1) * L.asc (2 * j) (n + 1)) (L.translator n j), hD]
            simp only [mul_assoc]
        _ = (((L.modulus : ℂ)⁻¹ ^ 2) ^ j * c) • (L.asc j (j + 1) *
              (L.asc (2 * j) (n + 1) * star (L.asc (2 * j) (n + 1))) * L.multiJones j *
              star (L.asc j (j + 1))) := by
            rw [hM', h1]
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
            congr 1
            rw [mul_assoc (L.asc j (j + 1) * L.asc (2 * j) (n + 1)) (L.multiJones j), hf]
            simp only [mul_assoc]
        _ = (((L.modulus : ℂ)⁻¹ ^ 2) ^ j * c * ((L.modulus : ℂ)⁻¹ ^ 2) ^ n) •
              (L.asc j (j + 1) * L.multiJones j * star (L.asc j (j + 1))) := by
            rw [MM]
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
            rw [hu]
        _ = _ := by
            rw [multiJones_succ, smul_smul]
            congr 1
            rw [show 2 * j + n = j + j + n by omega, pow_add, pow_add]
            have := mul_inv_cancel₀ (pow_ne_zero j (pow_ne_zero 2
              (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')))
            rw [← inv_pow, ← inv_pow] at this
            linear_combination (-(((L.modulus : ℂ)⁻¹ ^ 2) ^ j * c *
              ((L.modulus : ℂ)⁻¹ ^ 2) ^ n)) * this
    · calc star (L.translator n (j + 1)) * L.translator n (j + 1)
          = L.asc (n + j) (j + 1) * star (L.translator n j) * star (L.asc (2 * j) (n + 1)) *
              (star (L.asc j (j + 1)) * L.asc j (j + 1)) * L.asc (2 * j) (n + 1) *
              L.translator n j * star (L.asc (n + j) (j + 1)) := by
            rw [translator]
            simp only [star_mul, star_star, mul_assoc]
        _ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ j • (L.asc (n + j) (j + 1) * star (L.translator n j) *
              (star (L.asc (2 * j) (n + 1)) * L.asc (2 * j) (n + 1)) *
              L.translator n j * star (L.asc (n + j) (j + 1))) := by
            rw [uu]
            simp only [mul_smul_comm, smul_mul_assoc]
            congr 1
            rw [mul_assoc _ (L.e (2 * j + 1)), hM]
            simp only [mul_assoc]
        _ = (((L.modulus : ℂ)⁻¹ ^ 2) ^ j * ((L.modulus : ℂ)⁻¹ ^ 2) ^ n) •
              (L.asc (n + j) (j + 1) * (star (L.translator n j) * L.translator n j) *
              L.e (2 * j + n + 1) * star (L.asc (n + j) (j + 1))) := by
            rw [MM']
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
            congr 1
            rw [mul_assoc _ (L.e (2 * j + n + 1)) (L.translator n j), ← hD]
            simp only [mul_assoc]
        _ = (((L.modulus : ℂ)⁻¹ ^ 2) ^ j * ((L.modulus : ℂ)⁻¹ ^ 2) ^ n * c) •
              (L.asc (n + j) (j + 1) * L.multiJonesAt n j * star (L.asc (n + j) (j + 1))) := by
            rw [h2]
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
            congr 1
            have he : L.e (2 * j + n + 1) * star (L.asc (n + j) (j + 1)) =
                star (L.asc (n + j) (j + 1)) := by
              have := congrArg star hu'
              rwa [star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq] at this
            rw [mul_assoc _ (L.e (2 * j + n + 1)), he]
        _ = _ := by
            rw [multiJonesAt, smul_smul]
            congr 1
            rw [show 2 * j + n = j + j + n by omega, pow_add, pow_add]
            have := mul_inv_cancel₀ (pow_ne_zero j (pow_ne_zero 2
              (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')))
            rw [← inv_pow, ← inv_pow] at this
            linear_combination (-(((L.modulus : ℂ)⁻¹ ^ 2) ^ j * c *
              ((L.modulus : ℂ)⁻¹ ^ 2) ^ n)) * this

/-! ### Compressions by the multi-step Jones projection -/

/-- The compression of `A 0 n` by the `k`-step Jones projection lands in `A (2 k) n * f k`. -/
theorem exists_multiJones_mul_mul_eq (L : LambdaLattice 𝔄) {k n : ℕ} (hkn : 2 * k ≤ n) {x : 𝔄}
    (hx : x ∈ L.alg 0 n) :
    ∃ z ∈ L.alg (2 * k) n, L.multiJones k * x * L.multiJones k = z * L.multiJones k := by
  induction k generalizing x with
  | zero => exact ⟨x, hx, by rw [multiJones_zero, one_mul]⟩
  | succ k ih =>
    have hu : L.asc k (k + 1) ∈ L.alg k (2 * k + 2) := by
      have := L.asc_mem k (k + 1)
      rwa [show k + (k + 1) + 1 = 2 * k + 2 by omega] at this
    have hu0 : L.asc k (k + 1) ∈ L.alg 0 n :=
      L.alg_mono _ _ _ _ (Nat.zero_le k) (by omega) hu
    have he := L.e_isStarProjection (2 * k + 1) (by omega)
    have hue : L.asc k (k + 1) * L.e (2 * k + 1) = L.asc k (k + 1) := by
      have := L.asc_mul_e k k
      rwa [show k + k + 1 = 2 * k + 1 by omega] at this
    have heu : L.e (2 * k + 1) * star (L.asc k (k + 1)) = star (L.asc k (k + 1)) := by
      have := congrArg star hue
      rwa [star_mul, he.isSelfAdjoint.star_eq] at this
    obtain ⟨z, hz, hz'⟩ := ih (by omega) (mul_mem (mul_mem (star_mem hu0) hx) hu0)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨z₁, hz₁, hze⟩ := L.exists_mem_mul_e_eq' (i := 2 * k) (m := m) (by omega) hz
    have heze : L.e (2 * k + 1) * z * L.e (2 * k + 1) =
        L.cond (2 * k + 2) (m + 1) z₁ * L.e (2 * k + 1) := by
      rw [mul_assoc, ← hze, ← mul_assoc]
      exact L.e_mul_mul_e' (2 * k + 1) (m + 1) (by omega) (by omega) z₁ hz₁
    have hz2 : L.cond (2 * k + 2) (m + 1) z₁ ∈ L.alg (2 * (k + 1)) (m + 1) := L.cond_mem _ _ _
    generalize L.cond (2 * k + 2) (m + 1) z₁ = z₂ at heze hz2
    refine ⟨((L.modulus : ℂ) ^ 2) ^ k • z₂, (L.alg _ _).smul_mem hz2 _, ?_⟩
    have hcu : z₂ * L.asc k (k + 1) = L.asc k (k + 1) * z₂ := by
      have hcomm : ∀ j, j ≤ k + 1 → z₂ * L.asc k j = L.asc k j * z₂ := by
        intro j
        induction j with
        | zero => intro _; rw [asc_zero, one_mul, mul_one]
        | succ j ihj =>
          intro hj
          rw [asc_succ, ← mul_assoc, ihj (by omega), mul_assoc,
            ← L.e_mul_comm_of_mem' (by omega) (by omega) hz2, mul_assoc]
      exact hcomm (k + 1) le_rfl
    rw [L.multiJones_succ_mul_mul, hz', multiJones_succ, smul_mul_smul_comm]
    congr 1
    calc L.asc k (k + 1) * (z * L.multiJones k) * star (L.asc k (k + 1))
        = L.asc k (k + 1) * L.e (2 * k + 1) * (z * L.multiJones k) *
            (L.e (2 * k + 1) * star (L.asc k (k + 1))) := by rw [hue, heu]
      _ = L.asc k (k + 1) * (L.e (2 * k + 1) * z * L.e (2 * k + 1)) * L.multiJones k *
            star (L.asc k (k + 1)) := by
          have := L.e_mul_multiJones_comm k (m := 2 * k + 1) le_rfl
          simp only [mul_assoc]
          rw [← mul_assoc (L.multiJones k) (L.e (2 * k + 1)), ← this, mul_assoc]
      _ = z₂ * L.asc k (k + 1) * L.multiJones k * star (L.asc k (k + 1)) := by
          rw [heze, ← mul_assoc, ← hcu, mul_assoc z₂ (L.asc k (k + 1)) (L.e (2 * k + 1)), hue]
      _ = _ := by simp only [mul_assoc]

/-- The trace against the `k`-step Jones projection on `A (2 k) n` is `λ ^ k` times the trace. -/
theorem tr_multiJones_mul_of_two_mul_le (L : LambdaLattice 𝔄) {k n : ℕ} (hkn : 2 * k ≤ n)
    {z : 𝔄} (hz : z ∈ L.alg k n) :
    L.tr (L.multiJones k * z) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr z := by
  have h1 : L.cond 0 (2 * k) z = L.cond k (2 * k) z := by
    have := L.cond_cond 0 (2 * k) k n (Nat.zero_le k) (by omega) hkn z
    rwa [L.cond_of_mem hz] at this
  rw [L.tr_mul_comm, ← L.tr_cond_mul 0 (2 * k) z _ (L.multiJones_mem k), h1, L.tr_mul_comm,
    L.tr_multiJones_mul (L.cond_mem k (2 * k) z), L.tr_cond]

/-- Right multiplication by the `k`-step Jones projection is injective on `A (2 k) n`. -/
theorem eq_zero_of_mul_multiJones_eq_zero_of_mem (L : LambdaLattice 𝔄) {k n : ℕ}
    (hkn : 2 * k ≤ n) {z : 𝔄} (hz : z ∈ L.alg (2 * k) n) (h : z * L.multiJones k = 0) : z = 0 := by
  have hzk : star z * z ∈ L.alg k n :=
    L.alg_mono _ _ _ _ (by omega) le_rfl (mul_mem (star_mem hz) hz)
  have h1 := L.tr_multiJones_mul_of_two_mul_le hkn hzk
  rw [L.tr_mul_comm, mul_assoc, h, mul_zero, map_zero] at h1
  exact L.eq_zero_of_tr_star_mul_self
    ((mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero k L.inv_modulus_sq_ne_zero))

/-! ### The square of the reflection -/

/-- The square of the reflection differs from the iterated 2-shift by an inner automorphism:
some invertible `z` in `A (2 k) (3 k)` conjugates the one to the other. -/
theorem IsStandard.exists_reflect_reflect {L : LambdaLattice 𝔄} (hst : L.IsStandard) (k : ℕ) :
    ∃ z ∈ L.alg (2 * k) (3 * k), ∃ z' ∈ L.alg (2 * k) (3 * k), z * z' = 1 ∧ z' * z = 1 ∧
      ∀ y ∈ L.alg 0 k, L.reflect (2 * k) (L.reflect k y) = z * L.shift^[k] y * z' := by
  obtain ⟨c, hc, hDD, hDD'⟩ := L.exists_translator_mul_star k k
  have hf := L.multiJones_isStarProjection k
  have hDm := L.translator_mem k k
  have hgm := L.multiJonesAt_mem k k
  rw [show k + 2 * k = 3 * k by omega] at hDm hgm
  have hfm : L.multiJones k ∈ L.alg 0 (3 * k) :=
    L.alg_mono _ _ _ _ le_rfl (by omega) (L.multiJones_mem k)
  have hYall : ∀ y ∈ L.alg 0 k, L.shift^[k] y ∈ L.alg (2 * k) (3 * k) := fun y hy => by
    have h := (iterate_shift_mem_iff (L := L) k).2 hy
    rwa [Nat.zero_add, show k + 2 * k = 3 * k by omega] at h
  have hfz : ∀ w ∈ L.alg (2 * k) (3 * k), L.multiJones k * w = w * L.multiJones k := fun w hw =>
    hst 0 (2 * k) (2 * k) (3 * k) le_rfl (Nat.zero_le _) (by omega) _ (L.multiJones_mem k) w hw
  generalize hD : L.translator k k = D at hDD hDD' hDm
  generalize hg : L.multiJonesAt k k = g at hDD' hgm
  generalize hfk : L.multiJones k = f at hDD hf hfm hfz
  -- the word is carried by `f`
  have hfD : f * D = D := by
    have h0 : star (star (D - f * D)) * star (D - f * D) = 0 := by
      calc star (star (D - f * D)) * star (D - f * D)
          = D * star D - f * (D * star D) - D * star D * f + f * (D * star D) * f := by
            rw [star_star, star_sub, star_mul, hf.isSelfAdjoint.star_eq]
            simp only [sub_mul, mul_sub, mul_assoc]
            abel
        _ = 0 := by
            rw [hDD, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hf.isIdempotentElem.eq,
              hf.isIdempotentElem.eq]
            abel
    exact (sub_eq_zero.1 (star_eq_zero.1 (L.star_mul_self_eq_zero_iff.1 h0))).symm
  have hDf : star D * f = star D := by
    have := congrArg star hfD
    rwa [star_mul, hf.isSelfAdjoint.star_eq] at this
  have hcD : ∀ a, (a * D) * star D = c • (a * f) := fun a => by
    rw [mul_assoc, hDD, mul_smul_comm]
  obtain ⟨z, hz, hzf⟩ := L.exists_multiJones_mul_mul_eq (k := k) (n := 3 * k) (by omega)
    (mul_mem (L.alg_mono _ _ _ _ (Nat.zero_le k) le_rfl hgm) (star_mem hDm))
  rw [hfk] at hzf
  have hz₀ : f * g * star D = z * f := by
    rw [← hzf]
    simp only [mul_assoc]
    rw [hDf]
  have hgs : star g = g := by
    have h : (c • g) = star D * D := hDD'.symm
    have hreal : star (c • g) = c • g := by rw [h, star_mul, star_star]
    have hcc : star c = c := by
      have h2 : star (c • f) = c • f := by rw [← hDD, star_mul, star_star]
      rw [star_smul, hf.isSelfAdjoint.star_eq] at h2
      have h3 : (star c - c) • f = 0 := by rw [sub_smul, h2, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (hfk ▸ L.multiJones_ne_zero k))
    rw [star_smul, hcc] at hreal
    exact smul_right_injective 𝔄 hc hreal
  have hgg : g * g = g := by
    have h1 : (c • g) * (c • g) = c • (c • g) := by
      calc (c • g) * (c • g) = star D * (D * star D) * D := by
            rw [← hDD']
            simp only [mul_assoc]
        _ = c • (c • g) := by
            rw [hDD, mul_smul_comm, smul_mul_assoc, mul_assoc, hfD, ← hDD']
    rw [smul_mul_smul_comm, smul_smul] at h1
    exact smul_right_injective 𝔄 (mul_ne_zero hc hc) h1
  -- `f * g * f = λ ^ k • f`
  have hfgf : f * g * f = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • f := by
    obtain ⟨z₁, hz₁, hz₁f⟩ := L.exists_multiJones_mul_mul_eq (k := k) (n := 3 * k) (by omega)
      (L.alg_mono _ _ _ _ (Nat.zero_le k) le_rfl hgm)
    rw [hfk] at hz₁f
    have hval : z₁ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • (1 : 𝔄) := by
      refine L.eq_of_tr_mul_eq hz₁ ((L.alg _ _).smul_mem (one_mem _) _) fun w hw => ?_
      have hzw : z₁ * w ∈ L.alg k (3 * k) :=
        L.alg_mono _ _ _ _ (by omega) le_rfl (mul_mem hz₁ hw)
      have hwg : w * g ∈ L.alg k (3 * k) :=
        mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl hw) hgm
      have e1 : L.tr (f * (z₁ * w)) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr (z₁ * w) := by
        rw [← hfk, L.tr_multiJones_mul_of_two_mul_le (by omega) hzw]
      have e2 : L.tr (f * (w * g)) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k *
          (((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr w) := by
        rw [← hfk, L.tr_multiJones_mul_of_two_mul_le (by omega) hwg, L.tr_mul_comm w g, ← hg,
          L.tr_multiJonesAt_mul (by rwa [show k + k = 2 * k by omega,
            show k + 2 * k = 3 * k by omega])]
      have e3 : L.tr (f * (z₁ * w)) = L.tr (f * (w * g)) := by
        calc L.tr (f * (z₁ * w)) = L.tr (z₁ * f * w) := by rw [← mul_assoc, hfz z₁ hz₁]
          _ = L.tr (f * g * (f * w)) := by rw [← hz₁f, mul_assoc]
          _ = L.tr (g * (w * f)) := by
              rw [hfz w hw, L.tr_mul_comm, ← mul_assoc, mul_assoc w f f, hf.isIdempotentElem.eq,
                L.tr_mul_comm]
          _ = L.tr (f * (w * g)) := by rw [L.tr_mul_comm, ← hfz w hw, mul_assoc]
      rw [e1, e2] at e3
      rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
      exact mul_left_cancel₀ (pow_ne_zero k L.inv_modulus_sq_ne_zero) e3
    rw [hz₁f, hval, smul_mul_assoc, one_mul]
  -- `z` is invertible
  have hzz : z * star z = (c * ((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • (1 : 𝔄) := by
    refine sub_eq_zero.1 (L.eq_zero_of_mul_multiJones_eq_zero_of_mem (k := k) (by omega)
      (sub_mem (mul_mem hz (star_mem hz)) ((L.alg _ _).smul_mem (one_mem _) _)) ?_)
    have hfzs : f * star z = star z * f := hfz _ (star_mem hz)
    have hgDDg : (f * g * star D) * (D * g * f) = (c * ((L.modulus : ℂ)⁻¹ ^ 2) ^ k) • f := by
      have hggg : f * g * g * g * f = f * g * f := by
        rw [mul_assoc f g g, hgg, mul_assoc f g g, hgg]
      calc (f * g * star D) * (D * g * f) = f * g * (star D * D) * g * f := by
            simp only [mul_assoc]
        _ = c • (f * g * g * g * f) := by
            rw [hDD']
            simp only [mul_smul_comm, smul_mul_assoc]
        _ = _ := by rw [hggg, hfgf, smul_smul]
    have hzf' : D * g * f = f * star z := by
      have := congrArg star hz₀
      rw [star_mul, star_mul, star_mul, star_star, hgs, hf.isSelfAdjoint.star_eq] at this
      rw [mul_assoc]
      exact this
    rw [hfk, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul, ← hgDDg, hz₀, hzf',
      mul_assoc z f (f * star z), ← mul_assoc f f, hf.isIdempotentElem.eq, hfzs, mul_assoc]
  have hr : (c * ((L.modulus : ℂ)⁻¹ ^ 2) ^ k) ≠ 0 :=
    mul_ne_zero hc (pow_ne_zero k L.inv_modulus_sq_ne_zero)
  generalize c * ((L.modulus : ℂ)⁻¹ ^ 2) ^ k = r at hzz hr
  have hz' : r⁻¹ • star z ∈ L.alg (2 * k) (3 * k) := (L.alg _ _).smul_mem (star_mem hz) _
  have hzi : z * (r⁻¹ • star z) = 1 := by
    rw [mul_smul_comm, hzz, smul_smul, inv_mul_cancel₀ hr, one_smul]
  generalize r⁻¹ • star z = z' at hz' hzi
  have hzi' : z' * z = 1 := by
    have := L.alg_finite (2 * k) (3 * k)
    let m : L.alg (2 * k) (3 * k) →ₗ[ℂ] L.alg (2 * k) (3 * k) :=
      LinearMap.mulRight ℂ (⟨z, hz⟩ : L.alg (2 * k) (3 * k))
    have hm : Function.Injective m := by
      refine (injective_iff_map_eq_zero m).2 fun a ha => Subtype.ext ?_
      have h : (a : 𝔄) * z = 0 := congrArg Subtype.val ha
      show (a : 𝔄) = 0
      rw [← mul_one (a : 𝔄), ← hzi, ← mul_assoc, h, zero_mul]
    obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hm) 1
    have h : (a : 𝔄) * z = 1 := congrArg Subtype.val ha
    have haz : (a : 𝔄) = z' := by
      rw [← mul_one (a : 𝔄), ← hzi, ← mul_assoc, h, one_mul]
    rwa [haz] at h
  refine ⟨z, hz, z', hz', hzi, hzi', fun y hy => ?_⟩
  obtain ⟨a, ha, hag⟩ := L.exists_mem_mul_multiJonesAt_eq (i := k) (k := k)
    (L.alg_mono k (2 * k) k (k + 2 * k) le_rfl (by omega) (L.reflect_mem_alg k y))
  rw [show k + k = 2 * k by omega, show k + 2 * k = 3 * k by omega] at ha
  rw [hg] at hag
  have hsq : L.reflect (2 * k) (L.reflect k y) = a := by
    refine L.reflect_eq_of_mul_eq (L.alg_mono _ _ _ _ le_rfl (by omega) ha) ?_
    have hF := L.multiJonesAt_mul_multiJones k k
    rw [hg, show k + k = 2 * k by omega] at hF
    rw [← hF, ← mul_assoc, hag, mul_assoc]
  rw [hsq]
  have hY := hYall y hy
  have hfw : f * L.reflect k y = f * y := by
    have h := congrArg star (L.reflect_mul_multiJones (L.mem_alg_two_mul (star_mem hy)))
    rwa [star_mul, star_mul, hst.reflect_star hy, star_star, star_star, L.star_multiJones,
      hfk] at h
  have hygc : y * g = g * y := by
    have := hst 0 k k (3 * k) le_rfl (Nat.zero_le k) (by omega) y hy g hgm
    exact this
  have hzD : z * D = c • (f * g) := by
    calc z * D = z * f * D := by rw [mul_assoc, hfD]
      _ = f * g * (star D * D) := by rw [← hz₀]; simp only [mul_assoc]
      _ = _ := by rw [hDD', mul_smul_comm, mul_assoc, hgg]
  have hint : a * z = z * L.shift^[k] y := by
    refine sub_eq_zero.1 (L.eq_zero_of_mul_multiJones_eq_zero_of_mem (k := k) (by omega)
      (sub_mem (mul_mem ha hz) (mul_mem hz hY)) ?_)
    rw [hfk]
    have hDy : L.shift^[k] y * D = D * y := hD ▸ hst.iterate_shift_mul_translator k k hy
    have key : (a * z - z * L.shift^[k] y) * D = 0 := by
      rw [sub_mul, sub_eq_zero, mul_assoc a, hzD, mul_smul_comm, mul_assoc z, hDy, ← mul_assoc z D,
        hzD, smul_mul_assoc]
      congr 1
      calc a * (f * g) = f * (a * g) := by rw [← mul_assoc, ← hfz a ha, mul_assoc]
        _ = f * y * g := by rw [hag, ← mul_assoc, hfw]
        _ = f * g * y := by rw [mul_assoc, hygc, mul_assoc]
    have := hcD (a * z - z * L.shift^[k] y)
    rw [key, zero_mul] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hc
  calc a = a * (z * z') := by rw [hzi, mul_one]
    _ = z * L.shift^[k] y * z' := by rw [← mul_assoc, hint]

end LambdaLattice
