import Canon.Lemmas.Braid.PlatOrientation
import Canon.Lemmas.JonesApproximation.BlockWord
import Canon.Lemmas.JonesApproximation.StrandPerm

/-!
# Pure block words for a phase gate

The block words of `Canon.Lemmas.JonesApproximation.BlockWord` for the gate `diag(1, z)` need not
be pure braids. This file makes them pure: for an algebraic number `z` of absolute value one it
takes a root `z₁` of `z` of order `12!`, the order of the group of the permutations of the twelve
strands of the block, and repeats `12!` times a block word for `diag(1, z₁)`. The matrix of the
result is the power of the matrix of the block word, which is close to the power of the target
(`JonesApproximation.Uhat_phaseGate_pow`), and its permutation is the power of the permutation of
the block word, the identity.

## Main results

* `JonesApproximation.codeUnitary_mul`, `JonesApproximation.codeUnitary_pow`: the matrix on walks
  attached to a matrix on bit strings is multiplicative.
* `JonesApproximation.exists_polyTime_blockWord_phaseGate_pure`: pure block words, computed in
  polynomial time, for the gate `diag(1, z)`.
-/

namespace JonesApproximation

open JonesRep Matrix UnitaryApprox Complexity

variable {r K : ℕ}

/-- The matrix on walks attached to the identity matrix on bit strings is the identity. -/
theorem codeUnitary_one (hr : 4 ≤ r) :
    codeUnitary hr (1 : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ) = 1 := by
  unfold codeUnitary
  have h : ((1 : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ).map star) = 1 := by
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  rw [h, Matrix.fromBlocks_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- The matrix on walks attached to a product of matrices on bit strings is the product of the
matrices on walks. -/
theorem codeUnitary_mul (hr : 4 ≤ r) (a b : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ) :
    codeUnitary hr (a * b) = codeUnitary hr a * codeUnitary hr b := by
  unfold codeUnitary
  have h : (a * b).map star = a.map star * b.map star :=
    Matrix.map_mul (f := starRingEnd ℂ)
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, h]
  simp

/-- The matrix on walks attached to a power of a matrix on bit strings is the power of the
matrix on walks. -/
theorem codeUnitary_pow (hr : 4 ≤ r) (a : Matrix (Fin (K + 2) → Bool) (Fin (K + 2) → Bool) ℂ)
    (N : ℕ) : codeUnitary hr (a ^ N) = codeUnitary hr a ^ N := by
  induction N with
  | zero => rw [pow_zero, pow_zero, codeUnitary_one]
  | succ N ih => rw [pow_succ, pow_succ, codeUnitary_mul, ih]

/-- The power of the target matrix of the gate `diag(1, z)` is the target matrix of the gate
`diag(1, z ^ N)`. -/
theorem Uhat_phaseGate_pow (hr : 4 ≤ r) (z : ℂ) (N : ℕ) :
    Uhat hr (phaseGate z) ^ N = Uhat hr (phaseGate (z ^ N)) := by
  unfold Uhat
  rw [← codeUnitary_pow, placeGate_phaseGate, placeGate_phaseGate, Matrix.diagonal_pow]
  congr 2
  funext y
  rw [Pi.pow_apply]
  split_ifs
  · rfl
  · rw [one_pow]

/-- The matrix of the word made of `N` copies of a word is the `N`-th power of its matrix. -/
theorem wordMatrix_flatten_replicate {n ℓ : ℕ} (N : ℕ) (w : List (Fin (n - 1) × Bool)) :
    wordMatrix r n ℓ (List.replicate N w).flatten = wordMatrix r n ℓ w ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.replicate_succ, List.flatten_cons, wordMatrix_append, ih, pow_succ']

/-- The word made of a fixed number of copies of a word computed in polynomial time is computed
in polynomial time. -/
theorem polyTime_flatten_replicate {γ α : Type} [PCode γ] [PCode α] (N : ℕ) {f : γ → List α}
    (hf : PolyTime f) : PolyTime fun c => (List.replicate N (f c)).flatten := by
  induction N with
  | zero => exact polyTime_const []
  | succ N ih =>
    exact (hf.append ih).congr fun c => by rw [List.replicate_succ, List.flatten_cons]

/-- **Pure block words for a phase gate.** For an algebraic number `z` of absolute value one
there are braid words on the twelve strands of a block of three qubits, computed in time
polynomial in `m` (given in unary), whose matrices in the path model lie within Frobenius
distance `1 / m` of the target matrix of the gate `diag(1, z)` and whose strands all come back to
their positions. -/
theorem exists_polyTime_blockWord_phaseGate_pure {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {z : ℂ}
    (hz : ‖z‖ = 1) (hza : IsAlgebraic ℤ z) :
    ∃ lw : ℕ → List (Fin (4 * (1 + 2) - 1) × Bool),
      PolyTime (fun l : List Unit => lw l.length) ∧
        (∀ m : ℕ, 1 ≤ m → ∑ P, ∑ P', Complex.normSq
          ((wordMatrix k (4 * (1 + 2)) 1 (lw m) - Uhat (r := k) (by omega) (phaseGate z)) P P') ≤
            1 / (m : ℝ) ^ 2) ∧
        ∀ m, Braid.platPerm ((lw m).map fun x => x.1.val) = 1 := by
  -- a root of `z` whose order is the number of the permutations of the strands
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (4 * (1 + 2) - 1 + 1).factorial := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Nat.factorial_pos _
  obtain ⟨z₁, hz₁⟩ := IsAlgClosed.exists_pow_nat_eq z hE0
  have hz₁n : ‖z₁‖ = 1 := by
    have h : ‖z₁‖ ^ E = 1 := by rw [← norm_pow, hz₁, hz]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hE0.ne').1 h
  have hz₁a : IsAlgebraic ℤ z₁ := IsAlgebraic.of_pow hE0 (hz₁ ▸ hza)
  obtain ⟨comp, hcomp, herr⟩ := exists_polyTime_blockWord_phaseGate h5 h6 hz₁n
    (IsApproxComputable.of_isAlgebraic (Complex.isAlgebraic_re_of_isAlgebraic hz₁a)
      (Complex.isAlgebraic_im_of_isAlgebraic hz₁a))
  refine ⟨fun m => (List.replicate E (comp (2 * E * m + 0))).flatten, ?_, fun m hm => ?_,
    fun m => ?_⟩
  · refine polyTime_flatten_replicate E ?_
    exact (hcomp.comp (polyTime_replicate_mul_add (2 * E) 0)).congr fun l => by
      rw [List.length_replicate]
  · have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hE0' : (0 : ℝ) < E := Nat.cast_pos.2 hE0
    have hpos : 1 ≤ 2 * E * m + 0 := by
      have := Nat.mul_pos (Nat.mul_pos Nat.two_pos hE0) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      omega
    have h1 := herr (2 * E * m + 0) hpos
    have hη : Real.sqrt (∑ P, ∑ P', Complex.normSq ((wordMatrix k (4 * (1 + 2)) 1
        (comp (2 * E * m + 0)) - Uhat (r := k) (by omega) (phaseGate z₁)) P P')) ≤
        1 / (2 * (E : ℝ) * m) := by
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [one_div, ← inv_pow, Real.sqrt_sq (by positivity)]
      push_cast
      rw [add_zero, one_div]
    have h2 := sqrt_sum_normSq_prod_map_sub_prod_map_le_mul
      (M := fun _ : Unit => Uhat (r := k) (by omega) (phaseGate z₁))
      (N := fun _ : Unit => wordMatrix k (4 * (1 + 2)) 1 (comp (2 * E * m + 0)))
      (fun _ => (Matrix.mem_specialUnitaryGroup_iff.1
        (Uhat_mem_specialUnitaryGroup _ (phaseGate_mem_unitaryGroup hz₁n))).1)
      (fun _ => hη) (List.replicate E ()) (by positivity) (by
        rw [List.length_replicate]
        have e : 2 * (E : ℝ) * (1 / (2 * (E : ℝ) * m)) = 1 / m := by
          field_simp
        rw [e, div_le_one hm0]
        exact_mod_cast hm)
    rw [List.map_replicate, List.map_replicate, List.prod_replicate, List.prod_replicate,
      List.length_replicate, Uhat_phaseGate_pow, hz₁, ← wordMatrix_flatten_replicate] at h2
    have e : 2 * (E : ℝ) * (1 / (2 * (E : ℝ) * m)) = 1 / m := by
      field_simp
    rw [e] at h2
    have h3 := (Real.sqrt_le_left (by positivity)).1 h2
    rwa [one_div, inv_pow, ← one_div] at h3
  · rw [List.map_flatten, List.map_replicate, platPerm_flatten_replicate, hE,
      platPerm_pow_factorial]

end JonesApproximation
