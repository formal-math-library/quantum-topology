import Canon.Lemmas.JonesApproximation.PurePhaseWord
import Canon.Lemmas.UnitaryApprox.CompileExp

/-!
# Block words of gates with exponential accuracy

The block words of `Canon.Lemmas.JonesApproximation.BlockWord` and the pure block words of
`Canon.Lemmas.JonesApproximation.PurePhaseWord`, with the accuracy `2 ^ (-m)` in place of `1 / m`,
in time polynomial in `m`: the same proofs over `UnitaryApprox.exists_polyTime_word_exp`.

## Main results

* `JonesApproximation.exists_polyTime_blockWord_exp`: a braid word on the strands of a block
  whose matrix in the path model is within `2 ^ (-m)` of the matrix `Uhat g` of a gate `g`.
* `JonesApproximation.exists_polyTime_blockWords_exp`: the same for a family of gates.
* `JonesApproximation.exists_polyTime_blockWord_phaseGate_pure_exp`: pure block words for the
  gate `diag(1, z)`, for an algebraic number `z` of absolute value one.
-/

namespace JonesApproximation

open JonesRep Matrix UnitaryApprox Complexity

/-- **Block words with exponential accuracy.** Let `k ≥ 5`, `k ≠ 6`, and let `g` be a unitary
matrix on `j` qubits whose entries are approximated in polynomial time. Then some function
computed in time polynomial in `m`, given in unary, sends `m` to a braid word on the
`4 (j + 2)` strands of a block of `j + 2` qubits whose matrix in the path model is within
`2 ^ (-m)` of the special unitary matrix `Uhat g`, in the Frobenius distance. -/
theorem exists_polyTime_blockWord_exp {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {j : ℕ}
    (g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin j → Bool) ℂ)
    (hgc : ∀ a b, IsApproxComputable (g a b)) :
    ∃ comp : ℕ → List (Fin (4 * (j + 2) - 1) × Bool),
      PolyTime (fun l : List Unit => comp l.length) ∧
        ∀ m : ℕ, ∑ P, ∑ P', Complex.normSq
          ((wordMatrix k (4 * (j + 2)) 1 (comp m) - Uhat (r := k) (by omega) g) P P') ≤
            (1 / 2 ^ m : ℝ) ^ 2 := by
  have hk4 : 4 ≤ k := by omega
  have := nontrivial_path_block hk4 j
  obtain ⟨comp, hcomp, hclose⟩ := exists_polyTime_word_exp
    (fun a : Fin (4 * (j + 2) - 1) × Bool => wordMatrix k (4 * (j + 2)) 1 [a])
    (fun a => wordMatrix_mem_unitaryGroup [a]) (fun a => (a.1, !a.2))
    (fun a => wordMatrix_singleton_not a) (N := 4 * k) (by omega) det_wordMatrix_singleton_pow
    (fun U hU => mem_closure_range_wordMatrix_singleton h5 h6 (fun _ => by omega) 1 hU)
    (fun a P P' => isApproxComputable_wordMatrix_singleton a P P')
    (Uhat_mem_specialUnitaryGroup hk4 hg)
    (fun P P' => Uhat_apply_induction hk4 g isApproxComputable_zero isApproxComputable_one hgc
      (fun x y => (hgc x y).star) P P')
  refine ⟨comp, hcomp, fun m => ?_⟩
  rw [wordMatrix_eq_prod]
  exact hclose m

/-- **Block words of a family of gates with exponential accuracy.** Let `k ≥ 5`, `k ≠ 6`, and
let `G` be a family of gates whose entries are approximated in polynomial time. Then for every
gate of the family some function computed in time polynomial in `m`, given in unary, sends `m`
to a braid word on the strands of a block whose matrix in the path model is within `2 ^ (-m)`
of the matrix `Uhat` of the gate, in the Frobenius distance. -/
theorem exists_polyTime_blockWords_exp {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {ι : Type}
    (G : ι → Quantum.Gate) (hG : ∀ i a b, IsApproxComputable ((G i).2.1 a b)) :
    ∃ comp : ∀ i, ℕ → List (Fin (4 * ((G i).1 + 2) - 1) × Bool),
      (∀ i, PolyTime fun l : List Unit => comp i l.length) ∧
        ∀ i (m : ℕ), ∑ P, ∑ P', Complex.normSq
          ((wordMatrix k (4 * ((G i).1 + 2)) 1 (comp i m) -
            Uhat (r := k) (by omega) (G i).2.1) P P') ≤ (1 / 2 ^ m : ℝ) ^ 2 := by
  choose comp hcomp hclose using fun i =>
    exists_polyTime_blockWord_exp h5 h6 (G i).2.1 (G i).2.2 (hG i)
  exact ⟨comp, hcomp, hclose⟩

/-- **Pure block words for a phase gate with exponential accuracy.** For an algebraic number `z`
of absolute value one there are braid words on the twelve strands of a block of three qubits,
computed in time polynomial in `m` (given in unary), whose matrices in the path model lie within
Frobenius distance `2 ^ (-m)` of the target matrix of the gate `diag(1, z)` and whose strands all
come back to their positions. -/
theorem exists_polyTime_blockWord_phaseGate_pure_exp {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {z : ℂ}
    (hz : ‖z‖ = 1) (hza : IsAlgebraic ℤ z) :
    ∃ lw : ℕ → List (Fin (4 * (1 + 2) - 1) × Bool),
      PolyTime (fun l : List Unit => lw l.length) ∧
        (∀ m : ℕ, ∑ P, ∑ P', Complex.normSq
          ((wordMatrix k (4 * (1 + 2)) 1 (lw m) - Uhat (r := k) (by omega) (phaseGate z)) P P') ≤
            (1 / 2 ^ m : ℝ) ^ 2) ∧
        ∀ m, Braid.platPerm ((lw m).map fun x => x.1.val) = 1 := by
  -- a root of `z` whose order is the number of the permutations of the strands
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (4 * (1 + 2) - 1 + 1).factorial := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Nat.factorial_pos _
  obtain ⟨z₁, hz₁⟩ := IsAlgClosed.exists_pow_nat_eq z hE0
  have hz₁n : ‖z₁‖ = 1 := by
    have h : ‖z₁‖ ^ E = 1 := by rw [← norm_pow, hz₁, hz]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hE0.ne').1 h
  have hz₁a : IsAlgebraic ℤ z₁ := IsAlgebraic.of_pow hE0 (hz₁ ▸ hza)
  have hz₁c : ∀ a b, IsApproxComputable (phaseGate z₁ a b) := fun a b => by
    unfold phaseGate
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact IsApproxComputable.of_isAlgebraic (Complex.isAlgebraic_re_of_isAlgebraic hz₁a)
        (Complex.isAlgebraic_im_of_isAlgebraic hz₁a)
    · exact isApproxComputable_one
    · exact isApproxComputable_zero
  obtain ⟨comp, hcomp, herr⟩ := exists_polyTime_blockWord_exp h5 h6 (phaseGate z₁)
    (phaseGate_mem_unitaryGroup hz₁n) hz₁c
  -- the accuracy `2 ^ (-(m + 2 E))` of every copy gives `2 ^ (-m)` for the `E` copies
  have hE2 : 2 * (E : ℝ) ≤ 2 ^ (2 * E) := by
    have h : 2 * E ≤ 2 ^ (2 * E) := Nat.lt_two_pow_self.le
    exact_mod_cast h
  refine ⟨fun m => (List.replicate E (comp (1 * m + 2 * E))).flatten, ?_, fun m => ?_,
    fun m => ?_⟩
  · refine polyTime_flatten_replicate E ?_
    exact (hcomp.comp (polyTime_replicate_mul_add 1 (2 * E))).congr fun l => by
      rw [List.length_replicate]
  · have hE0' : (0 : ℝ) < E := Nat.cast_pos.2 hE0
    have h1 := herr (1 * m + 2 * E)
    have hη : Real.sqrt (∑ P, ∑ P', Complex.normSq ((wordMatrix k (4 * (1 + 2)) 1
        (comp (1 * m + 2 * E)) - Uhat (r := k) (by omega) (phaseGate z₁)) P P')) ≤
        1 / 2 ^ (1 * m + 2 * E) := by
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_sq (by positivity)]
    have hle : 2 * (E : ℝ) * (1 / 2 ^ (1 * m + 2 * E)) ≤ 1 / 2 ^ m := by
      rw [one_mul, pow_add, one_div, one_div, mul_inv, ← mul_assoc, mul_comm (2 * (E : ℝ)),
        mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact hE2
    have h2 := sqrt_sum_normSq_prod_map_sub_prod_map_le_mul
      (M := fun _ : Unit => Uhat (r := k) (by omega) (phaseGate z₁))
      (N := fun _ : Unit => wordMatrix k (4 * (1 + 2)) 1 (comp (1 * m + 2 * E)))
      (fun _ => (Matrix.mem_specialUnitaryGroup_iff.1
        (Uhat_mem_specialUnitaryGroup _ (phaseGate_mem_unitaryGroup hz₁n))).1)
      (fun _ => hη) (List.replicate E ()) (by positivity) (by
        rw [List.length_replicate]
        refine hle.trans ?_
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ one_le_two)
    rw [List.map_replicate, List.map_replicate, List.prod_replicate, List.prod_replicate,
      List.length_replicate, Uhat_phaseGate_pow, hz₁, ← wordMatrix_flatten_replicate] at h2
    have h3 := (Real.sqrt_le_left (by positivity)).1 (h2.trans hle)
    exact h3
  · rw [List.map_flatten, List.map_replicate, platPerm_flatten_replicate, hE,
      platPerm_pow_factorial]

end JonesApproximation
