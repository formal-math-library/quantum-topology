/-
The principal triple of the special unitary group in every dimension.
-/
import Canon.Lemmas.FurtherTheory.PrincipalTriple.SpecialUnitary

/-!
# The spin triples

The representation of `su(2)` of spin `m / 2` on `ℂ ^ (m + 1)`, in an orthonormal basis of weight
vectors, is a principal triple of `SU(m + 1)`.

## Main results

* `FurtherTheory.PrincipalTriple.spinTriple m`: the three matrices.
* `FurtherTheory.PrincipalTriple.isPrincipalTriple_spinTriple`: they are a principal triple.
-/

open Module Matrix Gauge
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

namespace FurtherTheory.PrincipalTriple

section OfRaise

variable {n : Type*} [Fintype n] [DecidableEq n] (H e : Matrix n n ℂ)

/-- The triple `t₁, t₂, t₃` with `t₁ + i t₂ = e` and `i t₃ = H`, for `H` Hermitian. -/
def ofRaise : Fin 3 → Matrix n n ℂ :=
  ![(1 / 2 : ℂ) • (e - eᴴ), (-Complex.I / 2) • (e + eᴴ), -Complex.I • H]

variable {H e}

omit [Fintype n] [DecidableEq n] in
theorem ofRaise_add : ofRaise H e 0 + Complex.I • ofRaise H e 1 = e := by
  simp only [ofRaise, Matrix.cons_val, smul_smul]
  rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
  module

/-- The relations of `su(2)` for the triple. -/
theorem ofRaise_relations (hH : Hᴴ = H) (he : H * e - e * H = e)
    (hc : e * eᴴ - eᴴ * e = (2 : ℂ) • H) :
    ofRaise H e 0 * ofRaise H e 1 - ofRaise H e 1 * ofRaise H e 0 = ofRaise H e 2 ∧
      ofRaise H e 1 * ofRaise H e 2 - ofRaise H e 2 * ofRaise H e 1 = ofRaise H e 0 ∧
      ofRaise H e 2 * ofRaise H e 0 - ofRaise H e 0 * ofRaise H e 2 = ofRaise H e 1 := by
  have hf : H * eᴴ - eᴴ * H = -eᴴ := by
    have h := congrArg conjTranspose he
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH] at h
    rw [← neg_inj.2 h]
    abel
  simp only [ofRaise, Matrix.cons_val, smul_mul_assoc, mul_smul_comm, smul_smul]
  generalize eᴴ = f at *
  refine ⟨?_, ?_, ?_⟩
  · have h : (e - f) * (e + f) - (e + f) * (e - f) = (2 : ℂ) • (2 : ℂ) • H := by
      rw [← hc]
      simp only [mul_add, mul_sub, add_mul, sub_mul]
      module
    rw [mul_comm (-Complex.I / 2), ← smul_sub, h, smul_smul, smul_smul]
    congr 1
    ring
  · have h : (e + f) * H - H * (e + f) = f - e := by
      calc (e + f) * H - H * (e + f) = -(H * e - e * H) - (H * f - f * H) := by
            simp only [mul_add, add_mul]; abel
        _ = f - e := by rw [he, hf]; abel
    rw [mul_comm (-Complex.I), ← smul_sub, h, show -Complex.I / 2 * -Complex.I = -(1 / 2) by
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I]
    module
  · have h : H * (e - f) - (e - f) * H = e + f := by
      calc H * (e - f) - (e - f) * H = (H * e - e * H) - (H * f - f * H) := by
            simp only [mul_sub, sub_mul]; abel
        _ = e + f := by rw [he, hf]; abel
    rw [mul_comm (-Complex.I), ← smul_sub, h]
    congr 1
    ring

/-- The triple lies in the Lie algebra of the special unitary group. -/
theorem ofRaise_mem (hH : Hᴴ = H) (hHtr : H.trace = 0) (hetr : e.trace = 0) (a : Fin 3) :
    ofRaise H e a ∈ lieAlgebra (specialUnitaryGroup n ℂ) := by
  refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ?_
  fin_cases a
  · refine ⟨?_, ?_⟩
    · simp only [ofRaise, Matrix.cons_val, Fin.zero_eta, conjTranspose_smul, conjTranspose_sub,
        conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
      module
    · simp [ofRaise, hetr, trace_conjTranspose]
  · refine ⟨?_, ?_⟩
    · simp only [ofRaise, Matrix.cons_val, Fin.mk_one, conjTranspose_smul, conjTranspose_add,
        conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_neg, Complex.conj_I,
        Complex.conj_ofNat]
      module
    · simp [ofRaise, hetr, trace_conjTranspose]
  · refine ⟨?_, ?_⟩
    · simp [ofRaise, hH]
    · simp [ofRaise, hHtr]

end OfRaise

/-! ### The spin representations -/

/-- The raising matrix of spin `m / 2`: it carries the basis vector `j` to `√(j (m + 1 - j))` times
the basis vector `j - 1`. -/
def spinRaise (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j then (√((j : ℕ) * (m + 1 - (j : ℕ))) : ℂ) else 0

/-- The diagonal matrix of the weights `m / 2, m / 2 - 1, …, -m / 2`. -/
def spinWeight (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  diagonal fun i => (m / 2 - (i : ℕ) : ℂ)

variable {m : ℕ}

theorem spinRaise_apply (i j : Fin (m + 1)) : spinRaise m i j =
    if (i : ℕ) + 1 = j then (√((j : ℕ) * (m + 1 - (j : ℕ))) : ℂ) else 0 := rfl

theorem sqrt_mul_self_cast (j : Fin (m + 1)) :
    (√((j : ℕ) * (m + 1 - (j : ℕ))) : ℂ) * √((j : ℕ) * (m + 1 - (j : ℕ))) =
      (j : ℕ) * (m + 1 - (j : ℕ)) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
  · push_cast
    rfl
  · have h : ((j : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (Nat.le_of_lt_succ j.2)
    have h' : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    nlinarith

theorem spinWeight_commutator :
    spinWeight m * spinRaise m - spinRaise m * spinWeight m = spinRaise m := by
  ext i j
  rw [Matrix.sub_apply, spinWeight, diagonal_mul, mul_diagonal, spinRaise_apply]
  split_ifs with h
  · rw [← h]
    push_cast
    ring
  · simp

theorem spinRaise_mul_conjTranspose :
    spinRaise m * (spinRaise m)ᴴ = diagonal fun i : Fin (m + 1) => ((i : ℕ) + 1 : ℂ) * (m - (i : ℕ)) := by
  ext i j
  rw [mul_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq]
    by_cases h : (i : ℕ) + 1 < m + 1
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
      · rw [conjTranspose_apply, spinRaise_apply, if_pos rfl, Complex.star_def, Complex.conj_ofReal,
          sqrt_mul_self_cast]
        push_cast
        ring
      · intro k _ hk
        rw [spinRaise_apply, if_neg fun h' => hk (Fin.ext h'.symm), zero_mul]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · have h1 : (i : ℕ) = m := by have := i.2; omega
      rw [Finset.sum_eq_zero fun k _ => ?_, h1, sub_self, mul_zero]
      rw [spinRaise_apply, if_neg (by have := k.2; omega), zero_mul]
  · rw [diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [conjTranspose_apply, spinRaise_apply, spinRaise_apply]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (by omega)) hij
    all_goals simp

theorem conjTranspose_mul_spinRaise :
    (spinRaise m)ᴴ * spinRaise m = diagonal fun i : Fin (m + 1) => ((i : ℕ) : ℂ) * (m + 1 - (i : ℕ)) := by
  ext i j
  rw [mul_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [h, Finset.sum_eq_zero fun k _ => ?_, Nat.cast_zero, zero_mul]
      rw [conjTranspose_apply, spinRaise_apply, if_neg (by omega), star_zero, zero_mul]
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by have := i.2; omega⟩]
      · rw [conjTranspose_apply, spinRaise_apply, if_pos (Nat.sub_add_cancel h), Complex.star_def,
          Complex.conj_ofReal, sqrt_mul_self_cast]
      · intro k _ hk
        rw [conjTranspose_apply, spinRaise_apply, if_neg fun h' => hk (Fin.ext (by simp; omega)),
          star_zero, zero_mul]
      · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [conjTranspose_apply, spinRaise_apply, spinRaise_apply]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (by omega)) hij
    all_goals simp

theorem spinRaise_commutator :
    spinRaise m * (spinRaise m)ᴴ - (spinRaise m)ᴴ * spinRaise m = (2 : ℂ) • spinWeight m := by
  rw [spinRaise_mul_conjTranspose, conjTranspose_mul_spinRaise, diagonal_sub, spinWeight,
    ← diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem trace_spinWeight : (spinWeight m).trace = 0 := by
  have h := Finset.sum_range_id_mul_two (m + 1)
  rw [Nat.add_sub_cancel] at h
  have h' : (∑ i ∈ Finset.range (m + 1), (i : ℂ)) * 2 = (m + 1) * m := by
    have h1 := congrArg (Nat.cast (R := ℂ)) h
    push_cast at h1
    exact h1
  rw [spinWeight, trace_diagonal, Fin.sum_univ_eq_sum_range (fun i : ℕ => (m / 2 - i : ℂ)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linear_combination (-1 / 2 : ℂ) * h'

theorem trace_spinRaise : (spinRaise m).trace = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [diag_apply, spinRaise_apply, if_neg (by omega)]

/-- The last basis vector is cyclic for the raising matrix. -/
theorem span_spinRaise : Submodule.span ℂ (Set.range fun k : ℕ =>
    spinRaise m ^ k *ᵥ (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℂ)) = ⊤ := by
  set W := Submodule.span ℂ (Set.range fun k : ℕ =>
    spinRaise m ^ k *ᵥ (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℂ))
  have hstab : ∀ v ∈ W, spinRaise m *ᵥ v ∈ W := fun v hv => by
    refine (Submodule.span_le (p := W.comap (spinRaise m).mulVecLin)).2 ?_ hv
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨k + 1, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, ← pow_succ']
  have hmem : ∀ k ≤ m, ∀ i : Fin (m + 1), (i : ℕ) + k = m →
      (Pi.single i 1 : Fin (m + 1) → ℂ) ∈ W := fun k => by
    induction k with
    | zero =>
      intro _ i hi
      obtain rfl : i = Fin.last m := Fin.ext hi
      exact Submodule.subset_span ⟨0, (congrArg (· *ᵥ _) (pow_zero _)).trans (one_mulVec _)⟩
    | succ k ih =>
      intro hk i hi
      have hj := ih (by omega) ⟨(i : ℕ) + 1, by omega⟩ (by simp; omega)
      set j : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have h1 : spinRaise m *ᵥ (Pi.single j 1 : Fin (m + 1) → ℂ) =
          (√((j : ℕ) * (m + 1 - (j : ℕ))) : ℂ) • Pi.single i 1 := by
        ext l
        rw [mulVec_single_one, col_apply, spinRaise_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne l i with rfl | hl
        · simp [j]
        · rw [Pi.single_eq_of_ne hl, mul_zero, if_neg fun h => hl (Fin.ext (by simp [j] at h; omega))]
      have h2 : (√((j : ℕ) * (m + 1 - (j : ℕ))) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
        have h3 : ((j : ℕ) : ℝ) + k = m := by
          have : (j : ℕ) + k = m := by simp [j]; omega
          exact_mod_cast this
        have h4 : (0 : ℝ) < (j : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
        have h5 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        nlinarith
      have h3 := W.smul_mem (√((j : ℕ) * (m + 1 - (j : ℕ))) : ℂ)⁻¹ (hstab _ hj)
      rwa [h1, smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
  refine eq_top_iff.2 fun v _ => ?_
  rw [pi_eq_sum_univ' v]
  refine W.sum_mem fun i _ => W.smul_mem _ ?_
  convert hmem (m - i) (by omega) i (by omega) using 1

/-- The standard basis of `su(2)` in the representation of spin `m / 2`. -/
def spinTriple (m : ℕ) : Fin 3 → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  ofRaise (spinWeight m) (spinRaise m)

/-- The triple of spin `m / 2` is a principal triple of `SU(m + 1)`. -/
theorem isPrincipalTriple_spinTriple (m : ℕ) :
    IsPrincipalTriple (specialUnitaryGroup (Fin (m + 1)) ℂ) (spinTriple m) := by
  have hH : (spinWeight m)ᴴ = spinWeight m := by
    rw [spinWeight, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  refine ⟨ofRaise_mem hH trace_spinWeight trace_spinRaise,
    ofRaise_relations hH spinWeight_commutator spinRaise_commutator, fun x hx => ?_⟩
  rw [spinTriple, ofRaise_add]
  exact (finrank_le_of_cyclic span_spinRaise).trans
    (card_sub_one_le_finrank (mem_span_lieAlgebra_specialUnitaryGroup_iff.1 hx))

end FurtherTheory.PrincipalTriple

end
