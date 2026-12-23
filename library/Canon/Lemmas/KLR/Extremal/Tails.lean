import Canon.Lemmas.KLR.Extremal.Loops
import Canon.Lemmas.KLR.TailIdem

/-!
# Strands of one label at the right end

The sum of the sequences that end in some copies of one label is an idempotent. The crossings of the
strands with this label commute with it.

## Main definitions

* `KLR.Extremal.EndsIn`: the sequences that end in copies of a label.

## Main results

* `KLR.Extremal.dotAt_mul_tau_mul_tailIdem`: dots and crossings of these strands.
* `KLR.Extremal.juxtFirst_tailIdem`: one more strand at the right end.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

variable {I k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I} {i : I}

/-- The last `m` labels of a sequence are `i`. -/
def EndsIn (i : I) (m : ℕ) (s : Seq ν) : Prop :=
  m ≤ Multiset.card ν ∧ ∀ a : Fin (Multiset.card ν), Multiset.card ν ≤ a.1 + m → s a = i

/-- The same for the labels. -/
theorem endsIn_iff {m : ℕ} {s : Seq ν} : EndsIn i m s ↔ m ≤ Multiset.card ν ∧
    ∀ p < Multiset.card ν, Multiset.card ν ≤ p + m → label s p = some i := by
  refine and_congr_right fun _ => ⟨fun h p hp h1 => ?_, fun h a h1 => ?_⟩
  · rw [label_of_lt s hp, h ⟨p, hp⟩ h1]
  · exact Option.some_injective _ ((label_of_lt s a.isLt).symm.trans (h a a.isLt h1))

/-- The sum of these sequences keeps them. -/
theorem tailIdem_mul_idem {m : ℕ} {s : Seq ν} (h : EndsIn i m s) :
    tailIdem Q ν i m * idem Q s = idem Q s := by
  classical
  rw [tailIdem, Finset.sum_mul]
  exact (Finset.sum_eq_single s (fun t _ hts => idem_mul_idem_of_ne Q hts)
    fun hs => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ s, h.1, h.2⟩) hs).trans
      (idem_mul_idem Q s)

/-- It kills the others. -/
theorem tailIdem_mul_idem_of_not {m : ℕ} {s : Seq ν} (h : ¬EndsIn i m s) :
    tailIdem Q ν i m * idem Q s = 0 := by
  classical
  rw [tailIdem, Finset.sum_mul]
  refine Finset.sum_eq_zero fun t ht => idem_mul_idem_of_ne Q fun e => h ?_
  exact e ▸ (Finset.mem_filter.1 ht).2

/-- It is an idempotent. -/
theorem tailIdem_mul_self (m : ℕ) : tailIdem Q ν i m * tailIdem Q ν i m = tailIdem Q ν i m :=
  sum_idem_mul_sum_idem_of_subset Q le_rfl

/-- What holds for the sequences that end in `i` holds for their sum. -/
theorem eq_of_endsIn {m : ℕ} {x y : KLRAlgebra Q ν}
    (h : ∀ s, EndsIn i m s → x * idem Q s = y * idem Q s) :
    x * tailIdem Q ν i m = y * tailIdem Q ν i m := by
  classical
  rw [tailIdem, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => h s (Finset.mem_filter.1 hs).2

/-- The labels of two neighbours at the end. -/
theorem EndsIn.lo_eq_hi {m : ℕ} {s : Seq ν} (h : EndsIn i m s) {a : Fin (Multiset.card ν - 1)}
    (ha : Multiset.card ν ≤ a + m) : s (lo a) = i ∧ s (hi a) = i :=
  ⟨h.2 _ ha, h.2 _ (by rw [hi_val]; omega)⟩

/-- Crossings of these strands. -/
theorem tau_mul_tailIdem_comm {m a : ℕ} (ha : Multiset.card ν ≤ a + m) :
    tau Q ν a * tailIdem Q ν i m = tailIdem Q ν i m * tau Q ν a := by
  by_cases h1 : a < Multiset.card ν - 1
  · rw [tau_of_lt Q h1]
    classical
    rw [tailIdem, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h2 := EndsIn.lo_eq_hi (Finset.mem_filter.1 hs).2 (a := ⟨a, h1⟩) ha
    rw [crossSum_mul_idem_comm, Seq.swap_eq_self (h2.1.trans h2.2.symm)]
  · rw [tau_of_not_lt Q h1, zero_mul, mul_zero]

/-- Dots and crossings of these strands. -/
theorem dotAt_mul_tau_mul_tailIdem {m a : ℕ} (ha : Multiset.card ν ≤ a + m)
    (h1 : a + 1 < Multiset.card ν) : dotAt Q ν a * (tau Q ν a * tailIdem Q ν i m) =
      tau Q ν a * (dotAt Q ν (a + 1) * tailIdem Q ν i m) + tailIdem Q ν i m := by
  have h2 : a < Multiset.card ν - 1 := by omega
  have h := eq_of_endsIn (Q := Q) (i := i) (m := m) (x := dotAt Q ν a * tau Q ν a)
    (y := tau Q ν a * dotAt Q ν (a + 1) + 1) fun s hs => by
      have h3 := hs.lo_eq_hi (a := ⟨a, h2⟩) ha
      rw [dotAt_of_lt Q (by omega : a < _), dotAt_of_lt Q h1, tau_of_lt Q h2, add_mul, one_mul]
      exact (crossSum_mul_dotSum_hi_of_eq Q (h3.1.trans h3.2.symm)).symm
  rw [← mul_assoc, h, add_mul, one_mul, mul_assoc]

section Grading

variable (c : I → I → ℤ)

/-- The sum of these sequences has degree `0`. -/
theorem tailIdem_mem_grading (m : ℕ) : tailIdem Q ν i m ∈ grading c Q ν 0 :=
  Submodule.sum_mem _ fun s _ => idem_mem_grading c Q ν s

/-- The degree of a crossing of these strands. -/
theorem tau_mul_tailIdem_mem_grading {m a : ℕ} (ha : Multiset.card ν ≤ a + m) :
    tau Q ν a * tailIdem Q ν i m ∈ grading c Q ν (-c i i) := by
  by_cases h1 : a < Multiset.card ν - 1
  · classical
    rw [tau_of_lt Q h1, tailIdem, Finset.mul_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have h2 := EndsIn.lo_eq_hi (Finset.mem_filter.1 hs).2 (a := ⟨a, h1⟩) ha
    rw [crossSum_mul_idem]
    have h3 := cross_mem_grading c Q ν ⟨a, h1⟩ s
    rwa [h2.1, h2.2] at h3
  · rw [tau_of_not_lt Q h1, zero_mul]
    exact zero_mem _

end Grading

/-- The label of one more strand. -/
theorem label_append_singleton (s : Seq ν) (t : Seq ({i} : Multiset I)) :
    label (s.append t) (Multiset.card ν) = some i := by
  rw [← insertSeq_card, label_insertSeq s le_rfl, if_neg (lt_irrefl _),
    if_pos (by simp), Nat.sub_self, label_of_lt t (by simp)]
  exact congrArg some (Multiset.mem_singleton.1 (t.mem _))

/-- One more strand at the end of a sequence. -/
theorem endsIn_append_iff {m : ℕ} {s : Seq ν} {t : Seq ({i} : Multiset I)} :
    EndsIn i (m + 1) (s.append t) ↔ EndsIn i m s := by
  rw [endsIn_iff, endsIn_iff, Multiset.card_add, Multiset.card_singleton]
  refine and_congr (by omega) ⟨fun h p hp h1 => ?_, fun h p hp h1 => ?_⟩
  · rw [← label_append s t hp, h p (by omega) (by omega)]
  · rcases Nat.lt_or_ge p (Multiset.card ν) with h2 | h2
    · rw [label_append s t h2, h p h2 (by omega)]
    · rw [show p = Multiset.card ν by omega, label_append_singleton]

/-- **One more strand at the right end.** -/
theorem juxtFirst_tailIdem (m : ℕ) :
    juxtFirst Q ν {i} (tailIdem Q ν i m) = tailIdem Q (ν + {i}) i (m + 1) := by
  refine eq_of_mul_idem Q fun u => ?_
  by_cases hu : ∃ (s : Seq ν) (t : Seq ({i} : Multiset I)), s.append t = u
  · obtain ⟨s, t, rfl⟩ := hu
    rw [← juxt_tmul_one_eq_juxtFirst, ← juxt_idem_tmul_idem, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    by_cases h : EndsIn i m s
    · rw [tailIdem_mul_idem h, juxt_idem_tmul_idem, tailIdem_mul_idem (endsIn_append_iff.2 h)]
    · rw [tailIdem_mul_idem_of_not h, juxt_idem_tmul_idem,
        tailIdem_mul_idem_of_not fun h1 => h (endsIn_append_iff.1 h1), TensorProduct.zero_tmul,
        map_zero]
  · push Not at hu
    rw [← juxt_tmul_one_eq_juxtFirst, ← juxt_mul_splitIdem, mul_assoc,
      splitIdem_mul_idem_of_forall_ne Q hu, mul_zero, tailIdem_mul_idem_of_not]
    rintro ⟨-, h1⟩
    obtain ⟨s, t, h2⟩ := u.exists_append_eq (by
      refine (Multiset.map_congr rfl fun b _ => h1 _ ?_).trans (Multiset.map_const' _ i)
      have h2 : Multiset.card (ν + {i}) = Multiset.card ν + 1 := by
        rw [Multiset.card_add, Multiset.card_singleton]
      rw [posRight_val, h2]
      omega)
    exact hu s t h2

end KLR.Extremal
