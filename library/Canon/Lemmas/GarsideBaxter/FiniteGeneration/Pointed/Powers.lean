import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Degree
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement

/-!
# Powers of a generator in the Nichols algebra

In characteristic zero the Nichols algebra is infinite unless every `q i i` is a root of unity
other than one; then the powers of the `i`-th generator survive exactly below the order of
`q i i`.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.nullMk_ι_pow_eq_zero_iff`: when a power vanishes.
* `GarsideBaxter.FiniteGeneration.Pointed.diag_ne_one`, `orderOf_diag_pos`: the diagonal of a
  finite Nichols algebra.
-/

noncomputable section

open FreeAlgebra Finset

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] {q : ι → ι → k}

omit [DecidableEq ι] in
/-- A constant word gives a power of the generator. -/
theorem wordProd_replicate (i : ι) (n : ℕ) :
    (wordProd (List.replicate n i) : FreeAlgebra k ι) = FreeAlgebra.ι k i ^ n := by
  simp [wordProd]

/-- The degree of a constant word. -/
theorem wordDegree_replicate (i : ι) (n : ℕ) :
    wordDegree (List.replicate n i) = (n : ℤ) • Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [wordDegree, List.count_replicate, h, Ne.symm]

omit [DecidableEq ι] in
/-- Scalings act on powers of generators by scalars. -/
theorem scaleHom_ι_pow (c : ι → k) (i : ι) (n : ℕ) :
    scaleHom c (FreeAlgebra.ι k i ^ n) = c i ^ n • FreeAlgebra.ι k i ^ n := by
  rw [map_pow, scaleHom_ι, smul_pow]

variable (q) in
/-- The derivative of a power. -/
theorem rightD_ι_pow (i j : ι) (n : ℕ) :
    rightD q j (FreeAlgebra.ι k i ^ (n + 1)) =
      if i = j then (∑ r ∈ range (n + 1), q i i ^ r) • FreeAlgebra.ι k i ^ n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n + 1), rightD_mul, ih, rightD_ι, scaleHom_ι_pow]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, if_pos rfl, one_mul, mul_smul_comm, ← pow_succ', ← add_smul,
        geom_sum_succ' (n := n + 1)]
    · simp [h]

/-- A power is null exactly when one of its partial quantum integers vanishes. -/
theorem isNull_ι_pow_iff {i : ι} {n : ℕ} :
    IsNull q (FreeAlgebra.ι k i ^ n) ↔ ∃ m < n, ∑ r ∈ range (m + 1), q i i ^ r = 0 := by
  induction n with
  | zero =>
    refine iff_of_false (fun h => ?_) (by simp)
    simpa using h []
  | succ n ih =>
    constructor
    · intro h
      by_cases hm : ∑ r ∈ range (n + 1), q i i ^ r = 0
      · exact ⟨n, n.lt_succ_self, hm⟩
      · have h' := (h.rightD i).smul (∑ r ∈ range (n + 1), q i i ^ r)⁻¹
        rw [rightD_ι_pow, if_pos rfl, smul_smul, inv_mul_cancel₀ hm, one_smul] at h'
        obtain ⟨m, hm, hm'⟩ := ih.1 h'
        exact ⟨m, hm.trans n.lt_succ_self, hm'⟩
    · rintro ⟨m, hm, hm'⟩ w
      induction w using List.reverseRecOn with
      | nil => simp [algebraMapInv]
      | append_singleton w j _ =>
        rw [rightDWord_append, rightDWord_cons, rightDWord_nil, rightD_ι_pow]
        by_cases h : i = j
        · rw [if_pos h, rightDWord_smul, map_smul]
          by_cases hmn : m = n
          · rw [← hmn, hm', zero_smul]
          · rw [ih.2 ⟨m, by omega, hm'⟩ w, smul_zero]
        · rw [if_neg h]
          exact isNull_zero w

/-- When a power of a generator vanishes in the quotient. -/
theorem nullMk_ι_pow_eq_zero_iff {i : ι} {n : ℕ} :
    nullMk q (FreeAlgebra.ι k i) ^ n = 0 ↔ ∃ m < n, ∑ r ∈ range (m + 1), q i i ^ r = 0 := by
  rw [← map_pow, nullMk_eq_zero_iff, isNull_ι_pow_iff]

variable [Module.Finite k (NullQuotient q)]

/-- Some partial quantum integer of a diagonal entry vanishes. -/
theorem exists_geom_sum_eq_zero (i : ι) : ∃ m, ∑ r ∈ range (m + 1), q i i ^ r = 0 := by
  by_contra hne
  push Not at hne
  have hinj : Function.Injective fun n : ℕ => wordDegree (List.replicate n i) := fun a b h => by
    simpa [wordDegree] using congrFun h i
  refine (Set.infinite_range_of_injective hinj).mono ?_ (finite_ne_bot q)
  rintro _ ⟨n, rfl⟩ hbot
  have hmem : nullMk q (FreeAlgebra.ι k i ^ n) ∈ piece q (wordDegree (List.replicate n i)) :=
    ⟨_, wordProd_mem_freePiece _, by rw [wordProd_replicate]; rfl⟩
  rw [hbot, Submodule.mem_bot, map_pow, nullMk_ι_pow_eq_zero_iff] at hmem
  obtain ⟨m, -, hm⟩ := hmem
  exact hne m hm

/-- A diagonal entry of a finite Nichols algebra is not one. -/
theorem diag_ne_one [CharZero k] (i : ι) : q i i ≠ 1 := fun h => by
  obtain ⟨m, hm⟩ := exists_geom_sum_eq_zero (q := q) i
  simp [h, Nat.cast_add_one_ne_zero] at hm

/-- A diagonal entry of a finite Nichols algebra is a root of unity. -/
theorem orderOf_diag_pos (i : ι) : 0 < orderOf (q i i) := by
  obtain ⟨m, hm⟩ := exists_geom_sum_eq_zero (q := q) i
  refine IsOfFinOrder.orderOf_pos (isOfFinOrder_iff_pow_eq_one.2 ⟨m + 1, m.succ_pos, ?_⟩)
  rw [← sub_eq_zero, ← mul_geom_sum, hm, mul_zero]

/-- The powers of a generator below the order of its diagonal entry survive, and no others. -/
theorem nullMk_ι_pow_eq_zero_iff_orderOf_le [CharZero k] {i : ι} {n : ℕ} :
    nullMk q (FreeAlgebra.ι k i) ^ n = 0 ↔ orderOf (q i i) ≤ n := by
  have hne := sub_ne_zero.2 (diag_ne_one (q := q) i)
  have hiff : ∀ m : ℕ, ∑ r ∈ range (m + 1), q i i ^ r = 0 ↔ orderOf (q i i) ∣ m + 1 := fun m => by
    rw [orderOf_dvd_iff_pow_eq_one, ← sub_eq_zero (a := q i i ^ (m + 1)), ← mul_geom_sum,
      mul_eq_zero, or_iff_right hne]
  rw [nullMk_ι_pow_eq_zero_iff]
  simp only [hiff]
  constructor
  · rintro ⟨m, hm, hdvd⟩
    exact (Nat.le_of_dvd m.succ_pos hdvd).trans hm
  · intro h
    have hN := orderOf_diag_pos (q := q) i
    exact ⟨orderOf (q i i) - 1, by omega, by rw [Nat.sub_add_cancel hN]⟩

end GarsideBaxter.FiniteGeneration.Pointed
