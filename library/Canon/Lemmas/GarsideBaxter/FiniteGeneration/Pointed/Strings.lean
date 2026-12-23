import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Reflect
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Operators
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Powers

/-!
# The strings of a generator along another

`string q i j n = ad(x_i) ^ n x_j` in the Nichols algebra: its derivatives, and its vanishing
exactly above the string length.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.rightQ_string`, `rightQ_string_self`,
  `leftQ_string_succ`: the derivatives of a string.
* `GarsideBaxter.FiniteGeneration.Pointed.string_eq_zero`, `stringCoeff_ne_zero`: where it
  vanishes.
-/

noncomputable section

open FreeAlgebra Finset

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k)

/-- `ad(x_i) ^ n x_j` in the Nichols algebra. -/
def string (i j : ι) (n : ℕ) : NullQuotient q := nullMk q (adString q i j n)

/-- The coefficient of `x_i ^ n` in the derivative at `j` of the string. -/
def stringCoeff (i j : ι) (n : ℕ) : k :=
  ∏ r ∈ range n, (1 - q i i ^ r * (q i j * q j i))

@[simp] theorem string_zero (i j : ι) : string q i j 0 = gen q j := rfl

/-- The next string is the adjoint of the last. -/
theorem string_succ (i j : ι) (n : ℕ) : string q i j (n + 1) = adQ q i (string q i j n) := by
  rw [string, string, adQ_nullMk]
  rfl

/-- Scalings act on strings by scalars. -/
theorem scaleQ_string (c : ι → k) (i j : ι) (n : ℕ) :
    scaleQ q c (string q i j n) = (c i ^ n * c j) • string q i j n := by
  rw [string, scaleQ_nullMk, scaleHom_adString, map_smul]

variable {q} {i j : ι}

/-- The derivative at `i` of a string vanishes. -/
theorem rightQ_string_self (hji : j ≠ i) (n : ℕ) : rightQ q i (string q i j n) = 0 := by
  induction n with
  | zero => simp [hji]
  | succ n ih => simp [string_succ, rightQ_adQ, ih]

/-- The other derivatives of a string. -/
theorem rightQ_string {l : ι} (hl : l ≠ i) (n : ℕ) :
    rightQ q l (string q i j n) =
      if j = l then stringCoeff q i j n • gen q i ^ n else 0 := by
  induction n with
  | zero => simp [stringCoeff]
  | succ n ih =>
    rw [string_succ, adQ_apply, map_sub, rightQ_mul, rightQ_mul, rightQ_scaleQ, ih, rightQ_gen,
      if_neg (Ne.symm hl), zero_mul, zero_add, mul_zero, add_zero, scaleQ_gen]
    by_cases h : j = l
    · subst h
      simp only [if_true, map_smul, map_pow, scaleQ_gen, smul_pow, mul_smul_comm, smul_mul_assoc,
        smul_smul, ← pow_succ, ← pow_succ']
      rw [stringCoeff, stringCoeff, prod_range_succ]
      module
    · simp [h]

/-- The left derivative at `i` lowers a string. -/
theorem leftQ_string_succ (hji : j ≠ i) (n : ℕ) :
    leftQ q i (string q i j (n + 1)) =
      ((∑ r ∈ range (n + 1), q i i ^ r) * (1 - q i i ^ n * (q i j * q j i))) •
        string q i j n := by
  induction n with
  | zero =>
    rw [string_succ, leftQ_adQ, scaleQ_string, map_smul, scaleQ_string, string_zero, leftQ_gen,
      if_neg hji, map_zero, smul_zero, add_zero, smul_smul]
    rw [sum_range_one]
    module
  | succ n ih =>
    rw [string_succ, leftQ_adQ, ih, map_smul, ← string_succ, scaleQ_string, map_smul,
      scaleQ_string, smul_smul, smul_smul, geom_sum_succ (n := n + 1)]
    match_scalars
    linear_combination q i i ^ (n + 1) * (q i j * q j i) * mul_geom_sum (q i i) (n + 1)

omit [DecidableEq ι] in
/-- The coefficient is nonzero up to the string length. -/
theorem stringCoeff_ne_zero (h1 : q i i ≠ 1) (hN : 0 < orderOf (q i i)) {n : ℕ}
    (hn : n ≤ stringLength q i j) : stringCoeff q i j n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hr =>
    sub_ne_zero.2 ((stringLength_spec h1 hN j).2.2 _ ((mem_range.1 hr).trans_le hn)).symm

/-- A power of a generator vanishes exactly when a quantum integer up to the exponent is zero. -/
theorem gen_pow_eq_zero_iff {n : ℕ} :
    gen q i ^ n = 0 ↔ ∃ m < n, ∑ r ∈ range (m + 1), q i i ^ r = 0 :=
  nullMk_ι_pow_eq_zero_iff

/-- An element killed by every derivation, of nonzero degree, is zero. -/
theorem eq_zero_of_forall_rightQ {v : ι → ℤ} (hv : v ≠ 0) {a : NullQuotient q}
    (ha : a ∈ piece q v) (h : ∀ l, rightQ q l a = 0) : a = 0 := by
  obtain ⟨u, hu, rfl⟩ := ha
  refine nullMk_eq_zero_iff.2 fun w => ?_
  induction w using List.reverseRecOn with
  | nil => exact algebraMapInv_eq_zero hv hu
  | append_singleton w l _ =>
    rw [rightDWord_append, rightDWord_cons, rightDWord_nil]
    exact nullMk_eq_zero_iff.1 ((rightQ_nullMk l u).symm.trans (h l)) w

/-- The degree of a string. -/
theorem string_mem_piece (i j : ι) (n : ℕ) :
    string q i j n ∈ piece q ((n : ℤ) • Pi.single i 1 + Pi.single j 1) := by
  refine ⟨adString q i j n, ?_, rfl⟩
  have h : ∀ l : ι, FreeAlgebra.ι k l ∈ freePiece k (Pi.single l (1 : ℤ)) := fun l => by
    simpa [wordProd, wordDegree_cons] using wordProd_mem_freePiece (k := k) [l]
  induction n with
  | zero => simpa [adString] using h j
  | succ n ih =>
    rw [adString, adL_apply]
    refine sub_mem ?_ ?_
    · convert mul_mem_freePiece (h i) ih using 2
      push_cast
      module
    · convert mul_mem_freePiece (scaleHom_mem_freePiece _ ih) (h i) using 2
      push_cast
      module

/-- A string above its length vanishes. -/
theorem string_eq_zero (hji : j ≠ i) (h1 : q i i ≠ 1) (hN : 0 < orderOf (q i i)) {n : ℕ}
    (hn : stringLength q i j < n) : string q i j n = 0 := by
  refine eq_zero_of_forall_rightQ ?_ (string_mem_piece i j n) fun l => ?_
  · intro h0
    simpa [hji] using congrFun h0 j
  · by_cases hl : l = i
    · rw [hl, rightQ_string_self hji]
    · rw [rightQ_string hl]
      split_ifs with hjl
      · rcases (stringLength_spec h1 hN j).2.1 with hs | hs
        · rw [gen_pow_eq_zero_iff.2 ⟨_, hn,
            (geom_sum_eq_zero_iff_orderOf_dvd h1).2 (dvd_of_eq hs.symm)⟩, smul_zero]
        · rw [stringCoeff, prod_eq_zero (mem_range.2 hn) (sub_eq_zero.2 hs.symm), zero_smul]
      · rfl

end GarsideBaxter.FiniteGeneration.Pointed
