/-
Serre and linking relations in a bialgebra with a maximal skew primitive family.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Maximal
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Reflect
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Relations.StringComul

/-!
# Serre and linking relations

Let a maximal skew primitive family have a large braiding of Cartan type with matrix `a`, where
`a i j * a j i ≤ 3` off the diagonal.  The string of length `1 - a i j` is skew primitive, and the
size of the orders forbids members with its degree and character.  So it is a multiple of
`1 - g`, non-zero only if its character is trivial, which happens only for `a i j = 0`.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.IsMaximal.string_eq_zero`: Serre relations.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.IsMaximal.exists_string_eq_smul`: linking.
-/

noncomputable section

open TensorProduct Coalgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k Γ ι : Type*} [Field k] [CommGroup Γ] {a : Matrix ι ι ℤ} {i j : ι}

section braiding

variable {q : ι → ι → k}

/-- A power of a diagonal entry below the eleventh is one only if it is the zeroth. -/
theorem IsLargeBraiding.eq_zero_of_pow_eq_one (hq : IsLargeBraiding q) (h1 : q i i ≠ 1) {m : ℕ}
    (hm : m < 11) (h : q i i ^ m = 1) : m = 0 :=
  Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one h) (hm.trans_le (hq.orderOf_diag h1).1)

/-- An off-diagonal entry is at least minus three when the products are at most three. -/
theorem IsCartanBraiding.le_three (ha : IsCartanBraiding q a)
    (hb : ∀ i j, i ≠ j → a i j * a j i ≤ 3) (hij : i ≠ j) : -a i j ≤ 3 := by
  rcases (ha.off_diag i j hij).eq_or_lt with h | h
  · omega
  · have h' : a j i < 0 := (ha.off_diag j i hij.symm).lt_of_ne fun e => h.ne (ha.eq_zero j i e)
    nlinarith [hb i j hij]

/-- The edge in natural powers. -/
theorem IsCartanBraiding.pow_mul_edge (ha : IsCartanBraiding q a) (hq : IsLargeBraiding q)
    (hij : i ≠ j) : q i i ^ (-a i j).toNat * (q i j * q j i) = 1 := by
  rw [ha.edge i j, ← zpow_natCast, Int.toNat_of_nonneg (by have := ha.off_diag i j hij; omega),
    ← zpow_add₀ (hq.ne_zero i i), neg_add_cancel, zpow_zero]

end braiding

variable {D : Datum k Γ ι}

/-- No member has the degree and the character of a Serre element. -/
theorem Datum.not_degree_string (hq : IsLargeBraiding D.braiding)
    (ha : IsCartanBraiding D.braiding a) (hb : ∀ i j, i ≠ j → a i j * a j i ≤ 3)
    (hdiag : ∀ l, D.braiding l l ≠ 1) (hij : i ≠ j) (l : ι) :
    ¬(D.g l = D.g i ^ ((-a i j).toNat + 1) * D.g j ∧
      D.χ l = D.χ i ^ ((-a i j).toNat + 1) * D.χ j) := by
  rintro ⟨hg, hχ⟩
  have hc := ha.pow_mul_edge hq hij
  have hc3 := ha.le_three hb hij
  set c := (-a i j).toNat with hcdef
  by_cases hl : l = i
  · rw [hl] at hg hχ
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · refine hdiag j ?_
      rw [h0, pow_one, left_eq_mul] at hg
      simp [Datum.braiding, hg]
    · have e : D.braiding i i * D.braiding i i =
          D.braiding i i ^ (2 * (c + 1)) * (D.braiding i j * D.braiding j i) := by
        have h1 : D.braiding i i = D.braiding i i ^ (c + 1) * D.braiding i j := by
          conv_lhs => rw [Datum.braiding, hχ]
          simp [Datum.braiding]
        have h2 : D.braiding i i = D.braiding i i ^ (c + 1) * D.braiding j i := by
          conv_lhs => rw [Datum.braiding, hg]
          simp [Datum.braiding]
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [h2]
        ring
      have := hq.eq_zero_of_pow_eq_one (hdiag i) (by omega : c < 11) <|
        mul_right_cancel₀ (mul_ne_zero (hq.ne_zero i i) (hq.ne_zero i i)) <| by
          linear_combination -e - D.braiding i i ^ (c + 2) * hc
      omega
  · have he := ha.pow_mul_edge hq (Ne.symm hl)
    have he3 := ha.le_three hb (Ne.symm hl)
    have e : D.braiding i l * D.braiding l i =
        D.braiding i i ^ (2 * (c + 1)) * (D.braiding i j * D.braiding j i) := by
      simp only [Datum.braiding, hg, hχ, map_mul, map_pow, MonoidHom.mul_apply,
        MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val]
      ring
    have := hq.eq_zero_of_pow_eq_one (hdiag i) (m := c + 2 + (-a i l).toNat) (by omega) <| by
      linear_combination he - D.braiding i i ^ (-a i l).toNat * e -
        D.braiding i i ^ (c + 2 + (-a i l).toNat) * hc
    omega

/-- The character of a Serre element on an edge is not trivial. -/
theorem Datum.char_string_ne_one (hq : IsLargeBraiding D.braiding)
    (ha : IsCartanBraiding D.braiding a) (hb : ∀ i j, i ≠ j → a i j * a j i ≤ 3)
    (hdiag : ∀ l, D.braiding l l ≠ 1) (hij : i ≠ j) (hneg : a i j < 0) :
    D.χ i ^ ((-a i j).toNat + 1) * D.χ j ≠ 1 := by
  intro h
  have hc := ha.pow_mul_edge hq hij
  have hd := ha.pow_mul_edge hq hij.symm
  have hji : a j i < 0 := (ha.off_diag j i hij.symm).lt_of_ne fun e => hneg.ne (ha.eq_zero j i e)
  have hlt : (-a i j).toNat + ((-a i j).toNat + 1) * (-a j i).toNat < 11 := by
    have h3 : (-a i j) + ((-a i j) + 1) * (-a j i) ≤ 10 := by
      nlinarith [hb i j hij, mul_nonneg (by omega : (0 : ℤ) ≤ -a i j - 1)
        (by omega : (0 : ℤ) ≤ -a j i - 1)]
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    omega
  set c := (-a i j).toNat with hcdef
  set b := (-a j i).toNat
  have h1 : D.braiding i i ^ (c + 1) * D.braiding i j = 1 := by
    simpa [Datum.braiding] using congrArg Units.val (DFunLike.congr_fun h (D.g i))
  have h2 : D.braiding j i ^ (c + 1) * D.braiding j j = 1 := by
    simpa [Datum.braiding] using congrArg Units.val (DFunLike.congr_fun h (D.g j))
  have h3 : D.braiding j i = D.braiding i i := by
    linear_combination -D.braiding j i * h1 + D.braiding i i * hc
  rw [h3] at h2 hc hd
  rw [mul_comm (D.braiding i i) (D.braiding i j)] at hd
  have h4 : D.braiding j j ^ b = D.braiding i i ^ c :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hc) (hd.trans hc.symm)
  have h5 : D.braiding i i ^ (c + (c + 1) * b) = 1 := by
    rw [pow_add, pow_mul, ← h4, ← mul_pow, mul_comm, h2, one_pow]
  have := hq.eq_zero_of_pow_eq_one (hdiag i) hlt h5
  omega

variable {A : Type*} [Ring A] [Bialgebra k A] {F : SkewFamily k A Γ ι}

/-- **Serre and linking relations.**  The string of length `1 - a i j` is a multiple of `1 - g`
for its degree `g`, and vanishes unless its character is trivial. -/
theorem SkewFamily.IsMaximal.exists_string_eq_smul [Fintype ι] (hF : F.IsMaximal)
    (hq : IsLargeBraiding F.braiding) (ha : IsCartanBraiding F.braiding a)
    (hb : ∀ i j, i ≠ j → a i j * a j i ≤ 3) (hdiag : ∀ l, F.braiding l l ≠ 1) (hij : i ≠ j) :
    ∃ c : k, F.string i j ((-a i j).toNat + 1) =
        c • (1 - F.group (F.g i ^ ((-a i j).toNat + 1) * F.g j)) ∧
      (F.χ i ^ ((-a i j).toNat + 1) * F.χ j ≠ 1 →
        F.string i j ((-a i j).toNat + 1) = 0) := by
  obtain ⟨c₀, c, he, hc, h0⟩ := hF.exists_eq
    (χ := F.χ i ^ ((-a i j).toNat + 1) * F.χ j)
    (F.comul_string_of_edge (ha.pow_mul_edge hq hij))
    fun b => by
      simpa using F.group_mul_string b i j ((-a i j).toNat + 1)
  have hzero : ∀ l, c l = 0 := fun l => by
    by_contra hl
    exact F.toDatum.not_degree_string hq ha hb hdiag hij l (hc l hl)
  simp only [hzero, zero_smul, Finset.sum_const_zero, add_zero] at he
  exact ⟨c₀, he, fun h => he.trans (h0 h)⟩

/-- **Serre relations.** -/
theorem SkewFamily.IsMaximal.string_eq_zero [Fintype ι] (hF : F.IsMaximal)
    (hq : IsLargeBraiding F.braiding) (ha : IsCartanBraiding F.braiding a)
    (hb : ∀ i j, i ≠ j → a i j * a j i ≤ 3) (hdiag : ∀ l, F.braiding l l ≠ 1)
    (hneg : a i j < 0) : F.string i j (1 - a i j).toNat = 0 := by
  have hij : i ≠ j := fun e => by have := ha.diag i; rw [← e] at hneg; omega
  rw [show (1 - a i j).toNat = (-a i j).toNat + 1 by omega]
  obtain ⟨-, -, h⟩ := hF.exists_string_eq_smul hq ha hb hdiag hij
  exact h (F.toDatum.char_string_ne_one hq ha hb hdiag hij hneg)

end GarsideBaxter.FiniteGeneration.Pointed
