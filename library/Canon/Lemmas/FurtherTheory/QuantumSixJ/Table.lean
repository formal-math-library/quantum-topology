/-
The matrix entries of maps between modules `V_n` of quantum `sl₂`.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Factorial
import Canon.QuantumSl2.Tensor

/-!
# Entries of maps between modules `V_n`

Let `V_n` be the module `QuantumSl2.vermaQuotient q n` of quantum `sl₂`, the quotient of the Verma
module of highest weight `n` with basis `v, F v, …, F ^ n v`; it is isomorphic to the Weyl module
when `q` is not a root of unity (`QuantumSl2.isIso_vermaQuotientHom`).  A map from such a module to
the product of two is a table of entries with three indices, extended by `0` to all integers.  That
the map commutes with `E` and `F` are recursions for the table, and these determine all entries by
one in a corner, in closed form.

## Main definitions

* `FurtherTheory.QuantumSixJ.tab`: the entries of a map.
* `FurtherTheory.QuantumSixJ.IsTable`: the recursions.

## Main results

* `FurtherTheory.QuantumSixJ.isTable_tab`: the entries satisfy the recursions.
* `FurtherTheory.QuantumSixJ.IsTable.general`: all entries in terms of those at the highest weight.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB
open scoped Kronecker

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {q : kˣ}

/-- A family on `0, …, n`, extended by `0` to the integers. -/
def ext {n : ℕ} (g : Fin (n + 1) → k) (i : ℤ) : k :=
  if h : 0 ≤ i ∧ i ≤ n then g ⟨i.toNat, by omega⟩ else 0

/-- The extension is `0` outside the range. -/
theorem ext_of_not {n : ℕ} (g : Fin (n + 1) → k) {i : ℤ} (h : ¬(0 ≤ i ∧ i ≤ n)) : ext g i = 0 :=
  dif_neg h

/-- The extension at an index given by an equation. -/
theorem ext_eq {n : ℕ} (g : Fin (n + 1) → k) {i : ℤ} (j : Fin (n + 1)) (h : i = (j : ℕ)) :
    ext g i = g j := by
  rw [ext, dif_pos ⟨by omega, by omega⟩]
  congr 1
  exact Fin.ext (by simp only; omega)

/-- A sum with one non-zero term, given by its index. -/
theorem sum_eq_ext {n : ℕ} (g h : Fin (n + 1) → k) (c : k) (i : ℤ)
    (h₁ : ∀ j : Fin (n + 1), i = (j : ℕ) → h j = c * g j)
    (h₀ : ∀ j : Fin (n + 1), i ≠ (j : ℕ) → h j = 0) :
    ∑ j, h j = c * ext g i := by
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), i = (j : ℕ) := ⟨⟨i.toNat, by omega⟩, by simp only; omega⟩
    rw [Finset.sum_eq_single j (fun l _ hl => h₀ l fun e => hl (Fin.ext (by omega))) (by simp),
      h₁ j hj, ext_eq g j hj]
  · rw [ext_of_not g hi, mul_zero]
    exact Finset.sum_eq_zero fun j _ => h₀ j fun e => hi (by omega)

/-- The action of `F` on a vector of a module `V_n`. -/
theorem sum_F_mul {n : ℕ} (g : Fin (n + 1) → k) (i : Fin (n + 1)) :
    ∑ j, (vermaQuotient q n).F i j * g j = ext g ((i : ℕ) - 1) := by
  rw [← one_mul (ext g _)]
  refine sum_eq_ext g _ _ _ (fun j h => ?_) fun j h => ?_
  · congr 1; exact if_pos (by omega)
  · exact mul_eq_zero_of_left (if_neg (by omega)) _

/-- The action of `F` on a functional of a module `V_n`. -/
theorem sum_mul_F {n : ℕ} (g : Fin (n + 1) → k) (i : Fin (n + 1)) :
    ∑ j, g j * (vermaQuotient q n).F j i = ext g ((i : ℕ) + 1) := by
  rw [← one_mul (ext g _)]
  refine sum_eq_ext g _ _ _ (fun j h => ?_) fun j h => ?_
  · rw [mul_comm]; congr 1; exact if_pos (by omega)
  · exact mul_eq_zero_of_right _ (if_neg (by omega))

/-- The action of `E` on a vector of a module `V_n`. -/
theorem sum_E_mul {n : ℕ} (g : Fin (n + 1) → k) (i : Fin (n + 1)) :
    ∑ j, (vermaQuotient q n).E i j * g j = qInt q ((i : ℕ) + 1) * qInt q (n - (i : ℕ)) *
      ext g ((i : ℕ) + 1) := by
  refine sum_eq_ext g _ _ _ (fun j h => ?_) fun j h => ?_
  · congr 1; exact if_pos (by omega)
  · exact mul_eq_zero_of_left (if_neg (by omega)) _

/-- The action of `E` on a functional of a module `V_n`. -/
theorem sum_mul_E {n : ℕ} (g : Fin (n + 1) → k) (i : Fin (n + 1)) :
    ∑ j, g j * (vermaQuotient q n).E j i = qInt q (i : ℕ) * qInt q (n + 1 - (i : ℕ)) *
      ext g ((i : ℕ) - 1) := by
  refine sum_eq_ext g _ _ _ (fun j h => ?_) fun j h => ?_
  · rw [mul_comm]; congr 1
    refine (if_pos (by omega)).trans ?_
    rw [← h, sub_add_cancel, show (n : ℤ) - ((i : ℕ) - 1) = n + 1 - (i : ℕ) by ring]
  · exact mul_eq_zero_of_right _ (if_neg (by omega))

/-- The extension at an index. -/
@[simp]
theorem ext_val {n : ℕ} (g : Fin (n + 1) → k) (i : Fin (n + 1)) : ext g ((i : ℕ) : ℤ) = g i :=
  ext_eq g i rfl

/-- The extension of `0`. -/
@[simp]
theorem ext_zero {n : ℕ} (i : ℤ) : ext (fun _ : Fin (n + 1) => (0 : k)) i = 0 := by
  rw [ext]; split_ifs <;> rfl

/-- An integer in range is an index. -/
theorem exists_fin_eq {n : ℕ} {i : ℤ} (h : 0 ≤ i ∧ i ≤ n) : ∃ j : Fin (n + 1), i = (j : ℕ) :=
  ⟨⟨i.toNat, by omega⟩, by simp only; omega⟩

/-- A row of `A ⊗ 1 + D ⊗ B`, with `D` diagonal, applied to a vector. -/
theorem sum_kronecker_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m k) (B : Matrix n n k) (d : m → k) (g : m → n → k) (i : m) (j : n) :
    ∑ p : m × n, (A ⊗ₖ (1 : Matrix n n k) + Matrix.diagonal d ⊗ₖ B) (i, j) p * g p.1 p.2 =
      ∑ i', A i i' * g i' j + d i * ∑ j', B j j' * g i j' := by
  simp only [Fintype.sum_prod_type, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, mul_assoc]

/-- A row of `A ⊗ D + 1 ⊗ B`, with `D` diagonal, applied to a vector. -/
theorem sum_kronecker_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m k) (B : Matrix n n k) (d : n → k) (g : m → n → k) (i : m) (j : n) :
    ∑ p : m × n, (A ⊗ₖ Matrix.diagonal d + (1 : Matrix m m k) ⊗ₖ B) (i, j) p * g p.1 p.2 =
      d j * ∑ i', A i i' * g i' j + ∑ j', B j j' * g i j' := by
  simp only [Fintype.sum_prod_type, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib, mul_ite, one_mul, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]; simp

/-- A vector applied to a column of `A ⊗ 1 + D ⊗ B`, with `D` diagonal. -/
theorem sum_mul_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m k) (B : Matrix n n k) (d : m → k) (g : m → n → k) (i : m) (j : n) :
    ∑ p : m × n, g p.1 p.2 * (A ⊗ₖ (1 : Matrix n n k) + Matrix.diagonal d ⊗ₖ B) p (i, j) =
      ∑ i', g i' j * A i' i + d i * ∑ j', g i j' * B j' j := by
  simp only [Fintype.sum_prod_type, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.diagonal_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, mul_left_comm]

variable {x y z : ℕ}

/-- A family on pairs of indices, extended by `0` to the integers. -/
def ext₂ (g : Fin (x + 1) → Fin (y + 1) → k) (i j : ℤ) : k :=
  ext (fun j' => ext (fun i' => g i' j') i) j

/-- The extension of a family on pairs is `0` outside the range. -/
theorem ext₂_of_not (g : Fin (x + 1) → Fin (y + 1) → k) {i j : ℤ}
    (h : ¬((0 ≤ i ∧ i ≤ x) ∧ 0 ≤ j ∧ j ≤ y)) : ext₂ g i j = 0 := by
  rw [ext₂]
  by_cases hj : 0 ≤ j ∧ j ≤ y
  · by_cases hi : 0 ≤ i ∧ i ≤ x
    · exact absurd ⟨hi, hj⟩ h
    · simp only [ext_of_not _ hi, ext_zero]
  · rw [ext_of_not _ hj]

/-- The extension of a family on pairs at a pair of indices. -/
@[simp]
theorem ext₂_val (g : Fin (x + 1) → Fin (y + 1) → k) (i : Fin (x + 1)) (j : Fin (y + 1)) :
    ext₂ g ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = g i j := by
  simp [ext₂]

/-- The action of `F` on a vector of a tensor product of modules `V_n`. -/
theorem sum_F_tensor (g : Fin (x + 1) → Fin (y + 1) → k) (i : Fin (x + 1)) (j : Fin (y + 1)) :
    ∑ p : Fin (x + 1) × Fin (y + 1),
        (vermaQuotient q x ⊗ vermaQuotient q y).F (i, j) p * g p.1 p.2 =
      ext₂ g ((i : ℕ) - 1) (j : ℕ) +
        ((q ^ (2 * ((i : ℕ) : ℤ) - x) : kˣ) : k) * ext₂ g (i : ℕ) ((j : ℕ) - 1) := by
  have h : ext₂ g ((i : ℕ) - 1) (j : ℕ) = ext (fun i' => g i' j) ((i : ℕ) - 1) := by simp [ext₂]
  have h' : ext₂ g (i : ℕ) ((j : ℕ) - 1) = ext (fun j' => g i j') ((j : ℕ) - 1) := by simp [ext₂]
  rw [h, h', ← sum_F_mul (q := q), ← sum_F_mul (q := q)]
  exact (sum_kronecker_left _ _ _ g i j).trans (by congr 4; exact neg_sub (x : ℤ) _)

/-- The action of `F` on a functional of a tensor product of modules `V_n`. -/
theorem sum_tensor_F (g : Fin (x + 1) → Fin (y + 1) → k) (i : Fin (x + 1)) (j : Fin (y + 1)) :
    ∑ p : Fin (x + 1) × Fin (y + 1),
        g p.1 p.2 * (vermaQuotient q x ⊗ vermaQuotient q y).F p (i, j) =
      ext₂ g ((i : ℕ) + 1) (j : ℕ) +
        ((q ^ (2 * ((i : ℕ) : ℤ) - x) : kˣ) : k) * ext₂ g (i : ℕ) ((j : ℕ) + 1) := by
  have h : ext₂ g ((i : ℕ) + 1) (j : ℕ) = ext (fun i' => g i' j) ((i : ℕ) + 1) := by simp [ext₂]
  have h' : ext₂ g (i : ℕ) ((j : ℕ) + 1) = ext (fun j' => g i j') ((j : ℕ) + 1) := by simp [ext₂]
  rw [h, h', ← sum_mul_F (q := q), ← sum_mul_F (q := q)]
  exact (sum_mul_kronecker _ _ _ g i j).trans (by congr 4; exact neg_sub (x : ℤ) _)

/-- The matrix entries of a map from a module `V_n` to a tensor product of two. -/
def tab (P : vermaQuotient q z ⟶ vermaQuotient q x ⊗ vermaQuotient q y) (i j l : ℤ) : k :=
  ext (fun l' : Fin (z + 1) => ext₂ (fun i' j' => P.1 (i', j') l') i j) l

/-- The relations between the matrix entries of an intertwiner. -/
structure IsTable (q : kˣ) (x y z : ℕ) (p : ℤ → ℤ → ℤ → k) : Prop where
  supp : ∀ i j l : ℤ, ¬((0 ≤ i ∧ i ≤ x) ∧ (0 ≤ j ∧ j ≤ y) ∧ 0 ≤ l ∧ l ≤ z) → p i j l = 0
  wt : ∀ i j l : ℤ, 2 * (i + j) + z ≠ 2 * l + x + y → p i j l = 0
  f : ∀ i j l : ℤ, 0 ≤ i ∧ i ≤ x → 0 ≤ j ∧ j ≤ y → 0 ≤ l ∧ l ≤ z →
    p i j (l + 1) = p (i - 1) j l + ((q ^ (2 * i - x) : kˣ) : k) * p i (j - 1) l
  e : ∀ i j l : ℤ, 0 ≤ i ∧ i ≤ x → 0 ≤ j ∧ j ≤ y → 0 ≤ l ∧ l ≤ z →
    qInt q l * qInt q (z + 1 - l) * p i j (l - 1) =
      ((q ^ (y - 2 * j) : kˣ) : k) * (qInt q (i + 1) * qInt q (x - i) * p (i + 1) j l) +
        qInt q (j + 1) * qInt q (y - j) * p i (j + 1) l

/-- The entries are `0` outside the range. -/
theorem tab_of_not (P : vermaQuotient q z ⟶ vermaQuotient q x ⊗ vermaQuotient q y) {i j l : ℤ}
    (h : ¬((0 ≤ i ∧ i ≤ x) ∧ (0 ≤ j ∧ j ≤ y) ∧ 0 ≤ l ∧ l ≤ z)) : tab P i j l = 0 := by
  rw [tab]
  by_cases hl : 0 ≤ l ∧ l ≤ z
  · simp only [ext₂_of_not _ (fun h' => h ⟨h'.1, h'.2, hl⟩), ext_zero]
  · rw [ext_of_not _ hl]

/-- **The entries of a map satisfy the recursions.** -/
theorem isTable_tab (P : vermaQuotient q z ⟶ vermaQuotient q x ⊗ vermaQuotient q y) :
    IsTable q x y z (tab P) where
  supp i j l h := tab_of_not P h
  wt i j l h := by
    by_contra h0
    have hs := not_imp_comm.1 (tab_of_not P (i := i) (j := j) (l := l)) h0
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨l, rfl⟩⟩ :=
      And.imp exists_fin_eq (And.imp exists_fin_eq exists_fin_eq) hs
    simp only [tab, ext_val, ext₂_val] at h0
    have hw : ((x : ℤ) - 2 * ((i : ℕ) : ℤ)) + ((y : ℤ) - 2 * ((j : ℕ) : ℤ)) =
      (z : ℤ) - 2 * ((l : ℕ) : ℤ) := hom_wt P h0
    omega
  f i j l h1 h2 h3 := by
    obtain ⟨i, rfl⟩ := exists_fin_eq h1
    obtain ⟨j, rfl⟩ := exists_fin_eq h2
    obtain ⟨l, rfl⟩ := exists_fin_eq h3
    have h := congrFun (congrFun (hom_mul_F P) (i, j)) l
    have e1 : (P.1 * (vermaQuotient q z).F) (i, j) l =
        ext (fun l' => P.1 (i, j) l') ((l : ℕ) + 1) := by
      rw [← sum_mul_F]; rfl
    have e2 := sum_F_tensor (q := q) (fun i' j' => P.1 (i', j') l) i j
    rw [e1] at h
    have h4 := h.trans ((Matrix.mul_apply).trans e2)
    simpa [tab, ext₂] using h4
  e i j l h1 h2 h3 := by
    obtain ⟨i, rfl⟩ := exists_fin_eq h1
    obtain ⟨j, rfl⟩ := exists_fin_eq h2
    obtain ⟨l, rfl⟩ := exists_fin_eq h3
    have h := congrFun (congrFun (hom_mul_E P) (i, j)) l
    have e1 : (P.1 * (vermaQuotient q z).E) (i, j) l =
        qInt q (l : ℕ) * qInt q (z + 1 - (l : ℕ)) *
          ext (fun l' => P.1 (i, j) l') ((l : ℕ) - 1) := by
      rw [← sum_mul_E]; rfl
    have e2 : ((vermaQuotient q x ⊗ vermaQuotient q y).E * P.1) (i, j) l =
        ((q ^ (y - 2 * ((j : ℕ) : ℤ)) : kˣ) : k) * (qInt q ((i : ℕ) + 1) * qInt q (x - (i : ℕ)) *
          ext (fun i' => P.1 (i', j) l) ((i : ℕ) + 1)) +
          qInt q ((j : ℕ) + 1) * qInt q (y - (j : ℕ)) *
            ext (fun j' => P.1 (i, j') l) ((j : ℕ) + 1) := by
      rw [← sum_E_mul (q := q), ← sum_E_mul (q := q)]
      exact sum_kronecker_right _ _ _ (fun i' j' => P.1 (i', j') l) i j
    rw [e1, e2] at h
    simpa [tab, ext₂] using h

/-- The recursion of the quantum factorial. -/
theorem fac_add_one {z : ℤ} (h : 0 ≤ z) : fac q (z + 1) = qInt q (z + 1) * fac q z := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [← Nat.cast_succ, fac_natCast, fac_natCast, Nat.succ_eq_add_one, qFactorial_succ, mul_comm]
  push_cast
  rfl

/-- The recursion of the reciprocal quantum factorial, for every integer. -/
theorem ifac_sub_one (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0) (z : ℤ) :
    ifac q (z - 1) = qInt q z * ifac q z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [ifac_of_neg q h, ifac_of_neg q (by omega), mul_zero]
  · rw [ifac_of_neg q (by omega), qInt_zero, zero_mul]
  · have h1 := fac_mul_ifac hq (show 0 ≤ z - 1 by omega)
    have h2 := fac_mul_ifac hq h.le
    have h3 := fac_add_one (q := q) (show 0 ≤ z - 1 by omega)
    rw [sub_add_cancel] at h3
    apply mul_left_cancel₀ (fac_ne_zero hq (z - 1))
    rw [h1, ← h2, h3]
    ring

/-- Solving for a term with a power of `q`. -/
theorem eq_of_zero_eq_add_zpow_mul {a b : k} {n : ℤ}
    (h : 0 = a + ((q ^ n : kˣ) : k) * b) : b = -(((q ^ (-n) : kˣ) : k) * a) := by
  have e := val_zpow_mul_neg q n
  linear_combination -((q ^ (-n) : kˣ) : k) * h - b * e

/-- No positive quantum integer vanishes. -/
theorem qInt_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0) {z : ℤ} (h : 0 < z) : qInt q z ≠ 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
  exact hq n (by omega)

/-- A geometric progression with a quadratic exponent. -/
theorem geom {u : ℕ → k} {n : ℕ} (a e : ℤ)
    (h : ∀ i < n, u (i + 1) = -(((q ^ (a + 2 * e * i) : kˣ) : k) * u i)) {i : ℕ} (hi : i ≤ n) :
    u i = (-1) ^ i * ((q ^ (a * i + e * (i * (i - 1))) : kˣ) : k) * u 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [h i (by omega), ih (by omega), show a * ((i + 1 : ℕ) : ℤ) +
      e * (((i + 1 : ℕ) : ℤ) * (((i + 1 : ℕ) : ℤ) - 1)) =
        (a + 2 * e * i) + (a * i + e * (i * (i - 1))) by push_cast; ring,
      val_zpow_add q (a + 2 * e * i), pow_succ]
    ring

section Lines

variable {p : ℤ → ℤ → ℤ → k} {r s t : ℕ}

/-- The entries at the lowest weight. -/
theorem IsTable.lowest (h : IsTable q (r + s) (s + t) (r + t) p) {i : ℕ} (hi : i ≤ s) :
    p (r + i) (s + t - i) (r + t) =
      (-1) ^ i * ((q ^ ((i : ℤ) * (s - r) - i * (i + 1)) : kˣ) : k) * p r (s + t) (r + t) := by
  have h1 := geom (q := q) (u := fun i : ℕ => p (r + i) (s + t - i) (r + t)) (n := s)
    (s - r - 2) (-1) (fun i hi => ?_) hi
  · rw [show (i : ℤ) * (s - r) - i * (i + 1) = (s - r - 2) * i + -1 * (i * (i - 1)) by ring]
    simpa using h1
  · have h1 := h.f (r + i + 1) (s + t - i) (r + t) (by push_cast; omega) (by push_cast; omega)
      (by push_cast; omega)
    rw [h.supp _ _ (r + t + 1) (by push_cast; omega),
      show (r : ℤ) + i + 1 - 1 = r + i by ring] at h1
    have h2 := eq_of_zero_eq_add_zpow_mul h1
    rw [show (r : ℤ) + ((i + 1 : ℕ) : ℤ) = r + i + 1 by push_cast; ring,
      show (s : ℤ) + t - ((i + 1 : ℕ) : ℤ) = s + t - i - 1 by push_cast; ring, h2,
      show -(2 * ((r : ℤ) + i + 1) - ((r + s : ℕ) : ℤ)) = s - r - 2 + 2 * -1 * i by push_cast; ring]

/-- The entries at the lowest weight of the second factor. -/
theorem IsTable.second (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0)
    (h : IsTable q (r + s) (s + t) (r + t) p) {i : ℕ} (hi : i ≤ r) :
    p (r - i) (s + t) (r + t - i) =
      ((q ^ (-((i : ℤ) * (s + t))) : kˣ) : k) * (fac q r * fac q (s + i) * fac q (r + t - i) *
        (ifac q (r - i) * ifac q s * ifac q (r + t) * ifac q i)) * p r (s + t) (r + t) := by
  induction i with
  | zero =>
    have h1 := fac_mul_ifac hq (show (0 : ℤ) ≤ r by omega)
    have h2 := fac_mul_ifac hq (show (0 : ℤ) ≤ s by omega)
    have h3 := fac_mul_ifac hq (show (0 : ℤ) ≤ r + t by omega)
    have h4 := fac_mul_ifac hq (show (0 : ℤ) ≤ 0 by omega)
    have h5 : fac q (0 : ℤ) = 1 := qFactorial_zero q
    rw [h5, one_mul] at h4
    simp only [Nat.cast_zero, sub_zero, add_zero, zero_mul, neg_zero, zpow_zero, Units.val_one,
      one_mul, h4, mul_one]
    calc
      _ = (fac q r * ifac q r) * (fac q s * ifac q s) * (fac q (r + t) * ifac q (r + t)) *
          p r (s + t) (r + t) := by rw [h1, h2, h3]; ring
      _ = _ := by ring
  | succ i ih =>
    have h1 := h.e (r - i - 1) (s + t) (r + t - i) (by push_cast; omega) (by push_cast; omega)
      (by push_cast; omega)
    rw [show (((s + t : ℕ) : ℤ) - ((s : ℤ) + t)) = 0 by push_cast; ring, qInt_zero,
      show (r : ℤ) - i - 1 + 1 = r - i by ring, ih (by omega),
      show ((r + t : ℕ) : ℤ) + 1 - ((r : ℤ) + t - i) = i + 1 by push_cast; ring,
      show ((r + s : ℕ) : ℤ) - ((r : ℤ) - i - 1) = s + i + 1 by push_cast; ring,
      show ((s + t : ℕ) : ℤ) - 2 * ((s : ℤ) + t) = -(s + t) by push_cast; ring] at h1
    have n1 := qInt_ne_zero hq (show (0 : ℤ) < r + t - i by omega)
    have n2 := qInt_ne_zero hq (show (0 : ℤ) < i + 1 by omega)
    have f1 := fac_add_one (q := q) (show (0 : ℤ) ≤ s + i by omega)
    have f2 := fac_add_one (q := q) (show (0 : ℤ) ≤ r + t - i - 1 by omega)
    have f3 := ifac_sub_one hq (r - i)
    have f4 := ifac_sub_one hq (i + 1)
    rw [sub_add_cancel] at f2
    rw [add_sub_cancel_right] at f4
    apply mul_left_cancel₀ (mul_ne_zero n1 n2)
    rw [show (r : ℤ) - ((i + 1 : ℕ) : ℤ) = r - i - 1 by push_cast; ring,
      show (r : ℤ) + t - ((i + 1 : ℕ) : ℤ) = r + t - i - 1 by push_cast; ring, h1,
      show -(((i + 1 : ℕ) : ℤ) * ((s : ℤ) + t)) = -(s + t) + -(i * (s + t)) by push_cast; ring,
      val_zpow_add, f2, f4, f3, show (s : ℤ) + ((i + 1 : ℕ) : ℤ) = s + i + 1 by push_cast; ring, f1,
      show ((i + 1 : ℕ) : ℤ) = i + 1 by push_cast; ring]
    ring

/-- The entries at the highest weight of the first factor. -/
theorem IsTable.first (h : IsTable q (r + s) (s + t) (r + t) p) {i : ℕ} (hi : i ≤ t) :
    p 0 (s + i) i = ((q ^ (-((i : ℤ) * (r + s))) : kˣ) : k) * p 0 s 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := h.f 0 (s + i + 1) i (by omega) (by push_cast; omega) (by push_cast; omega)
    rw [h.supp (0 - 1) _ _ (by omega), show (s : ℤ) + i + 1 - 1 = s + i by ring,
      ih (by omega)] at h1
    rw [show (s : ℤ) + ((i + 1 : ℕ) : ℤ) = s + i + 1 by push_cast; ring,
      show ((i + 1 : ℕ) : ℤ) = i + 1 by push_cast; ring, h1,
      show -(((i : ℤ) + 1) * (r + s)) = (2 * 0 - ((r + s : ℕ) : ℤ)) + -(i * (r + s)) by
        push_cast; ring, val_zpow_add]
    ring

/-- The entries at the highest weight. -/
theorem IsTable.highest (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0)
    (h : IsTable q (r + s) (s + t) (r + t) p) {i : ℕ} (hi : i ≤ s) :
    p i (s - i) 0 = (-1) ^ i * ((q ^ (-((i : ℤ) * (t - s)) - i * (i + 1)) : kˣ) : k) *
      (fac q s * fac q (t + i) * fac q (r + s - i) *
        (ifac q (s - i) * ifac q t * ifac q (r + s) * ifac q i)) * p 0 s 0 := by
  induction i with
  | zero =>
    have h1 := fac_mul_ifac hq (show (0 : ℤ) ≤ s by omega)
    have h2 := fac_mul_ifac hq (show (0 : ℤ) ≤ t by omega)
    have h3 := fac_mul_ifac hq (show (0 : ℤ) ≤ r + s by omega)
    have h4 := fac_mul_ifac hq (show (0 : ℤ) ≤ 0 by omega)
    have h5 : fac q (0 : ℤ) = 1 := qFactorial_zero q
    rw [h5, one_mul] at h4
    simp only [Nat.cast_zero, sub_zero, add_zero, zero_mul, neg_zero, zpow_zero, Units.val_one,
      one_mul, h4, mul_one, pow_zero]
    calc
      _ = (fac q s * ifac q s) * (fac q t * ifac q t) * (fac q (r + s) * ifac q (r + s)) *
          p 0 s 0 := by rw [h1, h2, h3]; ring
      _ = _ := by ring
  | succ i ih =>
    have h1 := h.e i (s - i - 1) 0 (by push_cast; omega) (by push_cast; omega) (by omega)
    rw [qInt_zero, zero_mul, zero_mul, add_comm, show (s : ℤ) - i - 1 + 1 = s - i by ring,
      ih (by omega)] at h1
    have h2 := eq_of_zero_eq_add_zpow_mul h1
    have n1 := qInt_ne_zero hq (show (0 : ℤ) < r + s - i by omega)
    have n2 := qInt_ne_zero hq (show (0 : ℤ) < i + 1 by omega)
    have f1 := fac_add_one (q := q) (show (0 : ℤ) ≤ t + i by omega)
    have f2 := fac_add_one (q := q) (show (0 : ℤ) ≤ r + s - i - 1 by omega)
    have f3 := ifac_sub_one hq (s - i)
    have f4 := ifac_sub_one hq (i + 1)
    rw [sub_add_cancel] at f2
    rw [add_sub_cancel_right] at f4
    rw [show ((r + s : ℕ) : ℤ) - i = r + s - i by push_cast; ring,
      show ((s + t : ℕ) : ℤ) - (s - i - 1) = t + i + 1 by push_cast; ring, f2, f4] at h2
    apply mul_left_cancel₀ (mul_ne_zero n2 n1)
    rw [show ((i + 1 : ℕ) : ℤ) = i + 1 by push_cast; ring,
      show (s : ℤ) - (i + 1) = s - i - 1 by ring, h2,
      show -(((i : ℤ) + 1) * (t - s)) - (i + 1) * (i + 1 + 1) =
        -(((s + t : ℕ) : ℤ) - 2 * (s - i - 1)) + (-(i * (t - s)) - i * (i + 1)) by
          push_cast; ring, val_zpow_add, f3, show (t : ℤ) + (i + 1) = t + i + 1 by ring, f1,
      show (r : ℤ) + s - (i + 1) = r + s - i - 1 by ring, pow_succ]
    ring

/-- All entries in terms of those at the highest weight. -/
theorem IsTable.general (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0)
    (h : IsTable q (r + s) (s + t) (r + t) p) {i j : ℤ} {l : ℕ} (hi : i ≤ r + s) (hj : j ≤ s + t)
    (hl : l ≤ r + t) (hw : i + j = s + l) :
    p i j l = ∑ m ∈ Finset.range (s + 1), p m (s - m) 0 *
      (((q ^ ((l - i + m) * (i + m - (r + s))) : kˣ) : k) *
        (fac q l * (ifac q (i - m) * ifac q (l - i + m)))) := by
  induction l generalizing i j with
  | zero =>
    have h4 := fac_mul_ifac hq (show (0 : ℤ) ≤ 0 by omega)
    have h5 : fac q (0 : ℤ) = 1 := qFactorial_zero q
    rw [h5, one_mul] at h4
    by_cases hi0 : 0 ≤ i ∧ 0 ≤ j
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0.1
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega))]
      · rw [show j = s - i by push_cast at hw; omega, show ((0 : ℕ) : ℤ) - i + i = 0 by simp,
          zero_mul, sub_self, Nat.cast_zero, h5, h4]
        simp
      · intro m _ hm
        rcases lt_or_gt_of_ne hm with h' | h'
        · rw [ifac_of_neg q (show ((0 : ℕ) : ℤ) - i + m < 0 by push_cast; omega)]; ring
        · rw [ifac_of_neg q (show (i : ℤ) - m < 0 by omega)]; ring
    · rw [h.supp _ _ _ (by omega), Finset.sum_eq_zero]
      intro m hm
      have := Finset.mem_range.1 hm
      by_cases h' : 0 ≤ i
      · rw [ifac_of_neg q (show ((0 : ℕ) : ℤ) - i + m < 0 by push_cast at hw ⊢; omega)]; ring
      · rw [ifac_of_neg q (show (i : ℤ) - m < 0 by omega)]; ring
  | succ l ih =>
    rw [Nat.cast_succ] at hw ⊢
    by_cases hi0 : 0 ≤ i ∧ 0 ≤ j
    · rw [h.f i j l (by push_cast; omega) (by push_cast; omega) (by push_cast; omega),
        ih (i := i - 1) (j := j) (by omega) (by omega) (by omega) (by omega),
        ih (i := i) (j := j - 1) (by omega) (by omega) (by omega) (by omega), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have e1 := qInt_add q (l + 1 - i + m) (i - m)
      rw [show (l + 1 - i + m) + (i - m) = (l : ℤ) + 1 by ring] at e1
      have e2 := val_zpow_add q (2 * i - ((r + s : ℕ) : ℤ))
        ((l + 1 - i + m - 1) * (i + m - (r + s)))
      rw [show 2 * i - ((r + s : ℕ) : ℤ) + (l + 1 - i + m - 1) * (i + m - (r + s)) =
        (l + 1 - i + m) * (i + m - (r + s)) + (i - m) by push_cast; ring, val_zpow_add] at e2
      rw [fac_add_one (Int.natCast_nonneg l), show i - 1 - m = (i - m) - 1 by ring,
        ifac_sub_one hq, show (l : ℤ) - i + m = (l + 1 - i + m) - 1 by ring, ifac_sub_one hq,
        show (l : ℤ) - (i - 1) + m = l + 1 - i + m by ring, e1,
        show (l + 1 - i + m) * (i - 1 + m - (r + s)) =
          (l + 1 - i + m) * (i + m - (r + s)) + -(l + 1 - i + m) by ring, val_zpow_add]
      linear_combination -(p m (s - m) 0 * fac q l * qInt q (l + 1 - i + m) * ifac q (i - m) *
        ifac q (l + 1 - i + m)) * e2
    · rw [h.supp _ _ _ (by omega), Finset.sum_eq_zero]
      intro m hm
      have := Finset.mem_range.1 hm
      by_cases h' : 0 ≤ i
      · rw [ifac_of_neg q (show (l : ℤ) + 1 - i + m < 0 by omega)]; ring
      · rw [ifac_of_neg q (show (i : ℤ) - m < 0 by omega)]; ring

end Lines

end FurtherTheory.QuantumSixJ
