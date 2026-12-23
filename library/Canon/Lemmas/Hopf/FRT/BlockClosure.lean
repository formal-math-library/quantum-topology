/-
Triangular solutions of the exchange relations of a vector datum are generated near the diagonal.
-/
import Canon.Lemmas.Hopf.FRT.VectorQuotient
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Triangular solutions are generated near the diagonal

Let a triangular matrix `Z` satisfy the exchange relations of the braiding of a vector
representation. For `a`, `b`, `c` in a row, `b` not opposite to `a` or `c`, the commutator of
`Z a b` and `Z b c` is a multiple of `Z b b * Z a c`; in the symplectic series two further
relations give the entries two steps across the middle. So a subalgebra that contains inverses of
the diagonal entries and the entries at distance one — in the even orthogonal series also those
two steps across the middle — contains all entries.

## Main results

* `BMW.Datum.mem_of_triangular`.
-/

open Finset Matrix Bialgebra.FRT YangBaxter

universe u v

namespace BMW.Datum

variable {k : Type u} [Field k] {n : ℕ} {ε : ℤˣ} {q : k} {d : Datum k k (Fin n)}

section Sums

variable {M : Type*} [AddCommGroup M] [Module k M] (h : IsVector ε n q d)
include h

/-- A sum against a column of the braiding. -/
theorem sum_X_col_smul (G : Fin n → Fin n → M) (m l : Fin n) :
    ∑ a, ∑ b, d.X a b m l • G a b =
      (if m = l then (if m = Fin.rev m then (1 : k) else q)
        else if l = Fin.rev m then q⁻¹ else 1) • G l m +
      (if m < l then (q - q⁻¹) • G m l else 0) -
      (if l = Fin.rev m then ∑ b, if m < b then
        ((q - q⁻¹) * (vectorWeight ε n q b / vectorWeight ε n q m)) • G (Fin.rev b) b else 0
      else 0) := by
  simp only [h.X_eq, vectorBraiding, sub_smul, add_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_smul, zero_smul, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  split_ifs with h1
  · rw [Finset.sum_comm]
    simp
  · rfl

/-- A sum against a row of the braiding. -/
theorem sum_X_row_smul (G : Fin n → Fin n → M) (c e : Fin n) :
    ∑ a, ∑ b, d.X c e a b • G a b =
      (if e = c then (if e = Fin.rev e then (1 : k) else q)
        else if c = Fin.rev e then q⁻¹ else 1) • G e c +
      (if c < e then (q - q⁻¹) • G c e else 0) -
      (if c = Fin.rev e then ∑ a, if a < e then
        ((q - q⁻¹) * (vectorWeight ε n q e / vectorWeight ε n q a)) • G a (Fin.rev a) else 0
      else 0) := by
  simp only [h.X_eq, vectorBraiding, sub_smul, add_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_smul, zero_smul, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  split_ifs with h1 <;> simp

end Sums

section Closure

variable {E : Type v} [Ring E] [Algebra k E] {Z : Matrix (Fin n) (Fin n) E}
  (h : IsVector ε n q d) (hZ : Intertwines Z d.braidWord)
include h hZ

/-- The commutator of two entries in a row, below the diagonal. -/
theorem commutator_lower {a b c : Fin n} (hab : b < a)
    (hbc : c < b) (h₁ : b ≠ Fin.rev a) (h₂ : b ≠ Fin.rev c) :
    (q - q⁻¹) • (Z b b * Z a c) = Z b c * Z a b - Z a b * Z b c := by
  have e := (d.intertwines_braidWord_iff).1 hZ b a b c
  rw [sum_X_col_smul h (fun x y => Z b x * Z a y), sum_X_row_smul h (fun x y => Z x b * Z y c)]
    at e
  have n1 : c ≠ Fin.rev b := fun hh => h₂ (by rw [hh, Fin.rev_rev])
  simp only [if_neg hbc.ne', if_neg hab.ne', if_neg n1, if_neg h₁, if_neg (not_lt.2 hbc.le),
    if_pos hab, one_smul, add_zero, sub_zero] at e
  rw [e]
  abel

/-- The commutator of two entries in a row, above the diagonal. -/
theorem commutator_upper {a b c : Fin n} (hab : a < b)
    (hbc : b < c) (h₁ : b ≠ Fin.rev a) (h₂ : b ≠ Fin.rev c) :
    (q - q⁻¹) • (Z b b * Z a c) = Z a b * Z b c - Z b c * Z a b := by
  have e := (d.intertwines_braidWord_iff).1 hZ b a b c
  rw [sum_X_col_smul h (fun x y => Z b x * Z a y), sum_X_row_smul h (fun x y => Z x b * Z y c)]
    at e
  have n1 : c ≠ Fin.rev b := fun hh => h₂ (by rw [hh, Fin.rev_rev])
  simp only [if_neg hbc.ne, if_neg hab.ne, if_neg n1, if_neg h₁, if_pos hbc,
    if_neg (not_lt.2 hab.le), one_smul, add_zero, sub_zero] at e
  rw [← e]
  abel

/-- Two steps across the middle below the diagonal, in the even series. -/
theorem middle_lower {m : ℕ} (hn : n = 2 * m + 4) (hlow : ∀ i j, i < j → Z i j = 0)
    {u lo hi w : Fin n} (hu : (u : ℕ) = m) (hlo : (lo : ℕ) = m + 1) (hhi : (hi : ℕ) = m + 2)
    (hw : (w : ℕ) = m + 3) :
    ((q - q⁻¹) * (1 - ((ε : ℤ) : k) * q ^ ((ε : ℤ) - 1))) • (Z lo lo * Z hi u) =
        Z lo u * Z hi lo - q⁻¹ • (Z hi lo * Z lo u) ∧
      (q - q⁻¹) • (Z hi hi * Z w lo) =
        q⁻¹ • (Z hi lo * Z w hi) - Z w hi * Z hi lo -
          ((q - q⁻¹) * (vectorWeight ε n q w / vectorWeight ε n q hi)) • (Z hi u * Z w w) := by
  have hr : ∀ x : Fin n, (Fin.rev x : ℕ) = n - 1 - x := fun x => by rw [Fin.val_rev]; omega
  have r1 : Fin.rev lo = hi := Fin.ext (by rw [hr]; omega)
  have r2 : Fin.rev hi = lo := Fin.ext (by rw [hr]; omega)
  have r3 : Fin.rev u = w := Fin.ext (by rw [hr]; omega)
  have r4 : Fin.rev w = u := Fin.ext (by rw [hr]; omega)
  have o1 : u < lo := Fin.lt_def.2 (by omega)
  have o2 : lo < hi := Fin.lt_def.2 (by omega)
  have o3 : hi < w := Fin.lt_def.2 (by omega)
  have o4 : u < hi := o1.trans o2
  constructor
  · have e := (d.intertwines_braidWord_iff).1 hZ lo hi lo u
    rw [sum_X_col_smul h (fun x y => Z lo x * Z hi y),
      sum_X_row_smul h (fun x y => Z x lo * Z y u)] at e
    rw [if_neg o1.ne', if_neg (show u ≠ Fin.rev lo by rw [r1]; exact o4.ne),
      if_neg (not_lt.2 o1.le), if_neg (show u ≠ Fin.rev lo by rw [r1]; exact o4.ne),
      if_neg o2.ne', if_pos r2.symm, if_pos o2, if_pos r2.symm, one_smul, add_zero, sub_zero,
      Finset.sum_eq_single lo (fun a _ ha => ?_) (by simp)] at e
    · rw [if_pos o2, r1, show vectorWeight ε n q lo = 1 by simp [vectorWeight]; omega,
        show vectorWeight ε n q hi = ((ε : ℤ) : k) * q ^ ((ε : ℤ) - 1) from ?_] at e
      · rw [e, div_one]
        module
      · have hρ : vectorRho ε n hi = (ε : ℤ) - 1 := by
          rw [vectorRho, show ((n : ℤ) - 1 - 2 * (hi : ℕ)) = -1 by omega,
            sign_eq_neg_one_iff.2 (by norm_num)]
          simp
          ring
        rw [vectorWeight, if_neg (by omega), hρ]
    · split_ifs with hlt
      · rw [hlow a lo (lt_of_le_of_ne (Fin.le_def.2 (by
          have := Fin.lt_def.1 hlt; omega)) ha)]
        simp
      · rfl
  · have e := (d.intertwines_braidWord_iff).1 hZ hi w hi lo
    rw [sum_X_col_smul h (fun x y => Z hi x * Z w y),
      sum_X_row_smul h (fun x y => Z x hi * Z y lo)] at e
    rw [if_neg o2.ne', if_pos r2.symm, if_neg (not_lt.2 o2.le), if_pos r2.symm,
      if_neg o3.ne', if_neg (show hi ≠ Fin.rev w by rw [r4]; exact o4.ne'), if_pos o3,
      if_neg (show hi ≠ Fin.rev w by rw [r4]; exact o4.ne'), one_smul, add_zero, sub_zero,
      Finset.sum_eq_single w (fun b _ hb => ?_) (by simp)] at e
    · rw [if_pos o3, r4] at e
      rw [sub_eq_iff_eq_add.1 e]
      module
    · split_ifs with hlt
      · rw [hlow w b (Fin.lt_def.2 (by
          have := Fin.lt_def.1 hlt; have : (b : ℕ) ≠ w := fun e => hb (Fin.ext e); omega))]
        simp
      · rfl

/-- Two steps across the middle above the diagonal, in the even series. -/
theorem middle_upper {m : ℕ} (hn : n = 2 * m + 4) (hup : ∀ i j, j < i → Z i j = 0)
    {u lo hi w : Fin n} (hu : (u : ℕ) = m) (hlo : (lo : ℕ) = m + 1) (hhi : (hi : ℕ) = m + 2)
    (hw : (w : ℕ) = m + 3) :
    ((q - q⁻¹) * (1 - ((ε : ℤ) : k) * q ^ ((ε : ℤ) - 1))) • (Z lo lo * Z u hi) =
        Z u lo * Z lo hi - q⁻¹ • (Z lo hi * Z u lo) ∧
      (q - q⁻¹) • (Z hi hi * Z lo w) =
        q⁻¹ • (Z lo hi * Z hi w) - Z hi w * Z lo hi -
          ((q - q⁻¹) * (vectorWeight ε n q lo / vectorWeight ε n q u)) • (Z u hi * Z w w) := by
  have hr : ∀ x : Fin n, (Fin.rev x : ℕ) = n - 1 - x := fun x => by rw [Fin.val_rev]; omega
  have r1 : Fin.rev lo = hi := Fin.ext (by rw [hr]; omega)
  have r2 : Fin.rev hi = lo := Fin.ext (by rw [hr]; omega)
  have r3 : Fin.rev u = w := Fin.ext (by rw [hr]; omega)
  have r4 : Fin.rev w = u := Fin.ext (by rw [hr]; omega)
  have o1 : u < lo := Fin.lt_def.2 (by omega)
  have o2 : lo < hi := Fin.lt_def.2 (by omega)
  have o3 : hi < w := Fin.lt_def.2 (by omega)
  have o4 : u < hi := o1.trans o2
  constructor
  · have e := (d.intertwines_braidWord_iff).1 hZ lo u lo hi
    rw [sum_X_col_smul h (fun x y => Z lo x * Z u y),
      sum_X_row_smul h (fun x y => Z x lo * Z y hi)] at e
    rw [if_neg o2.ne, if_pos r1.symm, if_pos o2, if_pos r1.symm, if_neg o1.ne,
      if_neg (show lo ≠ Fin.rev u by rw [r3]; exact (o2.trans o3).ne), if_neg (not_lt.2 o1.le),
      if_neg (show lo ≠ Fin.rev u by rw [r3]; exact (o2.trans o3).ne), one_smul, add_zero,
      sub_zero, Finset.sum_eq_single hi (fun b _ hb => ?_) (by simp)] at e
    · rw [if_pos o2, r2, show vectorWeight ε n q lo = 1 by simp [vectorWeight]; omega,
        show vectorWeight ε n q hi = ((ε : ℤ) : k) * q ^ ((ε : ℤ) - 1) from ?_] at e
      · rw [← e, div_one]
        module
      · have hρ : vectorRho ε n hi = (ε : ℤ) - 1 := by
          rw [vectorRho, show ((n : ℤ) - 1 - 2 * (hi : ℕ)) = -1 by omega,
            sign_eq_neg_one_iff.2 (by norm_num)]
          simp
          ring
        rw [vectorWeight, if_neg (by omega), hρ]
    · split_ifs with hlt
      · rw [hup lo (Fin.rev b) (Fin.lt_def.2 (by
          rw [hr]; have := Fin.lt_def.1 hlt
          have : (b : ℕ) ≠ hi := fun e => hb (Fin.ext e); omega))]
        simp
      · rfl
  · have e := (d.intertwines_braidWord_iff).1 hZ hi lo hi w
    rw [sum_X_col_smul h (fun x y => Z hi x * Z lo y),
      sum_X_row_smul h (fun x y => Z x hi * Z y w)] at e
    rw [if_neg o3.ne, if_neg (show w ≠ Fin.rev hi by rw [r2]; exact (o2.trans o3).ne'),
      if_pos o3, if_neg (show w ≠ Fin.rev hi by rw [r2]; exact (o2.trans o3).ne'),
      if_neg o2.ne, if_pos r1.symm, if_neg (not_lt.2 o2.le), if_pos r1.symm, one_smul, add_zero,
      sub_zero, Finset.sum_eq_single u (fun a _ ha => ?_) (by simp)] at e
    · rw [if_pos o1, r3] at e
      rw [eq_sub_iff_add_eq.2 (show (q - q⁻¹) • (Z hi hi * Z lo w) + Z hi w * Z lo hi = _ from
        (add_comm _ _).trans e)]
      module
    · split_ifs with hlt
      · rw [hup (Fin.rev a) w (Fin.lt_def.2 (by
          rw [hr]; have := Fin.lt_def.1 hlt
          have : (a : ℕ) ≠ u := fun e => ha (Fin.ext e); omega))]
        simp
      · rfl

/-- A subalgebra with the entries near the diagonal of a triangular solution and inverses of the
diagonal entries contains all entries. -/
theorem mem_of_triangular
    (htri : (∀ i j, i < j → Z i j = 0) ∨ (∀ i j, j < i → Z i j = 0))
    (hq : q ^ 2 + 1 ≠ 0) (A : Subalgebra k E) (hdiag : ∀ i, Z i i ∈ A)
    (hinv : ∀ i, ∃ z ∈ A, z * Z i i = 1)
    (hadj : ∀ i j : Fin n, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → Z i j ∈ A)
    (hmid : ε = 1 → ∀ i j : Fin n, ((i : ℕ) + 2 = j ∨ (j : ℕ) + 2 = i) →
      ((i : ℕ) + j + 2 = n ∨ (i : ℕ) + j = n) → Z i j ∈ A) :
    ∀ i j, Z i j ∈ A := by
  have hqh : q - q⁻¹ ≠ 0 := fun h0 => d.hz (by
    rw [h.q_eq]
    have hq0 : q ≠ 0 := h.q_eq ▸ d.hq
    field_simp at h0
    linear_combination h0)
  have cancel : ∀ (b : Fin n) (c : k) (x : E), c ≠ 0 → c • (Z b b * x) ∈ A → x ∈ A := by
    intro b c x hc hx
    obtain ⟨z, hz, hz1⟩ := hinv b
    have := A.mul_mem hz (A.smul_mem hx c⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, ← mul_assoc, hz1, one_mul] at this
  -- the coefficient across the middle of the symplectic series
  have hC : ε ≠ 1 → (q - q⁻¹) * (1 - ((ε : ℤ) : k) * q ^ ((ε : ℤ) - 1)) ≠ 0 := fun he => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact absurd rfl he
    refine mul_ne_zero hqh fun h0 => hq ?_
    have hq0 : q ≠ 0 := h.q_eq ▸ d.hq
    norm_num at h0
    field_simp at h0
    linear_combination h0
  suffices ∀ D : ℕ, ∀ i j : Fin n, (j : ℕ) + D = i ∨ (i : ℕ) + D = j → Z i j ∈ A by
    intro i j
    rcases le_total (i : ℕ) j with hij | hij
    · exact this ((j : ℕ) - i) i j (by omega)
    · exact this ((i : ℕ) - j) i j (by omega)
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro i j hij
  rcases D with - | - | D
  · rw [show j = i from Fin.ext (by omega)]; exact hdiag i
  · exact hadj i j (by omega)
  -- the entry between
  have hr : ∀ x : Fin n, (Fin.rev x : ℕ) = n - 1 - x := fun x => by rw [Fin.val_rev]; omega
  by_cases hb : ∃ b : Fin n, ((i : ℕ) < b ∧ (b : ℕ) < j ∨ (j : ℕ) < b ∧ (b : ℕ) < i) ∧
      b ≠ Fin.rev i ∧ b ≠ Fin.rev j
  · obtain ⟨b, hbw, h₁, h₂⟩ := hb
    have m1 : Z i b ∈ A := by
      rcases le_total (i : ℕ) b with h' | h'
      · exact ih ((b : ℕ) - i) (by omega) i b (by omega)
      · exact ih ((i : ℕ) - b) (by omega) i b (by omega)
    have m2 : Z b j ∈ A := by
      rcases le_total (b : ℕ) j with h' | h'
      · exact ih ((j : ℕ) - b) (by omega) b j (by omega)
      · exact ih ((b : ℕ) - j) (by omega) b j (by omega)
    rcases htri with hlow | hup
    · by_cases hlt : i < j
      · rw [hlow i j hlt]; exact A.zero_mem
      refine cancel b _ _ hqh ?_
      rw [commutator_lower h hZ (a := i) (c := j) (Fin.lt_def.2 (by
        have := mt Fin.lt_def.2 hlt; omega)) (Fin.lt_def.2 (by
        have := mt Fin.lt_def.2 hlt; omega)) h₁ h₂]
      exact A.sub_mem (A.mul_mem m2 m1) (A.mul_mem m1 m2)
    · by_cases hlt : j < i
      · rw [hup i j hlt]; exact A.zero_mem
      refine cancel b _ _ hqh ?_
      rw [commutator_upper h hZ (a := i) (c := j) (Fin.lt_def.2 (by
        have := mt Fin.lt_def.2 hlt; omega)) (Fin.lt_def.2 (by
        have := mt Fin.lt_def.2 hlt; omega)) h₁ h₂]
      exact A.sub_mem (A.mul_mem m1 m2) (A.mul_mem m2 m1)
  -- two steps across the middle of an even series
  push Not at hb
  have key : D = 0 ∧ ((i : ℕ) + j + 2 = n ∨ (i : ℕ) + j = n) := by
    rcases hij with hij | hij
    · have hb1 := hb ⟨(j : ℕ) + 1, by omega⟩ (by simp; omega)
      have hb2 : D ≠ 0 → _ := fun hD => hb ⟨(j : ℕ) + 2, by omega⟩ (by simp; omega)
      simp only [ne_eq, Fin.ext_iff, hr] at hb1 hb2
      omega
    · have hb1 := hb ⟨(i : ℕ) + 1, by omega⟩ (by simp; omega)
      have hb2 : D ≠ 0 → _ := fun hD => hb ⟨(i : ℕ) + 2, by omega⟩ (by simp; omega)
      simp only [ne_eq, Fin.ext_iff, hr] at hb1 hb2
      omega
  obtain ⟨rfl, hpos⟩ := key
  by_cases he : ε = 1
  · exact hmid he i j (by omega) hpos
  obtain ⟨m, hn⟩ : ∃ m, n = 2 * m + 4 := by
    refine ⟨n / 2 - 2, ?_⟩
    omega
  let u : Fin n := ⟨m, by omega⟩
  let lo : Fin n := ⟨m + 1, by omega⟩
  let hi : Fin n := ⟨m + 2, by omega⟩
  let w : Fin n := ⟨m + 3, by omega⟩
  have hu : (u : ℕ) = m := rfl
  have hlo : (lo : ℕ) = m + 1 := rfl
  have hhi : (hi : ℕ) = m + 2 := rfl
  have hw : (w : ℕ) = m + 3 := rfl
  have adj : ∀ x y : Fin n, ((x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x) → Z x y ∈ A := hadj
  rcases htri with hlow | hup
  · by_cases hlt : i < j
    · rw [hlow i j hlt]; exact A.zero_mem
    obtain ⟨e1, e2⟩ := middle_lower h hZ hn hlow hu hlo hhi hw
    have hA : Z hi u ∈ A := cancel lo _ _ (hC he) (by
      rw [e1]
      exact A.sub_mem (A.mul_mem (adj _ _ (by omega)) (adj _ _ (by omega)))
        (A.smul_mem (A.mul_mem (adj _ _ (by omega)) (adj _ _ (by omega))) _))
    have hlt' := mt Fin.lt_def.2 hlt
    rcases hpos with hp | hp
    · rw [show i = hi from Fin.ext (by omega), show j = u from Fin.ext (by omega)]; exact hA
    · rw [show i = w from Fin.ext (by omega), show j = lo from Fin.ext (by omega)]
      refine cancel hi _ _ hqh ?_
      rw [e2]
      exact A.sub_mem (A.sub_mem (A.smul_mem (A.mul_mem (adj _ _ (by omega))
        (adj _ _ (by omega))) _) (A.mul_mem (adj _ _ (by omega)) (adj _ _ (by omega))))
        (A.smul_mem (A.mul_mem hA (hdiag w)) _)
  · by_cases hlt : j < i
    · rw [hup i j hlt]; exact A.zero_mem
    obtain ⟨e1, e2⟩ := middle_upper h hZ hn hup hu hlo hhi hw
    have hA : Z u hi ∈ A := cancel lo _ _ (hC he) (by
      rw [e1]
      exact A.sub_mem (A.mul_mem (adj _ _ (by omega)) (adj _ _ (by omega)))
        (A.smul_mem (A.mul_mem (adj _ _ (by omega)) (adj _ _ (by omega))) _))
    have hlt' := mt Fin.lt_def.2 hlt
    rcases hpos with hp | hp
    · rw [show i = u from Fin.ext (by omega), show j = hi from Fin.ext (by omega)]; exact hA
    · rw [show i = lo from Fin.ext (by omega), show j = w from Fin.ext (by omega)]
      refine cancel hi _ _ hqh ?_
      rw [e2]
      exact A.sub_mem (A.sub_mem (A.smul_mem (A.mul_mem (adj _ _ (by omega))
        (adj _ _ (by omega))) _) (A.mul_mem (adj _ _ (by omega)) (adj _ _ (by omega))))
        (A.smul_mem (A.mul_mem hA (hdiag w)) _)

end Closure

end BMW.Datum
