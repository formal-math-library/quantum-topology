/-
The blocks of the classical vector data are natural for the vector representations.
-/
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.Hopf.FRT.BlockNatural
import Canon.Lemmas.Hopf.FRT.ClassicalBridge
import Canon.QuantumGroup.Hopf

/-!
# The vector representations make the blocks natural

Outside type `A` the weights of the vector representation give the diagonal of the blocks, the
slices of the blocks next to the diagonal are the matrices of `F i` and of `E i` in the gauged
basis up to diagonal factors, and the simple roots separate weights. So the blocks of the datum of
the series are natural for the gauged vector representation.

## Main results

* `ClassicalSeries.blockDiag_eq_zpow`.
* `ClassicalSeries.isNatural_blocks`.
-/

open scoped TensorProduct

open Finset Matrix Coalgebra Bialgebra.FRT BMW.Datum QuantumGroup

universe u

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} (hS : S ≠ A) {n : ℕ}

/-- The sign `-σ s σ u q ^ (ρ u - ρ s)` that relates the two entries of a root matrix. -/
def pairSign (S : ClassicalSeries) (n : ℕ) (t : kˣ) (s u : Fin (S.dim n)) : k :=
  -(S.formSign n u * S.formSign n s *
    ((t ^ (S.rhoExponent n u - S.rhoExponent n s) : kˣ) : k))

/-- The `i`-th simple root leads from the weight of the `s`-th to that of the `u`-th basis vector,
and the matrices of `F i` and `E i` have their entries at these two and at the opposite ones, in
the ratios that the blocks of the datum have. -/
def IsRootPair (S : ClassicalSeries) (n : ℕ) (t : kˣ) (i : Fin (S.rank n))
    (s u : Fin (S.dim n)) : Prop :=
  (∀ l, S.vectorWeight n u l = S.vectorWeight n s l + S.simpleRoot n i l) ∧
  ∃ a b a' b' : k,
    S.vectorF n t i = Matrix.single s u a + Matrix.single (Fin.rev u) (Fin.rev s) b ∧
    S.vectorE n t i = Matrix.single u s a' + Matrix.single (Fin.rev s) (Fin.rev u) b' ∧
    ((u = Fin.rev s ∧ a + b ≠ 0 ∧ a' + b' ≠ 0) ∨ (u ≠ Fin.rev s ∧ a ≠ 0 ∧ a' ≠ 0 ∧
      b * (if u = Fin.rev u then 1 else ((t ^ S.scale : kˣ) : k)⁻¹) = S.pairSign n t s u * a ∧
      b' * (if s = Fin.rev s then 1 else ((t ^ S.scale : kˣ) : k)⁻¹) =
        S.pairSign n t (Fin.rev u) (Fin.rev s) * a'))

/-- A matrix unit at given numbers. -/
theorem unitAt_eq_single {N : ℕ} {a b : ℕ} (x y : Fin N) (hx : a = (x : ℕ))
    (hy : b = (y : ℕ)) : unitAt N a b = Matrix.single x y (1 : k) := by
  subst hx hy
  ext i j
  simp [unitAt, Matrix.single_apply, Fin.val_inj, eq_comm]

include hS

/-- The product of two weights of the vector representation. -/
theorem vectorWeight_dotProduct (s a : Fin (S.dim n)) :
    S.vectorWeight n s ⬝ᵥ S.vectorWeight n a =
      if s = a then (if s = Fin.rev s then 0 else 1) else if s = Fin.rev a then -1 else 0 := by
  have hN := dim_eq hS n
  have h : ∀ x y : ℕ, ∑ l : Fin n, (if (l : ℕ) = x then (1 : ℤ) else 0) *
      (if (l : ℕ) = y then (1 : ℤ) else 0) = if x = y ∧ x < n then 1 else 0 := fun x y => by
    by_cases hx : x < n
    · rw [Finset.sum_eq_single ⟨x, hx⟩ (fun l _ hl => by
        rw [if_neg fun e => hl (Fin.ext e), zero_mul]) (by simp)]
      simp [hx]
    · rw [if_neg fun e => hx e.2]
      exact Finset.sum_eq_zero fun l _ => by
        rw [if_neg fun e : (l : ℕ) = x => hx (e ▸ l.2), zero_mul]
  simp only [dotProduct, ClassicalSeries.vectorWeight, ne_eq, hS, not_false_eq_true, true_and,
    sub_mul, mul_sub, Finset.sum_sub_distrib, h, Fin.ext_iff, Fin.val_rev]
  have := s.isLt
  have := a.isLt
  split_ifs at hN <;> split_ifs <;> omega

/-- The diagonal of the blocks is `q` to the product of the weights. -/
theorem blockDiag_eq_zpow (t : kˣ) (s a : Fin (S.dim n)) :
    blockDiag ((t ^ S.scale : kˣ) : k) s a =
      ((t ^ ((S.scale : ℤ) * (S.vectorWeight n s ⬝ᵥ S.vectorWeight n a)) : kˣ) : k) := by
  rw [vectorWeight_dotProduct hS, BMW.Datum.blockDiag, zpow_mul, zpow_natCast]
  split_ifs <;> simp

/-- A root whose matrices are a transposed pair with opposite entries. -/
theorem isRootPair_of_signs {t : kˣ} {i : Fin (S.rank n)} {s u : Fin (S.dim n)} {c : k}
    (hc : c ≠ 0) (hroot : ∀ l, S.vectorWeight n u l = S.vectorWeight n s l + S.simpleRoot n i l)
    (hF : S.vectorF n t i = (S.vectorE n t i).transpose)
    (hE : S.vectorE n t i = Matrix.single u s c + Matrix.single (Fin.rev s) (Fin.rev u) (-c))
    (hus : u ≠ Fin.rev s) (hu : u ≠ Fin.rev u) (hs : s ≠ Fin.rev s)
    (hsign : S.formSign (k := k) n u * S.formSign n s = 1)
    (hsign' : S.formSign (k := k) n (Fin.rev s) * S.formSign n (Fin.rev u) = 1)
    (hρ : S.rhoExponent n u - S.rhoExponent n s = -(S.scale : ℤ)) :
    S.IsRootPair n t i s u := by
  refine ⟨hroot, c, -c, c, -c, ?_, hE, Or.inr ⟨hus, hc, hc, ?_, ?_⟩⟩
  · rw [hF, hE, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single]
  all_goals
    simp only [hu, hs, if_false, pairSign, hsign, hsign', rhoExponent_rev hS, neg_sub_neg, hρ,
      zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val]
    ring

omit hS in
/-- The opposite of an index as a number. -/
theorem val_rev_eq (x : Fin (S.dim n)) : (Fin.rev x : ℕ) = S.dim n - 1 - x := by
  rw [Fin.val_rev]
  omega

/-- The pairs along the chain. -/
theorem isRootPair_chain (t : kˣ) {s u : Fin (S.dim n)} {i : Fin (S.rank n)}
    (hi : (i : ℕ) + 1 < n)
    (hpos : ((s : ℕ) = i ∧ (u : ℕ) = i + 1) ∨
      ((u : ℕ) + i + 1 = S.dim n ∧ (s : ℕ) + i + 2 = S.dim n)) :
    S.IsRootPair n t i s u := by
  have hN := dim_eq hS n
  have hr := val_rev_eq (S := S) (n := n)
  have hn2 : 2 * n ≤ S.dim n := by split_ifs at hN <;> omega
  have hE : S.vectorE n t i = (unitAt (S.dim n) (i + 1) i : Matrix _ _ k) -
      unitAt (S.dim n) (S.dim n - 1 - i) (S.dim n - 2 - i) := by
    simp [vectorE, hi, hS]
  have hF : S.vectorF n t i = (S.vectorE n t i).transpose := by
    rw [vectorF, if_neg]
    simp only [not_and]
    omega
  obtain ⟨c, hc⟩ : ∃ c : k, c = (if (s : ℕ) = i then 1 else -1) := ⟨_, rfl⟩
  refine isRootPair_of_signs hS (c := c) (by rw [hc]; split_ifs <;> simp) (fun l => ?_) hF ?_
    (fun e => ?_) (fun e => ?_) (fun e => ?_) ?_ ?_ ?_
  · have := l.isLt
    simp only [ClassicalSeries.vectorWeight, simpleRoot, ne_eq, hS, not_false_eq_true, true_and,
      if_pos hi, hr]
    rcases hpos with hpos | hpos <;> split_ifs <;> omega
  · rcases hpos with hpos | hpos
    · rw [hE, unitAt_eq_single u s hpos.2.symm hpos.1.symm,
        unitAt_eq_single (Fin.rev s) (Fin.rev u) (by rw [hr]; omega) (by rw [hr]; omega), hc,
        if_pos hpos.1, sub_eq_add_neg, ← Matrix.single_neg]
    · rw [hE, unitAt_eq_single (Fin.rev s) (Fin.rev u) (by rw [hr]; omega) (by rw [hr]; omega),
        unitAt_eq_single u s (by omega) (by omega), hc,
        if_neg (show (s : ℕ) ≠ i by omega), neg_neg, sub_eq_add_neg, ← Matrix.single_neg, add_comm]
  iterate 3
    have := congrArg Fin.val e
    rw [hr] at this
    omega
  iterate 2
    by_cases hC : S = C
    · subst hC
      simp only [reduceCtorEq, if_false] at hN
      simp only [formSign, true_and, hr]
      split_ifs <;> first | omega | simp
    · simp [formSign, hC]
  rcases S with _ | ⟨_ | _⟩ | _
  · exact absurd rfl hS
  all_goals
    simp only [reduceCtorEq, if_false, if_true, ClassicalSeries.orthogonal.injEq,
      Bool.false_eq_true] at hN
    simp only [rhoExponent, scale]
    split_ifs <;> omega

omit hS

/-- The pairs of the second root at the fork of type `D`. -/
theorem isRootPair_fork (t : kˣ) (hn : 2 ≤ n) {s u : Fin (D.dim n)}
    {i : Fin (D.rank n)} (hi : (i : ℕ) + 1 = n) (hsu : (s : ℕ) + 2 = u)
    (hpos : (u : ℕ) = n ∨ (s : ℕ) + 1 = n) : D.IsRootPair n t i s u := by
  have hS : (D : ClassicalSeries) ≠ A := by simp
  have hr := val_rev_eq (S := D) (n := n)
  have hN : D.dim n = 2 * n := rfl
  obtain ⟨c, hc⟩ : ∃ c : k, c = (if (u : ℕ) = n then 1 else -1) := ⟨_, rfl⟩
  have hF : D.vectorF n t i = (D.vectorE n t i).transpose := by simp [vectorF]
  refine isRootPair_of_signs hS (c := c) (by rw [hc]; split_ifs <;> simp) (fun l => ?_) hF ?_
    (fun e => ?_) (fun e => ?_) (fun e => ?_) ?_ ?_ ?_
  · have := l.isLt
    simp only [ClassicalSeries.vectorWeight, simpleRoot, ne_eq, hS, not_false_eq_true, true_and,
      if_neg (show ¬(i : ℕ) + 1 < n by omega), hr]
    split_ifs <;> omega
  · simp only [vectorE, if_neg (show ¬(i : ℕ) + 1 < n by omega)]
    rcases hpos with hu | hu
    · rw [unitAt_eq_single u s (by omega) (by omega),
        unitAt_eq_single (Fin.rev s) (Fin.rev u) (by rw [hr]; omega) (by rw [hr]; omega), hc,
        if_pos hu, sub_eq_add_neg, ← Matrix.single_neg]
    · rw [unitAt_eq_single (Fin.rev s) (Fin.rev u) (by rw [hr]; omega) (by rw [hr]; omega),
        unitAt_eq_single u s (by omega) (by omega), hc, if_neg (show (u : ℕ) ≠ n by omega), neg_neg,
        sub_eq_add_neg, ← Matrix.single_neg, add_comm]
  iterate 3
    have := congrArg Fin.val e
    rw [hr] at this
    omega
  iterate 2 simp [formSign]
  simp only [rhoExponent, scale]
  split_ifs <;> omega

/-- The pairs of the short root of type `B`. -/
theorem isRootPair_short (t : kˣ) (hT : (t : k) + ↑t⁻¹ ≠ 0) {s u : Fin (B.dim n)}
    {i : Fin (B.rank n)} (hi : (i : ℕ) + 1 = n) (hsu : (s : ℕ) + 1 = u)
    (hpos : (u : ℕ) = n ∨ (s : ℕ) = n) : B.IsRootPair n t i s u := by
  have hS : (B : ClassicalSeries) ≠ A := by simp
  have hr := val_rev_eq (S := B) (n := n)
  have hN : B.dim n = 2 * n + 1 := rfl
  have hEn : ¬(i : ℕ) + 1 < n := by omega
  have ht : (t : k) ≠ 0 := t.ne_zero
  have hFv : B.vectorF n t i = ((t : k) + ↑t⁻¹) •
      (unitAt (B.dim n) (n - 1) n - (↑t⁻¹ : k) • unitAt (B.dim n) n (n + 1)) := by
    simp [vectorF, hi]
  have hEv : B.vectorE n t i =
      unitAt (B.dim n) n (n - 1) - (t : k) • unitAt (B.dim n) (n + 1) n := by
    simp [vectorE, hEn]
  refine ⟨fun l => ?_, ?_⟩
  · have := l.isLt
    simp only [ClassicalSeries.vectorWeight, simpleRoot, ne_eq, hS, not_false_eq_true, true_and,
      if_neg hEn, hr]
    split_ifs <;> omega
  have hscale : ((t ^ B.scale : kˣ) : k) = (t : k) ^ 2 := by simp [scale]
  have hρ : B.rhoExponent n u - B.rhoExponent n s = -1 := by
    simp only [rhoExponent]
    split_ifs <;> omega
  have hsign : B.pairSign n t s u = -(t : k)⁻¹ ∧
      B.pairSign n t (Fin.rev u) (Fin.rev s) = -(t : k)⁻¹ := by
    simp only [pairSign, formSign, reduceCtorEq, false_and, if_false, rhoExponent_rev hS,
      neg_sub_neg, hρ, mul_one, one_mul, zpow_neg, zpow_one, Units.val_inv_eq_inv_val, and_self]
  rw [hscale, hsign.1, hsign.2, hFv, hEv]
  rcases hpos with hu | hu
  · refine ⟨(t : k) + ↑t⁻¹, -(((t : k) + ↑t⁻¹) * ↑t⁻¹), 1, -(t : k), ?_, ?_,
      Or.inr ⟨fun e => ?_, hT, one_ne_zero, ?_, ?_⟩⟩
    · rw [unitAt_eq_single s u (by omega) (by omega),
        unitAt_eq_single (Fin.rev u) (Fin.rev s) (by rw [hr]; omega) (by rw [hr]; omega)]
      simp [Matrix.smul_single, sub_eq_add_neg, Matrix.single_neg]
    · rw [unitAt_eq_single u s (by omega) (by omega),
        unitAt_eq_single (Fin.rev s) (Fin.rev u) (by rw [hr]; omega) (by rw [hr]; omega)]
      simp [Matrix.smul_single, sub_eq_add_neg, Matrix.single_neg]
    · have := congrArg Fin.val e
      rw [hr] at this
      omega
    · rw [if_pos (show u = Fin.rev u from Fin.ext (by rw [hr]; omega)), mul_one,
        Units.val_inv_eq_inv_val]
      ring
    · rw [if_neg fun e : s = Fin.rev s => by
        have := congrArg Fin.val e
        rw [hr] at this
        omega]
      field_simp
  · refine ⟨-(((t : k) + ↑t⁻¹) * ↑t⁻¹), (t : k) + ↑t⁻¹, -(t : k), 1, ?_, ?_,
      Or.inr ⟨fun e => ?_, neg_ne_zero.2 (mul_ne_zero hT (Units.ne_zero _)), by simp, ?_, ?_⟩⟩
    · rw [unitAt_eq_single (Fin.rev u) (Fin.rev s) (by rw [hr]; omega) (by rw [hr]; omega),
        unitAt_eq_single s u (by omega) (by omega)]
      simp [Matrix.smul_single, sub_eq_add_neg, Matrix.single_neg]
      exact add_comm _ _
    · rw [unitAt_eq_single (Fin.rev s) (Fin.rev u) (by rw [hr]; omega) (by rw [hr]; omega),
        unitAt_eq_single u s (by omega) (by omega)]
      simp [Matrix.smul_single, sub_eq_add_neg, Matrix.single_neg]
      exact add_comm _ _
    · have := congrArg Fin.val e
      rw [hr] at this
      omega
    · rw [if_neg fun e : u = Fin.rev u => by
        have := congrArg Fin.val e
        rw [hr] at this
        omega, Units.val_inv_eq_inv_val]
      field_simp
    · rw [if_pos (show s = Fin.rev s from Fin.ext (by rw [hr]; omega))]
      field_simp

/-- The pair of the long root of type `C`. -/
theorem isRootPair_long (t : kˣ) {s u : Fin (C.dim n)} {i : Fin (C.rank n)}
    (hi : (i : ℕ) + 1 = n) (hsu : (s : ℕ) + 1 = n) (hu : (u : ℕ) = n) :
    C.IsRootPair n t i s u := by
  have hS : (C : ClassicalSeries) ≠ A := by simp
  have hr := val_rev_eq (S := C) (n := n)
  have hN : C.dim n = 2 * n := rfl
  have hEn : ¬(i : ℕ) + 1 < n := by omega
  refine ⟨fun l => ?_, 1, 0, 1, 0, ?_, ?_,
    Or.inl ⟨Fin.ext (by rw [hr]; omega), by simp, by simp⟩⟩
  · have := l.isLt
    simp only [ClassicalSeries.vectorWeight, simpleRoot, ne_eq, hS, not_false_eq_true, true_and,
      if_neg hEn, hr]
    split_ifs <;> omega
  · simp [vectorF, vectorE, hEn,
      unitAt_eq_single (k := k) u s (show n = (u : ℕ) by omega) (show n - 1 = (s : ℕ) by omega)]
  · simp [vectorE, hEn,
      unitAt_eq_single (k := k) u s (show n = (u : ℕ) by omega) (show n - 1 = (s : ℕ) by omega)]

include hS

/-- Every entry of a block next to the diagonal is zero or belongs to a simple root. -/
theorem exists_isRootPair (hn : S.minParam ≤ n) (t : kˣ) (hT : (t : k) + ↑t⁻¹ ≠ 0)
    {s u : Fin (S.dim n)} (hsu : IsNear S.formParity (S.dim n) s u) :
    (S.formParity = 1 ∧ (s : ℕ) + 1 = u ∧ (s : ℕ) + u + 1 = S.dim n) ∨
      ∃ i, S.IsRootPair n t i s u := by
  have := u.isLt
  have hN := dim_eq hS n
  rcases S with _ | ⟨_ | _⟩ | _
  · exact absurd rfl hS
  all_goals
    simp only [minParam, reduceCtorEq, if_false, if_true, ClassicalSeries.orthogonal.injEq,
      Bool.false_eq_true] at hn hN
    simp only [IsNear, formParity, reduceCtorEq, if_false, if_true, true_and] at hsu ⊢
  · have hD : D.dim n = 2 * n := rfl
    by_cases h3 : (s : ℕ) + 1 = u ∧ (s : ℕ) + u + 1 = D.dim n
    · exact Or.inl h3
    refine Or.inr ?_
    by_cases h2 : (s : ℕ) + 2 = u
    · exact ⟨⟨n - 1, by simp [rank]; omega⟩,
        isRootPair_fork t hn (by simp only; omega) h2 (by omega)⟩
    by_cases h1 : (s : ℕ) + 1 < n
    · exact ⟨⟨s, by simp [rank]; omega⟩, isRootPair_chain hS t h1 (Or.inl ⟨rfl, by simp; omega⟩)⟩
    · exact ⟨⟨2 * n - 1 - u, by simp [rank]; omega⟩, isRootPair_chain hS t (by simp only; omega)
        (Or.inr ⟨by simp only; omega, by simp only; omega⟩)⟩
  · refine Or.inr ?_
    by_cases h1 : (s : ℕ) + 1 < n
    · exact ⟨⟨s, by simp [rank]; omega⟩, isRootPair_chain hS t h1 (Or.inl ⟨rfl, by simp; omega⟩)⟩
    by_cases h2 : n < (s : ℕ)
    · exact ⟨⟨2 * n - u, by simp [rank]; omega⟩, isRootPair_chain hS t (by simp only; omega)
        (Or.inr ⟨by simp only; omega, by simp only; omega⟩)⟩
    exact ⟨⟨n - 1, by simp [rank]; omega⟩,
      isRootPair_short t hT (by simp only; omega) (by omega) (by omega)⟩
  · refine Or.inr ?_
    have h3 : (s : ℕ) + 1 = u := hsu.resolve_right fun e => absurd e.1 (by decide)
    by_cases h1 : (s : ℕ) + 1 < n
    · exact ⟨⟨s, by simp [rank]; omega⟩, isRootPair_chain hS t h1 (Or.inl ⟨rfl, by simp; omega⟩)⟩
    by_cases h2 : n ≤ (s : ℕ)
    · exact ⟨⟨2 * n - 1 - u, by simp [rank]; omega⟩, isRootPair_chain hS t (by simp only; omega)
        (Or.inr ⟨by simp only; omega, by simp only; omega⟩)⟩
    exact ⟨⟨n - 1, by simp [rank]; omega⟩,
      isRootPair_long t (by simp only; omega) (by omega) (by omega)⟩

end ClassicalSeries
