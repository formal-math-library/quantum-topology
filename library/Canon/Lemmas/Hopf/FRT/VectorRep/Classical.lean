/-
The vector representations of types B, C and D.
-/
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.Hopf.FRT.VectorRep.Roots

/-!
# The vector representations of types B, C and D exist

The matrices of the generators are root pairs that shift the weights by the simple roots, so they
satisfy the relations of the quantum group.

* `ClassicalSeries.exists_isVectorRepresentation`: the vector representation, and the diagonal
  action of the whole torus.
-/

open Matrix QuantumGroup QuantumGroup.VectorRep

universe u

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}

/-- The dimension outside type A. -/
theorem two_mul_le_dim (hS : S ≠ A) : 2 * n ≤ S.dim n := by
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;> simp_all [dim]

/-- The weights of the vector representation are the negatives of those of `weight`. -/
theorem vectorWeight_eq (hS : S ≠ A) (a : Fin (S.dim n)) (l : Fin n) :
    S.vectorWeight n a l = -weight n a l := by
  simp only [vectorWeight, weight, hS, ne_eq, not_false_eq_true, true_and, Fin.val_rev]
  have := a.isLt
  split_ifs <;> omega

/-- A root pair by numbers. -/
theorem rootPair_eq_unitAt {N a b c d : ℕ} {x y : Fin N} (w : k) (ha : (x : ℕ) = a)
    (hb : (y : ℕ) = b) (hc : c + b + 1 = N) (hd : d + a + 1 = N) :
    rootPair x y w = unitAt N a b + w • unitAt N c d := by
  subst ha hb
  ext r s
  have h1 : (r = y.rev) ↔ (r : ℕ) = c := by simp only [Fin.ext_iff, Fin.val_rev]; omega
  have h2 : (s = x.rev) ↔ (s : ℕ) = d := by simp only [Fin.ext_iff, Fin.val_rev]; omega
  simp only [rootPair, unitAt, BMW.twoEntry, Matrix.add_apply, Matrix.smul_apply, of_apply, h1, h2,
    ite_and, Fin.ext_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The commutator of a matrix unit and its transpose. -/
theorem rootPair_zero_mul_sub {N : ℕ} (a b : Fin N) :
    rootPair a b (0 : k) * rootPair b a 0 - rootPair b a 0 * rootPair a b 0 =
      diagonal fun x => (((if x = a then 1 else 0) - if x = b then 1 else 0 : ℤ) : k) := by
  have key : ∀ u v : Fin N, rootPair u v (0 : k) = single u v 1 := fun u v => by
    ext x y
    simp only [rootPair, BMW.twoEntry, of_apply, single, ite_self, add_zero, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  rw [key, key, single_mul_single_same, single_mul_single_same, one_mul]
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · simp [Matrix.sub_apply, single, eq_comm]
  · simp only [Matrix.sub_apply, diagonal_apply_ne _ hxy]
    simp only [single, of_apply]
    rw [if_neg (fun h => hxy (h.1.symm.trans h.2)), if_neg (fun h => hxy (h.1.symm.trans h.2)),
      sub_zero]

/-- The raising matrices along the chain. -/
theorem vectorE_of_lt (hS : S ≠ A) {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n)
    {a b : Fin (S.dim n)} (ha : (a : ℕ) = i + 1) (hb : (b : ℕ) = i) :
    S.vectorE n t i = rootPair a b (-1) := by
  have := two_mul_le_dim (n := n) hS
  simp only [vectorE, if_pos hi, if_neg hS]
  rw [rootPair_eq_unitAt _ ha hb (c := S.dim n - 1 - i) (d := S.dim n - 2 - i) (by omega)
    (by omega), neg_one_smul, sub_eq_add_neg]

/-- The lowering matrices along the chain. -/
theorem vectorF_of_lt (hS : S ≠ A) {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n)
    {a b : Fin (S.dim n)} (ha : (a : ℕ) = i + 1) (hb : (b : ℕ) = i) :
    S.vectorF n t i = rootPair b a (-1) := by
  rw [vectorF, if_neg (by omega), vectorE_of_lt hS hi ha hb]
  ext x y
  simp only [rootPair, BMW.twoEntry, transpose_apply, of_apply]
  split_ifs <;> simp_all

/-- The raising matrix of the short root of type B. -/
theorem vectorE_B {i : Fin (B.rank n)} (hi : (i : ℕ) + 1 = n) {a b : Fin (B.dim n)}
    (ha : (a : ℕ) = n) (hb : (b : ℕ) = i) :
    B.vectorE n t i = rootPair a b (-(t : k)) := by
  simp only [vectorE, if_neg (show ¬(i : ℕ) + 1 < n by omega)]
  have hd : B.dim n = 2 * n + 1 := rfl
  rw [rootPair_eq_unitAt _ ha (hb.trans (show (i : ℕ) = n - 1 by omega)) (c := n + 1) (d := n)
    (by omega) (by omega), neg_smul, sub_eq_add_neg]

/-- The lowering matrix of the short root of type B. -/
theorem vectorF_B {i : Fin (B.rank n)} (hi : (i : ℕ) + 1 = n) {a b : Fin (B.dim n)}
    (ha : (a : ℕ) = n) (hb : (b : ℕ) = i) :
    B.vectorF n t i = ((t : k) + (↑t⁻¹ : k)) • rootPair b a (-(↑t⁻¹ : k)) := by
  rw [vectorF, if_pos ⟨rfl, hi⟩]
  have hd : B.dim n = 2 * n + 1 := rfl
  rw [rootPair_eq_unitAt _ (hb.trans (show (i : ℕ) = n - 1 by omega)) ha (c := n) (d := n + 1)
    (by omega) (by omega), neg_smul, sub_eq_add_neg]

/-- The raising matrix of the long root of type C. -/
theorem vectorE_C {i : Fin (C.rank n)} (hi : (i : ℕ) + 1 = n) {a b : Fin (C.dim n)}
    (ha : (a : ℕ) = n) (hb : (b : ℕ) = i) : C.vectorE n t i = rootPair a b 0 := by
  simp only [vectorE, if_neg (show ¬(i : ℕ) + 1 < n by omega)]
  have hd : C.dim n = 2 * n := rfl
  rw [rootPair_eq_unitAt _ ha (hb.trans (show (i : ℕ) = n - 1 by omega)) (c := n) (d := n - 1)
    (by omega) (by omega), zero_smul, add_zero]

/-- The lowering matrix of the long root of type C. -/
theorem vectorF_C {i : Fin (C.rank n)} (hi : (i : ℕ) + 1 = n) {a b : Fin (C.dim n)}
    (ha : (a : ℕ) = n) (hb : (b : ℕ) = i) : C.vectorF n t i = rootPair b a 0 := by
  rw [vectorF, if_neg (by simp), vectorE_C hi ha hb]
  ext x y
  simp only [rootPair, BMW.twoEntry, transpose_apply, of_apply]
  split_ifs <;> simp_all

/-- The raising matrix of the last root of type D. -/
theorem vectorE_D (hn : 2 ≤ n) {i : Fin (D.rank n)} (hi : (i : ℕ) + 1 = n) {a b : Fin (D.dim n)}
    (ha : (a : ℕ) = n) (hb : (b : ℕ) + 1 = i) : D.vectorE n t i = rootPair a b (-1) := by
  simp only [vectorE, if_neg (show ¬(i : ℕ) + 1 < n by omega)]
  have hd : D.dim n = 2 * n := rfl
  rw [rootPair_eq_unitAt _ ha (show (b : ℕ) = n - 2 by omega) (c := n + 1) (d := n - 1)
    (by omega) (by omega), neg_one_smul, sub_eq_add_neg]

/-- The lowering matrix of the last root of type D. -/
theorem vectorF_D (hn : 2 ≤ n) {i : Fin (D.rank n)} (hi : (i : ℕ) + 1 = n) {a b : Fin (D.dim n)}
    (ha : (a : ℕ) = n) (hb : (b : ℕ) + 1 = i) : D.vectorF n t i = rootPair b a (-1) := by
  rw [vectorF, if_neg (by simp), vectorE_D hn hi ha hb]
  ext x y
  simp only [rootPair, BMW.twoEntry, transpose_apply, of_apply]
  split_ifs <;> simp_all

/-- The weights of the two ends of a simple root. -/
theorem weight_sub_of_lt (hS : S ≠ A) {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n)
    {a b : Fin (S.dim n)} (ha : (a : ℕ) = i + 1) (hb : (b : ℕ) = i) (l : Fin n) :
    weight n a l - weight n b l = -S.simpleRoot n i l := by
  have := two_mul_le_dim (n := n) hS
  simp only [weight, simpleRoot_of_lt hi, ha, hb]
  split_ifs <;> omega

/-- The weights of the two ends of the last simple root. -/
theorem weight_sub_last (hS : S ≠ A) (hn : S.minParam ≤ n) {i : Fin (S.rank n)}
    (hi : (i : ℕ) + 1 = n) {a b : Fin (S.dim n)} (ha : (a : ℕ) = n)
    (hb : (b : ℕ) + (if S = D then 1 else 0) = i) (l : Fin n) :
    weight n a l - weight n b l = -S.simpleRoot n i l := by
  simp only [weight, simpleRoot_last hS hi, ha]
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
    simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_true, if_false, minParam,
      dim] at *
  all_goals split_ifs <;> omega

/-- The matrices of a simple root are root pairs at indices whose weights differ by it. -/
theorem exists_rootPair (hS : S ≠ A) (hn : S.minParam ≤ n) (t : kˣ) (i : Fin (S.rank n)) :
    ∃ (a b : Fin (S.dim n)) (w w' c : k), S.vectorE n t i = rootPair a b w ∧
      S.vectorF n t i = c • rootPair b a w' ∧
      ∀ l, weight n a l - weight n b l = -S.simpleRoot n i l := by
  have hil := lt_of_rankIndex hS i
  have hN := two_mul_le_dim (n := n) hS
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
  · exact ⟨⟨i + 1, by omega⟩, ⟨i, by omega⟩, -1, -1, 1, vectorE_of_lt hS hi rfl rfl,
      by rw [one_smul]; exact vectorF_of_lt hS hi rfl rfl, weight_sub_of_lt hS hi rfl rfl⟩
  · rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
    · exact ⟨⟨n, by omega⟩, ⟨i, by omega⟩, _, _, _, vectorE_B hi rfl rfl,
        vectorF_B hi rfl rfl, weight_sub_last hS hn hi rfl (by simp)⟩
    · exact ⟨⟨n, by omega⟩, ⟨i, by omega⟩, _, _, 1, vectorE_C hi rfl rfl,
        by rw [one_smul]; exact vectorF_C hi rfl rfl, weight_sub_last hS hn hi rfl (by simp)⟩
    · simp only [minParam] at hn
      have hb : (i : ℕ) - 1 + 1 = i := by omega
      exact ⟨⟨n, by omega⟩, ⟨i - 1, by omega⟩, _, _, 1, vectorE_D hn hi rfl hb,
        by rw [one_smul]; exact vectorF_D hn hi rfl hb,
        weight_sub_last hS hn hi rfl (by simpa using hb)⟩

/-- The raising matrices shift the weights. -/
theorem isShift_vectorE (hS : S ≠ A) (hn : S.minParam ≤ n) (t : kˣ) (i : Fin (S.rank n)) :
    IsShift n (S.vectorE n t i) (fun l => -S.simpleRoot n i l) := by
  obtain ⟨a, b, w, w', c, he, -, hw⟩ := exists_rootPair hS hn t i
  exact he ▸ isShift_rootPair hw

/-- The lowering matrices shift the weights back. -/
theorem isShift_vectorF (hS : S ≠ A) (hn : S.minParam ≤ n) (t : kˣ) (i : Fin (S.rank n)) :
    IsShift n (S.vectorF n t i) (-fun l => -S.simpleRoot n i l) := by
  obtain ⟨a, b, w, w', c, -, hf, hw⟩ := exists_rootPair hS hn t i
  rw [hf]
  refine (isShift_rootPair fun l => ?_).smul c
  rw [Pi.neg_apply, ← hw l]
  ring

/-- The exponent of the Cartan element of a simple root at a basis vector. -/
theorem dot_rootTorus (hS : S ≠ A) (i : Fin (S.rank n)) (x : Fin (S.dim n)) :
    dot (fun l => (S.scale : ℤ) * -S.simpleRoot n i l) x = S.rootWeightPairing n i x := by
  simp only [dot, rootWeightPairing, dotProduct, Finset.mul_sum, vectorWeight_eq hS]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The difference of a unit power and its inverse at an exponent that is `e` times `-1`, `0` or
`1`. -/
theorem zpow_sub_zpow_neg_mul (p : kˣ) {e m : ℤ} (hm : m = 1 ∨ m = 0 ∨ m = -1) :
    ((p ^ (e * m) : kˣ) : k) - ((p ^ (-(e * m)) : kˣ) : k) =
      (m : k) * (((p ^ e : kˣ) : k) - ((p ^ (-e) : kˣ) : k)) := by
  rcases hm with rfl | rfl | rfl <;> simp

/-- The commutator of the matrices of a simple root. -/
theorem vectorE_mul_vectorF_sub (hS : S ≠ A) (hn : S.minParam ≤ n) (ht : t ^ 4 ≠ 1)
    (i : Fin (S.rank n)) :
    S.vectorE n t i * S.vectorF n t i - S.vectorF n t i * S.vectorE n t i =
      (((t ^ (S.cartanDatum n).d i : kˣ) : k) - ((t ^ (S.cartanDatum n).d i)⁻¹ : kˣ))⁻¹ •
        (torus t (fun l => (S.scale : ℤ) * -S.simpleRoot n i l) -
          torus t (-fun l => (S.scale : ℤ) * -S.simpleRoot n i l)) := by
  have hd : ((t ^ (S.cartanDatum n).d i : kˣ) : k) -
      ((t ^ (S.cartanDatum n).d i)⁻¹ : kˣ) ≠ 0 := by
    rw [sub_ne_zero, Ne, Units.val_inj, eq_inv_iff_mul_eq_one, ← pow_add]
    intro h
    refine ht ?_
    obtain h1 | h1 : (S.cartanDatum n).d i = 1 ∨ (S.cartanDatum n).d i = 2 := by
      rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
          simp [cartanDatum, symmetrizer] <;> omega
    · rw [h1] at h
      rw [show 4 = (1 + 1) * 2 from rfl, pow_mul, h, one_pow]
    · rw [h1] at h
      exact h
  suffices key : ∃ (c : k) (e : ℤ) (m : Fin (S.dim n) → ℤ),
      S.vectorE n t i * S.vectorF n t i - S.vectorF n t i * S.vectorE n t i =
        c • diagonal (fun x => (m x : k)) ∧
      (∀ x, S.rootWeightPairing n i x = e * m x ∧ (m x = 1 ∨ m x = 0 ∨ m x = -1)) ∧
      c * (((t ^ (S.cartanDatum n).d i : kˣ) : k) - ((t ^ (S.cartanDatum n).d i)⁻¹ : kˣ)) =
        ((t ^ e : kˣ) : k) - ((t ^ (-e) : kˣ) : k) by
    obtain ⟨c, e, m, hc, hm, he⟩ := key
    rw [hc, eq_inv_smul_iff₀ hd, smul_smul]
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · simp only [torus, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, smul_eq_mul]
      have hneg : dot (-fun l => (S.scale : ℤ) * -S.simpleRoot n i l) x =
          -dot (fun l => (S.scale : ℤ) * -S.simpleRoot n i l) x := by
        simp [dot, Finset.sum_neg_distrib]
      rw [hneg, dot_rootTorus hS, (hm x).1, zpow_sub_zpow_neg_mul t (hm x).2, ← he]
      ring
    · simp [torus, hxy]
  have hil := lt_of_rankIndex hS i
  have hN := two_mul_le_dim (n := n) hS
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
  · set a : Fin (S.dim n) := ⟨i + 1, by omega⟩ with hadef
    set b : Fin (S.dim n) := ⟨i, by omega⟩ with hbdef
    refine ⟨1, S.scale, fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0) +
      (if x = b.rev then 1 else 0) - if x = a.rev then 1 else 0, ?_, fun x => ⟨?_, ?_⟩, ?_⟩
    · rw [vectorE_of_lt hS hi (a := a) (b := b) rfl rfl,
        vectorF_of_lt hS hi (a := a) (b := b) rfl rfl, one_smul]
      exact rootPair_mul_sub (by rw [Ne, Fin.ext_iff, Fin.val_rev]; simp [a, b]; omega)
        (by norm_num)
    · simp only [rootWeightPairing, simpleRoot_dotProduct_of_lt hi, vectorWeight_eq hS, weight,
        a, b, Fin.ext_iff, Fin.val_rev]
      congr 1
      split_ifs <;> omega
    · simp only [a, b, Fin.ext_iff, Fin.val_rev]
      split_ifs <;> omega
    · have hdi : (S.cartanDatum n).d i = S.scale := by
        rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
          simp [cartanDatum, symmetrizer, scale] <;> omega
      rw [hdi, one_mul, zpow_neg, zpow_natCast]
  · rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
    · have hd1 : (B.cartanDatum n).d i = 1 := by
        simp [cartanDatum, symmetrizer]; omega
      have hNB : B.dim n = 2 * n + 1 := rfl
      set a : Fin (B.dim n) := ⟨n, by omega⟩
      set b : Fin (B.dim n) := ⟨i, by omega⟩
      refine ⟨(t : k) + (↑t⁻¹ : k), 2, fun x => (if x = a then 1 else 0) -
        (if x = b then 1 else 0) + (if x = b.rev then 1 else 0) - if x = a.rev then 1 else 0,
        ?_, fun x => ⟨?_, ?_⟩, ?_⟩
      · rw [vectorE_B hi (a := a) (b := b) rfl rfl, vectorF_B hi (a := a) (b := b) rfl rfl,
          Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        exact congrArg _ (rootPair_mul_sub
          (by rw [Ne, Fin.ext_iff, Fin.val_rev]; simp [a, b]; omega) (by simp))
      · simp only [rootWeightPairing, simpleRoot_dotProduct_last (Or.inl rfl) hi,
          vectorWeight_eq hS, weight, a, b, Fin.ext_iff, Fin.val_rev, scale, if_true]
        split_ifs <;> push_cast <;> omega
      · simp only [a, b, Fin.ext_iff, Fin.val_rev]
        split_ifs <;> omega
      · rw [hd1, pow_one, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        simp only [← inv_pow, Units.val_pow_eq_pow_val]
        ring
    · have hd1 : (C.cartanDatum n).d i = 2 := by
        simp [cartanDatum, symmetrizer]; omega
      have hNC : C.dim n = 2 * n := rfl
      set a : Fin (C.dim n) := ⟨n, by omega⟩
      set b : Fin (C.dim n) := ⟨i, by omega⟩
      refine ⟨1, 2, fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0), ?_,
        fun x => ⟨?_, ?_⟩, ?_⟩
      · rw [vectorE_C hi (a := a) (b := b) rfl rfl, vectorF_C hi (a := a) (b := b) rfl rfl,
          one_smul]
        exact rootPair_zero_mul_sub a b
      · simp only [rootWeightPairing, simpleRoot_dotProduct_last (Or.inr rfl) hi,
          vectorWeight_eq hS, weight, a, b, Fin.ext_iff, scale, reduceCtorEq, if_false]
        split_ifs <;> push_cast <;> omega
      · simp only [a, b, Fin.ext_iff]
        split_ifs <;> omega
      · rw [hd1, one_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    · simp only [minParam] at hn
      have hd1 : (D.cartanDatum n).d i = 1 := rfl
      have hND : D.dim n = 2 * n := rfl
      set a : Fin (D.dim n) := ⟨n, by omega⟩
      set b : Fin (D.dim n) := ⟨i - 1, by omega⟩
      have hb : (b : ℕ) + 1 = i := by simp [b]; omega
      refine ⟨1, 1, fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0) +
        (if x = b.rev then 1 else 0) - if x = a.rev then 1 else 0, ?_, fun x => ⟨?_, ?_⟩, ?_⟩
      · rw [vectorE_D hn hi (a := a) (b := b) rfl hb, vectorF_D hn hi (a := a) (b := b) rfl hb,
          one_smul]
        exact rootPair_mul_sub (by rw [Ne, Fin.ext_iff, Fin.val_rev]; simp [a, b]; omega)
          (by norm_num)
      · simp only [rootWeightPairing, simpleRoot_dotProduct_fork rfl hi hn, vectorWeight_eq hS,
          weight, a, b, Fin.ext_iff, Fin.val_rev, scale]
        split_ifs <;> push_cast <;> omega
      · simp only [a, b, Fin.ext_iff, Fin.val_rev]
        split_ifs <;> omega
      · rw [hd1, one_mul, pow_one, zpow_neg, zpow_one]

/-- A root pair is a sum of two matrix units. -/
theorem rootPair_eq_single {N : ℕ} (a b : Fin N) (w : k) :
    rootPair a b w = single a b 1 + single b.rev a.rev w := by
  ext x y
  simp only [rootPair, BMW.twoEntry, of_apply, Matrix.add_apply, single, ← ite_and]
  exact congrArg₂ (· + ·) (if_congr (by tauto) rfl rfl) (if_congr (by tauto) rfl rfl)

/-- Two root pairs that differ by reversing one end commute with each other and with the
opposite ones. -/
theorem rootPair_commute {N : ℕ} {a b : Fin N} (h1 : a ≠ b) (h2 : a ≠ b.rev) (h3 : a ≠ a.rev)
    (h4 : b ≠ b.rev) :
    rootPair a b (-1 : k) * rootPair b a.rev (-1) = rootPair b a.rev (-1) * rootPair a b (-1) ∧
      rootPair b a (-1 : k) * rootPair a.rev b (-1) = rootPair a.rev b (-1) * rootPair b a (-1) ∧
      rootPair a b (-1 : k) * rootPair a.rev b (-1) = rootPair a.rev b (-1) * rootPair a b (-1) ∧
      rootPair b a (-1 : k) * rootPair b a.rev (-1) =
        rootPair b a.rev (-1) * rootPair b a (-1) := by
  have h5 : a.rev ≠ b := fun h => h2 (by rw [← h, Fin.rev_rev])
  have h6 : a.rev ≠ b.rev := fun h => h1 (Fin.rev_injective h)
  simp only [rootPair_eq_single, Fin.rev_rev]
  simp [add_mul, mul_add, single_mul_single_of_ne, h1, h1.symm, h2, h2.symm, h3, h3.symm, h4,
    h4.symm, h5, h5.symm, h6, h6.symm]

/-- The matrices of the two roots at the fork of type D commute. -/
theorem fork_commute (hn : 2 ≤ n) (t : kˣ) {i j : Fin (D.rank n)} (hi : (i : ℕ) + 2 = n)
    (hj : (j : ℕ) + 1 = n) :
    D.vectorE n t i * D.vectorF n t j = D.vectorF n t j * D.vectorE n t i ∧
      D.vectorF n t i * D.vectorE n t j = D.vectorE n t j * D.vectorF n t i ∧
      D.vectorE n t i * D.vectorE n t j = D.vectorE n t j * D.vectorE n t i ∧
      D.vectorF n t i * D.vectorF n t j = D.vectorF n t j * D.vectorF n t i := by
  have hS : D ≠ A := fun h => by cases h
  have hN : D.dim n = 2 * n := rfl
  set a : Fin (D.dim n) := ⟨i + 1, by omega⟩
  set b : Fin (D.dim n) := ⟨i, by omega⟩
  have hiE := vectorE_of_lt (t := t) hS (show (i : ℕ) + 1 < n by omega) (a := a) (b := b) rfl rfl
  have hiF := vectorF_of_lt (t := t) hS (show (i : ℕ) + 1 < n by omega) (a := a) (b := b) rfl rfl
  have hc : (a.rev : ℕ) = n := by simp [a, Fin.val_rev]; omega
  have hb : (b : ℕ) + 1 = j := by simp [b]; omega
  have hjE := vectorE_D (t := t) hn hj hc hb
  have hjF := vectorF_D (t := t) hn hj hc hb
  rw [hiE, hiF, hjE, hjF]
  refine rootPair_commute ?_ ?_ ?_ ?_ <;>
    (rw [Ne, Fin.ext_iff]; try rw [Fin.val_rev]) <;> simp [a, b] <;> omega

/-- The vector representation of types B, C and D exists, and the whole torus acts diagonally. -/
theorem exists_isVectorRepresentation (hS : S ≠ A) (hn : S.minParam ≤ n) (ht : t ^ 4 ≠ 1) :
    ∃ π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) k,
      S.IsVectorRepresentation n t π ∧ ∀ μ, ∃ P : Fin (S.dim n) → k,
        π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)) μ) = diagonal P := by
  obtain ⟨π, hE, hF, hK⟩ := exists_rep (two_mul_le_dim hS) (S.cartanDatum n) S.scale
    (fun l i => -S.simpleRoot n i l) (fun i j => by
      rw [form_eq hS hn i j]
      simp only [dotProduct, neg_mul, mul_neg, neg_neg])
    t (S.vectorE n t) (S.vectorF n t) (isShift_vectorE hS hn t) (isShift_vectorF hS hn t)
    (vectorE_mul_vectorF_sub hS hn ht)
    (fun i j hij => by
      rw [Ne, Fin.ext_iff] at hij
      have hneg : (fun l => -S.simpleRoot n i l - -S.simpleRoot n j l) =
          -(S.simpleRoot n i - S.simpleRoot n j) := by
        funext l
        simp only [Pi.neg_apply, Pi.sub_apply]
        ring
      by_cases hf : S = D ∧ (i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n
      · obtain ⟨rfl, hi, hj⟩ := hf
        exact Or.inr (fork_commute hn t hi hj).1
      by_cases hf' : S = D ∧ (j : ℕ) + 2 = n ∧ (i : ℕ) + 1 = n
      · obtain ⟨rfl, hj, hi⟩ := hf'
        exact Or.inr (fork_commute hn t hj hi).2.1.symm
      refine Or.inl ?_
      rcases lt_or_gt_of_ne hij with h | h
      · exact hneg ▸ (isTooFar_sub hS hn h hf).neg
      · rw [hneg, neg_sub]
        exact isTooFar_sub hS hn h hf')
    (fun i j hij => by
      rw [Ne, Fin.ext_iff] at hij
      have hneg : ((S.cartanDatum n).serreExp i j • (fun l => -S.simpleRoot n i l) +
          fun l => -S.simpleRoot n j l) =
          -((S.cartanDatum n).serreExp i j • S.simpleRoot n i + S.simpleRoot n j) := by
        funext l
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_neg]
        ring
      by_cases hf : S = D ∧ (i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n
      · obtain ⟨rfl, hi, hj⟩ := hf
        exact Or.inr ⟨serreExp_fork hi hj, (fork_commute hn t hi hj).2.2⟩
      by_cases hf' : S = D ∧ (j : ℕ) + 2 = n ∧ (i : ℕ) + 1 = n
      · obtain ⟨rfl, hj, hi⟩ := hf'
        exact Or.inr ⟨serreExp_fork' hj hi, (fork_commute hn t hj hi).2.2.1.symm,
          (fork_commute hn t hj hi).2.2.2.symm⟩
      exact Or.inl (hneg ▸ (isTooFar_serre hS hn hij hf hf').neg))
  refine ⟨π, fun i => ⟨?_, hE i, hF i⟩, fun μ => ⟨_, hK μ⟩⟩
  rw [hK, show (RootDatum.rootLattice (S.cartanDatum n)).root i = Finsupp.single i 1 from rfl,
    rootTorus_single]
  exact congrArg diagonal (funext fun x => by rw [dot_rootTorus hS])

end ClassicalSeries
