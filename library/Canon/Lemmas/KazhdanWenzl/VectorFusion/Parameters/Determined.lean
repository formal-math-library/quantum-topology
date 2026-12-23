/-
The parameters of a category with labels of type D.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Bounds
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Monodromy
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transposed
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.ColumnEnd

/-!
# The parameters in type D

* `TubaWenzl.Param.eq_of_typeD`: the parameters from the data of the column and of the row.
* `TubaWenzl.IsVectorLabelling.parameters_of_eta_ne_zero`: the parameters of a category with labels
  of type D, away from `q = ±1`.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Module

universe v u

namespace TubaWenzl

/-- **The parameters from the column and the row in type D.** The column ends in two halves and the
row ends with its longest weight. -/
theorem Param.eq_of_typeD {k : Type*} [Field k] [CharZero k] {P : Param k} {n M : ℕ} (hM : 3 ≤ M)
    (h2 : P.qz 2 ≠ 0) (D : Column P n) {a a' b v : k} (hsum : D.out n = a + a') (ha : a ≠ 0)
    (ha' : a' ≠ 0) (g : P.IsTriple (n + 1) a⁻¹ 0 b v) (hb : b ≠ 0) (hv : v ≠ P.up n)
    (hswap : v = D.val n ∨ P.Adjacent (P.up n) v) (R : Column P.transpose M) (hR : R.side M = 0) :
    (P.r : k) = (P.q : k) ^ (2 * n + 1) ∧ IsPrimitiveRoot ((P.q : k) ^ 2) (2 * n + M) := by
  have h1 := P.shifted_one_ne R hM h2
  obtain ⟨hr, hE, hqz⟩ := D.eq_of_halves h2 h1 hsum ha ha' g hb hv hswap
  have hn := D.two_le
  have h1' : P.transpose.shifted 1 ≠ 0 := by
    rw [transpose_shifted, hE, show -(1 : ℤ) + (2 * n + 1) = ((2 * n : ℕ) : ℤ) by push_cast; ring]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (hqz _ (by omega) (by omega))
  have hz : P.qz ((2 * n + M : ℕ) : ℤ) = 0 := by
    have := shifted_eq_zero_of_orthogonal_row R h2 h1' hR
    rwa [hE, show (M : ℤ) - 1 + (2 * n + 1) = ((2 * n + M : ℕ) : ℤ) by push_cast; ring] at this
  obtain ⟨hf, -, -, hη⟩ := root_of_qz_eq_zero (by omega) hz
  refine ⟨hr, ?_⟩
  have hlt : 2 * n + M - 1 < orderOf ((P.q : k) ^ 2) := le_orderOf hf hη fun j hj hjM => by
    rcases le_or_gt j (2 * n + 1) with h | h
    · exact hqz j hj h
    have := (R.ne_zero_below (P.qz_transpose_ne h2) h1' (n := j - 2 * n) (by omega) (by omega)).2
    rw [transpose_shifted, hE,
      show -(1 - ((j - 2 * n : ℕ) : ℤ)) + (2 * n + 1) = j by omega] at this
    exact right_ne_zero_of_mul this
  have hone : ((P.q : k) ^ 2) ^ (2 * n + M) = 1 := by
    have := P.zpow_mul_zpow_of_qz_eq_zero hz
    rwa [zpow_natCast, ← pow_add, ← two_mul, pow_mul] at this
  rw [show 2 * n + M = orderOf ((P.q : k) ^ 2) by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hone)
    omega]
  exact IsPrimitiveRoot.orderOf _

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] [BraidedCategory C] {m M : ℕ} {L : (Fin (m + 3) → ℤ) → C} {X : C}
  {P : Param ℂ} {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : ℂ}

/-- **The parameters of a category with labels of type D**, away from `q = ±1`: those of the
orthogonal group of `2 n` variables, `n = m + 3`, at a root of unity. -/
theorem IsVectorLabelling.parameters_of_eta_ne_zero
    (h : IsVectorLabelling (weightsD (m + 3) M) ∅ L X) (hM : 3 ≤ M) (hT : T.IsPowerTower p γ)
    (hγ : γ ≠ 0) (hq : (P.q : ℂ) ^ 2 ≠ -1)
    (he : HasEigenvalues X (L (rowWeight (m + 3) 2)) (L (colWeight (m + 3) 2)) (γ * P.q)
      (-γ * (P.q : ℂ)⁻¹) (γ * (P.r : ℂ)⁻¹)) (hη : P.eta ≠ 0) :
    (P.r : ℂ) = (P.q : ℂ) ^ (2 * (m + 2) + 1) ∧
      IsPrimitiveRoot ((P.q : ℂ) ^ 2) (2 * (m + 2) + M) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hcol : ∀ {y : Fin (m + 3) → ℤ}, y = colWeight (m + 3) 2 →
      rSymbol ℂ X X (L y) = (γ * -(P.q : ℂ)⁻¹) • LinearMap.id := by
    rintro _ rfl
    rw [mul_neg, ← neg_mul]
    exact he.2.1.2
  have hrow : ∀ {y : Fin (m + 3) → ℤ}, y = rowWeight (m + 3) 2 →
      rSymbol ℂ X X (L y) = (γ * P.q) • LinearMap.id := by
    rintro _ rfl
    exact he.1.2
  -- the column
  have c := h.onGraph (by omega) hT (o := colVertex m hM 0) (colWeight_zero _)
  obtain ⟨D, a, a', b, v, hsum, ha, ha', g, hb, hv, hswap⟩ := c.exists_column_typeD hM
    (fun a => hT.g_mul_idem hγ (c.retract a) (hcol rfl))
    (fun a => hT.g_mul_idem hγ (c.retract a) (hrow colWeight_one_add))
    (fun j _ => hT.commute_jm_incl hη j _) (hT.commute_jm_incl hη _ _)
  -- the row
  obtain ⟨x, s, hx, hs, ch⟩ := exists_isChain_row m M
  obtain ⟨p', T', hT'⟩ := Tower.exists_isPowerTower_transpose rfl hT
  have c' := h.onGraph (by omega) hT' (o := x 0) (by rw [hx 0 (Nat.zero_le _), rowWeight_zero])
  have hη' : P.transpose.eta ≠ 0 := by rwa [P.transpose_eta]
  obtain ⟨R, -, hR⟩ := c'.exists_row_typeD hx ch (by omega)
    (fun a => hT'.g_mul_idem hγ (c'.retract a) (by
      rw [P.transpose_q, inv_neg, inv_inv, neg_neg]
      exact hrow (hx 2 (by omega))))
    (fun a => hT'.g_mul_idem hγ (c'.retract a) (by
      rw [P.transpose_q]
      exact hcol ((hs 0 (by omega)).trans rowWeight_one_add)))
    (fun j _ => hT'.commute_jm_incl hη' j _)
  exact Param.eq_of_typeD hM (P.qz_two_ne_zero_of_sq_ne hq) D hsum ha ha' g hb hv hswap R hR

end TubaWenzl
