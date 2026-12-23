import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The field of a square root of a root of unity

Let `ω` be a complex root of unity none of whose powers `2`, `3`, `4`, `6` is one, of order `r`,
and `z` a square root of it. Then `r ≥ 5`, `r ≠ 6`, and the field `ℚ(z)` is isomorphic to
`ℚ(e^{πi/r})` by a map that sends `z` to `e^{πi/r}` or to `-e^{πi/r}`
(`JonesCounting.exists_algEquiv_adjoin_exp_pi`).

The order of `z` is `2 r`, or it is `r` with `r` odd, and then `-z` has order `2 r`; the number
`e^{πi/r}` is a primitive `2 r`-th root of unity, two primitive roots of unity of one order have
the same minimal polynomial over `ℚ`, the cyclotomic one, and `ℚ(z) = ℚ(-z)`.
-/

namespace JonesCounting

open IntermediateField

/-- The number `e^{πi/r}` is a primitive `2 r`-th root of unity. -/
private theorem isPrimitiveRoot_exp_pi_div {r : ℕ} (hr : r ≠ 0) :
    IsPrimitiveRoot (Complex.exp (Real.pi * Complex.I / r)) (2 * r) := by
  have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
  have e : (2 * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ)) = Real.pi * Complex.I / r := by
    have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    push_cast
    field_simp
  rwa [e] at h

/-- Two complex primitive roots of unity of the same positive order generate isomorphic fields,
the one sent to the other. -/
private theorem exists_algEquiv_of_isPrimitiveRoot {w ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (hw : IsPrimitiveRoot w n) (hζ : IsPrimitiveRoot ζ n) :
    ∃ τ : ℚ⟮w⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, τ (AdjoinSimple.gen ℚ w) = AdjoinSimple.gen ℚ ζ := by
  have hmp : minpoly ℚ w = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hw hn, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hn]
  have halg : IsAlgebraic ℚ w := ((hw.isIntegral hn).tower_top (A := ℚ)).isAlgebraic
  exact ⟨minpoly.algEquiv halg hmp, minpoly.algEquiv_apply halg hmp⟩

/-- A root of unity none of whose powers `2`, `3`, `4`, `6` is one has order at least `5` and
not `6`. -/
private theorem five_le_orderOf_of_pow_ne_one {ω : ℂ} (hroot : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (hnot : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1) :
    5 ≤ orderOf ω ∧ orderOf ω ≠ 6 := by
  have hpos : 0 < orderOf ω := (isOfFinOrder_iff_pow_eq_one.mpr hroot).orderOf_pos
  have h : ∀ k ∈ ({2, 3, 4, 6} : Finset ℕ), ¬ orderOf ω ∣ k := fun k hk hd =>
    hnot ⟨k, hk, orderOf_dvd_iff_pow_eq_one.mp hd⟩
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  have h4 := h 4 (by simp)
  have h6 := h 6 (by simp)
  refine ⟨?_, fun h => h6 (h ▸ dvd_rfl)⟩
  by_contra hlt
  have : orderOf ω = 1 ∨ orderOf ω = 2 ∨ orderOf ω = 3 ∨ orderOf ω = 4 := by omega
  rcases this with e | e | e | e
  · exact h2 (e ▸ one_dvd 2)
  · exact h2 (e ▸ dvd_rfl)
  · exact h3 (e ▸ dvd_rfl)
  · exact h4 (e ▸ dvd_rfl)

/-- The order of a square root of `ω` is twice the order of `ω`, or it is the order of `ω` and
is odd. -/
private theorem orderOf_eq_two_mul_or_odd (z : ℂ) :
    orderOf z = 2 * orderOf (z ^ 2) ∨ (orderOf z = orderOf (z ^ 2) ∧ Odd (orderOf z)) := by
  have h := orderOf_pow' z (n := 2) (by norm_num)
  rcases Nat.even_or_odd (orderOf z) with he | ho
  · left
    obtain ⟨k, hk⟩ := he
    have hg : (orderOf z).gcd 2 = 2 := by
      rw [hk, ← two_mul]
      exact Nat.gcd_eq_right (dvd_mul_right 2 k)
    rw [hg] at h
    rw [h, hk]
    omega
  · right
    have hg : (orderOf z).gcd 2 = 1 := ho.coprime_two_right
    rw [hg, Nat.div_one] at h
    exact ⟨h.symm, ho⟩

/-- The opposite of an element of odd order `r` has order `2 r`. -/
private theorem orderOf_neg_of_odd {z : ℂ} (ho : Odd (orderOf z)) :
    orderOf (-z) = 2 * orderOf z := by
  have h1 : orderOf (-1 : ℂ) = 2 := orderOf_neg_one.trans (if_neg (by simp [ringChar.eq_zero]))
  have hc : Nat.Coprime (orderOf (-1 : ℂ)) (orderOf z) := h1 ▸ ho.coprime_two_left
  have h := (Commute.all (-1 : ℂ) z).orderOf_mul_eq_mul_orderOf_of_coprime hc
  rwa [neg_one_mul, h1] at h

/-- A number and its opposite generate the same field. -/
private theorem adjoin_simple_eq_adjoin_neg (z : ℂ) : ℚ⟮z⟯ = ℚ⟮-z⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    simpa using neg_mem (mem_adjoin_simple_self ℚ (-z))
  · rw [adjoin_simple_le_iff]
    exact neg_mem (mem_adjoin_simple_self ℚ z)

/-- Let `ω` be a root of unity none of whose powers `2`, `3`, `4`, `6` is one, and `z` a square
root of it. Then for some `r ≥ 5`, `r ≠ 6`, the field `ℚ(z)` is isomorphic to `ℚ(e^{πi/r})` by a
map that sends `z` to `e^{πi/r}` or to `-e^{πi/r}`. -/
theorem exists_algEquiv_adjoin_exp_pi {ω z : ℂ} (hz : z ^ 2 = ω)
    (hroot : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (hnot : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1) :
    ∃ (r : ℕ) (σ : ℤˣ) (τ : ℚ⟮z⟯ ≃ₐ[ℚ] ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯),
      5 ≤ r ∧ r ≠ 6 ∧
      ((τ (AdjoinSimple.gen ℚ z) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
        ((σ : ℤ) : ℂ) * Complex.exp (Real.pi * Complex.I / r) := by
  subst hz
  obtain ⟨h5, h6⟩ := five_le_orderOf_of_pow_ne_one hroot hnot
  have hζ := isPrimitiveRoot_exp_pi_div (r := orderOf (z ^ 2)) (by omega)
  refine ⟨orderOf (z ^ 2), ?_⟩
  rcases orderOf_eq_two_mul_or_odd z with h | ⟨h, ho⟩
  · -- `z` is a primitive `2 r`-th root of unity
    have hw : IsPrimitiveRoot z (2 * orderOf (z ^ 2)) := h ▸ IsPrimitiveRoot.orderOf z
    obtain ⟨τ, hτ⟩ := exists_algEquiv_of_isPrimitiveRoot (by omega) hw hζ
    refine ⟨1, τ, h5, h6, ?_⟩
    rw [hτ]
    simp
  · -- `z` has the odd order `r`, and `-z` is a primitive `2 r`-th root of unity
    have hw : IsPrimitiveRoot (-z) (2 * orderOf (z ^ 2)) :=
      h ▸ orderOf_neg_of_odd ho ▸ IsPrimitiveRoot.orderOf (-z)
    obtain ⟨τ, hτ⟩ := exists_algEquiv_of_isPrimitiveRoot (by omega) hw hζ
    obtain ⟨e, he⟩ : ∃ e : ℚ⟮z⟯ ≃ₐ[ℚ] ℚ⟮-z⟯, ∀ x, (e x : ℂ) = x :=
      ⟨equivOfEq (adjoin_simple_eq_adjoin_neg z), fun x => rfl⟩
    have hgen : e (AdjoinSimple.gen ℚ z) = -AdjoinSimple.gen ℚ (-z) :=
      Subtype.ext (by simp [he])
    refine ⟨-1, e.trans τ, h5, h6, ?_⟩
    rw [AlgEquiv.trans_apply, hgen, map_neg, hτ]
    simp

end JonesCounting
