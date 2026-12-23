/-
The exponents of the minors at a corner span the balanced exponents that vanish on the far side.
-/
import Canon.Lemmas.QuantumTrace.SLn.Balanced

/-!
# The exponents of the minors at a corner

The minors of the arcs around a corner of a triangle are monomials.  Their exponents vanish on the
side opposite to the corner, and they span the balanced exponents with this property.

## Main definitions

* `FurtherTheorems.SLnNaturality.cornerExponent`: the exponents of the minors.

## Main results

* `FurtherTheorems.SLnNaturality.mem_cornerSpan`: they span.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open SLnTriangle Surface

variable {n : ℕ}

/-- The exponent of the minor of the rows `i, …, i + m - 1` and the last `m` columns of the matrix
of the arcs from the side `k + 1` to the side `k + 2` of a triangle. -/
def cornerExponent (k : Fin 3) (i m : ℕ) (b : SmallVertex n) : ℤ :=
  n * ((m - ((b.1 (k + 2) : ℕ) - max i (n - b.1 (k + 1) - m)) : ℕ) : ℤ) -
    m * ((n : ℤ) - (b.1 (k + 2) : ℕ))

/-- The exponents of the minors vanish on the side opposite to the corner. -/
theorem cornerExponent_eq_zero (k : Fin 3) (i m : ℕ) {b : SmallVertex n}
    (hb : (b.1 (k + 2) : ℕ) = 0) : cornerExponent k i m b = 0 := by
  simp only [cornerExponent, hb, Nat.zero_sub, Nat.sub_zero, Nat.cast_zero, sub_zero]
  ring

/-- The difference of two exponents with the same first row. -/
theorem cornerExponent_sub (k : Fin 3) (i m : ℕ) (b : SmallVertex n) :
    cornerExponent k i (m + 1) b - cornerExponent k i m b = (b.1 (k + 2) : ℕ) -
      if (b.1 k : ℕ) ≤ m ∧ i + (m + 1) ≤ b.1 k + b.1 (k + 2) then (n : ℤ) else 0 := by
  have h := SLnTriangle.coord_sum k b
  have h1 : (((m + 1) - ((b.1 (k + 2) : ℕ) - max i (n - b.1 (k + 1) - (m + 1))) : ℕ) : ℤ) -
      ((m - ((b.1 (k + 2) : ℕ) - max i (n - b.1 (k + 1) - m)) : ℕ) : ℤ) =
      1 - if (b.1 k : ℕ) ≤ m ∧ i + (m + 1) ≤ b.1 k + b.1 (k + 2) then (1 : ℤ) else 0 := by
    split_ifs with hc <;> omega
  have h2 : (if (b.1 k : ℕ) ≤ m ∧ i + (m + 1) ≤ b.1 k + b.1 (k + 2) then (n : ℤ) else 0) =
      n * if (b.1 k : ℕ) ≤ m ∧ i + (m + 1) ≤ b.1 k + b.1 (k + 2) then (1 : ℤ) else 0 := by
    rw [mul_ite, mul_one, mul_zero]
  rw [h2]
  simp only [cornerExponent]
  push_cast
  linear_combination (n : ℤ) * h1

variable (n) in
/-- The span of the exponents of the minors at a corner. -/
def cornerSpan (k : Fin 3) : AddSubgroup (SmallVertex n → ℤ) :=
  AddSubgroup.closure {x | ∃ i m : ℕ, 0 < m ∧ m < n ∧ i + m ≤ n ∧ x = cornerExponent k i m}

/-- All exponents of minors lie in the span, also those of the empty and of the full minor. -/
theorem cornerExponent_mem (k : Fin 3) {i m : ℕ} (h : i + m ≤ n) :
    (cornerExponent k i m : SmallVertex n → ℤ) ∈ cornerSpan n k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : (cornerExponent k i 0 : SmallVertex n → ℤ) = 0 := funext fun b => by
      simp [cornerExponent]
    rw [h0]
    exact zero_mem _
  rcases Nat.lt_or_ge m n with hmn | hmn
  · exact AddSubgroup.subset_closure ⟨i, m, hm, hmn, h, rfl⟩
  · obtain rfl : m = n := by omega
    obtain rfl : i = 0 := by omega
    have h0 : (cornerExponent k 0 m : SmallVertex m → ℤ) = 0 := funext fun b => by
      have := coord_sum k b
      rw [cornerExponent, show (m - ((b.1 (k + 2) : ℕ) - max 0 (m - b.1 (k + 1) - m)) : ℕ) =
        m - b.1 (k + 2) by omega, Nat.cast_sub (by omega), sub_self, Pi.zero_apply]
    rw [h0]
    exact zero_mem _

/-- The exponent `n` at one small vertex off the far side lies in the span. -/
theorem single_mem_cornerSpan (k : Fin 3) {b₀ : SmallVertex n} (h : (b₀.1 (k + 2) : ℕ) ≠ 0) :
    Pi.single b₀ (n : ℤ) ∈ cornerSpan n k := by
  have h₀ := SLnTriangle.coord_sum k b₀
  have h1 := (b₀.1 k).2
  have h2 := (b₀.1 (k + 2)).2
  set p := (b₀.1 k : ℕ)
  set q := (b₀.1 (k + 1) : ℕ)
  obtain ⟨i, hi⟩ : ∃ i, (b₀.1 (k + 2) : ℕ) = i + 1 := Nat.exists_eq_succ_of_ne_zero h
  have heq : ∀ b : SmallVertex n, b = b₀ ↔ (b.1 k : ℕ) = p ∧ (b.1 (k + 2) : ℕ) = i + 1 := by
    intro b
    refine ⟨by rintro rfl; exact ⟨rfl, hi⟩, fun hb => Subtype.ext (funext fun c => Fin.ext ?_)⟩
    have hs := SLnTriangle.coord_sum k b
    rcases SLnTriangle.fin_three_cases k c with rfl | rfl | rfl <;> omega
  have hd : ∀ i' m' : ℕ, i' + (m' + 1) ≤ n →
      (cornerExponent k i' (m' + 1) - cornerExponent k i' m' : SmallVertex n → ℤ) ∈
        cornerSpan n k := fun i' m' h' =>
    sub_mem (cornerExponent_mem k h') (cornerExponent_mem k (by omega))
  rw [← neg_mem_iff]
  rcases Nat.eq_zero_or_pos q with hq | hq
  · obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    convert sub_mem (hd i p (by omega)) (hd (i + 1) m (by omega)) using 1
    funext b
    have hs := SLnTriangle.coord_sum k b
    simp only [Pi.neg_apply, Pi.sub_apply, cornerExponent_sub, Pi.single_apply, heq]
    split_ifs <;> omega
  · have he := sub_mem (hd i p (by omega)) (hd (i + 1) p (by omega))
    rcases Nat.eq_zero_or_pos p with hp | hp
    · convert he using 1
      funext b
      simp only [Pi.neg_apply, Pi.sub_apply, cornerExponent_sub, Pi.single_apply, heq]
      split_ifs <;> omega
    · obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := Nat.exists_eq_succ_of_ne_zero hp.ne'
      convert sub_mem he (sub_mem (hd (i + 1) m (by omega)) (hd (i + 2) m (by omega))) using 1
      funext b
      simp only [Pi.neg_apply, Pi.sub_apply, cornerExponent_sub, Pi.single_apply, heq]
      split_ifs <;> omega

/-- **The exponents of the minors span** the balanced exponents that vanish on the far side. -/
theorem mem_cornerSpan (hn : 2 ≤ n) (k : Fin 3) {x : SmallVertex n → ℤ}
    (hx : x ∈ balancedExponents n) (h : ∀ b : SmallVertex n, (b.1 (k + 2) : ℕ) = 0 → x b = 0) :
    x ∈ cornerSpan n k := by
  obtain ⟨c, hc⟩ := hx
  have hsum : ∀ b : SmallVertex n, ∑ a, c a * (b.1 a : ℤ) =
      c k * (b.1 k : ℕ) + c (k + 1) * (b.1 (k + 1) : ℕ) + c (k + 2) * (b.1 (k + 2) : ℕ) := by
    intro b
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  -- the coordinate along the far side has no coefficient
  have hk : (n : ℤ) ∣ c (k + 1) - c k := by
    obtain ⟨b, hb⟩ := exists_cornerPair (n := n) k (Nat.zero_le (n - 1)) (by omega)
      (by simp only [mem_corners, Prod.mk.injEq]; omega)
    simp only [cornerPair, Prod.mk.injEq] at hb
    have hs := SLnTriangle.coord_sum k b
    have h1 := hc b
    have e1 : (b.1 (k + 1) : ℕ) = 1 := by omega
    have e2 : ((b.1 k : ℕ) : ℤ) = n - 1 := by omega
    rw [h b hb.2, hsum, hb.2, e1, e2] at h1
    obtain ⟨d, hd⟩ := h1
    exact ⟨-d - c k, by push_cast at hd; linear_combination -hd⟩
  obtain ⟨u, hu⟩ := hk
  have h01 : ∀ b : SmallVertex n, ∃ e : ℤ, cornerExponent k 0 1 b = (b.1 (k + 2) : ℕ) + n * e := by
    intro b
    have h1 := cornerExponent_sub k 0 0 b
    have h2 : cornerExponent k 0 0 b = 0 := by simp [cornerExponent]
    rw [h2, sub_zero] at h1
    refine ⟨-if (b.1 k : ℕ) ≤ 0 ∧ 0 + (0 + 1) ≤ (b.1 k : ℕ) + b.1 (k + 2) then 1 else 0, ?_⟩
    rw [h1]
    split_ifs <;> ring
  let y : SmallVertex n → ℤ := x - (c (k + 2) - c k) • cornerExponent k 0 1
  have hy : ∀ b, (n : ℤ) ∣ y b := fun b => by
    obtain ⟨e, he⟩ := h01 b
    obtain ⟨d, hd⟩ := hc b
    have hs : ((b.1 k : ℕ) : ℤ) + (b.1 (k + 1) : ℕ) + (b.1 (k + 2) : ℕ) = n := by
      exact_mod_cast SLnTriangle.coord_sum k b
    rw [hsum] at hd
    refine ⟨d + c k + u * (b.1 (k + 1) : ℕ) - (c (k + 2) - c k) * e, ?_⟩
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he]
    linear_combination hd + c k * hs + (b.1 (k + 1) : ℕ) * hu
  have hy0 : ∀ b : SmallVertex n, (b.1 (k + 2) : ℕ) = 0 → y b = 0 := fun b hb => by
    simp only [y, Pi.sub_apply, Pi.smul_apply, h b hb, cornerExponent_eq_zero k 0 1 hb, smul_zero,
      sub_zero]
  have hym : y ∈ cornerSpan n k := by
    have hye : y = ∑ b, (y b / n) • Pi.single b (n : ℤ) := funext fun b => by
      rw [Finset.sum_apply, Finset.sum_eq_single b (fun b' _ hb' => by
        rw [Pi.smul_apply, Pi.single_eq_of_ne hb'.symm, smul_zero]) (by simp), Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, Int.ediv_mul_cancel (hy b)]
    rw [hye]
    refine sum_mem fun b _ => ?_
    by_cases hb : (b.1 (k + 2) : ℕ) = 0
    · rw [hy0 b hb, Int.zero_ediv, zero_smul]
      exact zero_mem _
    · exact zsmul_mem (single_mem_cornerSpan k hb) _
  have hx : x = y + (c (k + 2) - c k) • cornerExponent k 0 1 := by simp [y]
  rw [hx]
  exact add_mem hym (zsmul_mem (cornerExponent_mem k (by omega)) _)

end FurtherTheorems.SLnNaturality
