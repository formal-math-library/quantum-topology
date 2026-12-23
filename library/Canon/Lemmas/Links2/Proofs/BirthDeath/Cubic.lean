import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Limit
import Canon.Published2.BirthDeath.Unfolding

/-!
# The cubic family of a birth

`HandleCalculus.BirthModel.cubic s` is the family `u³ / 3 + τ u + ∑ sᵢ vᵢ²` with arbitrary real
coefficients `sᵢ`. If no coefficient vanishes, a linear change of the coordinates turns it into the
standard family `Published2.BirthDeath.unfolding`, whose index is the number of negative
coefficients. If a coefficient vanishes there is no such change of coordinates.

## Main results

* `Published2.Links.BirthDeath.exists_cubic_eq_unfolding_iff`
* `Published2.Links.BirthDeath.exists_cubic_eq_unfolding`
-/

open HandleCalculus BirthModel

noncomputable section

namespace Published2.Links.BirthDeath

variable {n : ℕ}

/-- No member of the standard family is constant along a direction. -/
private theorem eq_zero_of_forall_unfolding_add {k : ℕ} {τ : ℝ} {a : Space n}
    (h : ∀ y : Space n, ∀ r : ℝ, Published2.BirthDeath.unfolding n k τ (y + r • a) =
      Published2.BirthDeath.unfolding n k τ y) : a = 0 := by
  have h0 (r : ℝ) : a 0 ^ 3 * r ^ 3 + τ * a 0 * r +
      (∑ i : Fin n, if (i : ℕ) < k then -a i.succ ^ 2 else a i.succ ^ 2) * r ^ 2 = 0 := by
    have h1 := h 0 r
    simp only [Published2.BirthDeath.unfolding, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
      zero_add, mul_pow] at h1
    have h2 : (∑ i : Fin n, if (i : ℕ) < k then -(0 : ℝ) ^ 2 else 0 ^ 2) = 0 := by simp
    rw [h2] at h1
    rw [Finset.sum_mul]
    have h3 : (∑ i : Fin n, (if (i : ℕ) < k then -a i.succ ^ 2 else a i.succ ^ 2) * r ^ 2) =
        ∑ i : Fin n, if (i : ℕ) < k then -(r ^ 2 * a i.succ ^ 2) else r ^ 2 * a i.succ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [h3]
    linarith
  have ha : a 0 = 0 := by
    have h1 := h0 1
    have h2 := h0 (-1)
    have h3 := h0 2
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
  ext i
  refine Fin.cases ha (fun i => ?_) i
  have h1 := h (EuclideanSpace.single i.succ 1) 1
  have h2 := h 0 1
  simp only [Published2.BirthDeath.unfolding, PiLp.add_apply, PiLp.zero_apply, one_smul, ha,
    zero_add] at h1 h2
  have h3 : ∑ j : Fin n, ((if (j : ℕ) < k then
        -((EuclideanSpace.single i.succ (1 : ℝ) : Space n) j.succ + a j.succ) ^ 2 else
        ((EuclideanSpace.single i.succ (1 : ℝ) : Space n) j.succ + a j.succ) ^ 2) -
      (if (j : ℕ) < k then -a j.succ ^ 2 else a j.succ ^ 2) -
      if (j : ℕ) < k then -(EuclideanSpace.single i.succ (1 : ℝ) : Space n) j.succ ^ 2 else
        (EuclideanSpace.single i.succ (1 : ℝ) : Space n) j.succ ^ 2) =
      if (i : ℕ) < k then -(2 * a i.succ) else 2 * a i.succ := by
    rw [Finset.sum_eq_single i (fun i _ hij => by simp [hij]) (by simp)]
    split_ifs <;> simp <;> ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h3
  have h4 : (∑ i : Fin n, if (i : ℕ) < k then -(0 : ℝ) ^ 2 else 0 ^ 2) = 0 := by simp
  rw [PiLp.zero_apply]
  split_ifs at h3 <;> linarith

/-- If the cubic function is the standard one in other coordinates, no coefficient is zero. -/
private theorem ne_zero_of_eq_unfolding {s : Fin n → ℝ} {k : ℕ} {τ τ' : ℝ}
    {L : Space n ≃ₗ[ℝ] Space n}
    (h : ∀ x, cubic s τ x = Published2.BirthDeath.unfolding n k τ' (L x)) (i : Fin n) :
    s i ≠ 0 := by
  intro hi
  have h1 : L (EuclideanSpace.single i.succ 1) = 0 := by
    refine eq_zero_of_forall_unfolding_add (k := k) (τ := τ') fun y r => ?_
    obtain ⟨x, rfl⟩ := L.surjective y
    rw [← map_smul, ← map_add, ← h, ← h]
    simp only [cubic, transForm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [hi, zero_mul, zero_mul]
      · simp [hj]
  simpa using L.map_eq_zero_iff.1 h1

/-- A permutation puts the negative ones among some numbers first. -/
private theorem exists_perm_neg (s : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, s (σ i) < 0 ↔ (i : ℕ) < Fintype.card {j // s j < 0} := by
  classical
  set k := Fintype.card {j // s j < 0}
  have hk : k ≤ n := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  have e : Nonempty ({i : Fin n // (i : ℕ) < k} ≃ {j // s j < 0}) := by
    refine Fintype.card_eq.1 ?_
    refine (Fintype.card_congr ⟨fun i => (⟨i.1, i.2⟩ : Fin k),
      fun i => ⟨⟨i, i.2.trans_le hk⟩, i.2⟩, fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin k)
  obtain ⟨e⟩ := e
  refine ⟨e.extendSubtype, fun i => ⟨fun h => ?_, fun h => e.extendSubtype_mem i h⟩⟩
  by_contra hi
  exact e.extendSubtype_not_mem i hi h

/-- If no coefficient is zero, the cubic family is the standard family of a birth in other linear
coordinates; its index is the number of negative coefficients. -/
theorem exists_cubic_eq_unfolding {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) :
    ∃ c > 0, ∃ L : Space n ≃ₗ[ℝ] Space n, ∀ τ x, cubic s τ x =
      Published2.BirthDeath.unfolding n (Fintype.card {i // s i < 0}) (c * τ) (L x) := by
  obtain ⟨σ, hσ⟩ := exists_perm_neg s
  obtain ⟨r, hr, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 3 = 3 :=
    ⟨3 ^ (3⁻¹ : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  have hq : ∀ i, √|s i| ≠ 0 := fun i => (Real.sqrt_pos.2 (abs_pos.2 (hs i))).ne'
  let L : Space n ≃ₗ[ℝ] Space n :=
    { toFun := fun p => WithLp.toLp 2
        (Fin.cons (r⁻¹ * p 0) fun i => √|s (σ i)| * p (σ i).succ : Fin (n + 1) → ℝ)
      invFun := fun q => WithLp.toLp 2
        (Fin.cons (r * q 0) fun j => (√|s j|)⁻¹ * q (σ.symm j).succ : Fin (n + 1) → ℝ)
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
      map_smul' := fun a p => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
      left_inv := fun p => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [hr.ne', hq]
      right_inv := fun p => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [hr.ne', hq] }
  refine ⟨r, hr, L, fun τ p => ?_⟩
  have h0 : L p 0 = r⁻¹ * p 0 := by simp [L]
  have h1 : ∀ i : Fin n, L p i.succ = √|s (σ i)| * p (σ i).succ := fun i => by simp [L]
  simp only [cubic, transForm, Published2.BirthDeath.unfolding, h0, h1, mul_pow,
    Real.sq_sqrt (abs_nonneg _)]
  congr 1
  · field_simp
    rw [hr3]
    ring
  · rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [abs_of_neg ((hσ i).2 hi), neg_mul, neg_neg]
    · rw [abs_of_nonneg (not_lt.1 fun h => hi ((hσ i).1 h))]

/-- **The cubic family is the standard family of a birth in other coordinates.** Let `s` be `n`
real coefficients. There are an index `k ≤ n`, a positive number `c` and an invertible linear map
`L` of `ℝⁿ⁺¹` such that `HandleCalculus.BirthModel.cubic s τ` is the member `c τ` of the standard
family `Published2.BirthDeath.unfolding` of index `k` after `L`, for all parameters `τ`, exactly
when no coefficient is zero. -/
theorem exists_cubic_eq_unfolding_iff (s : Fin n → ℝ) :
    (∃ k ≤ n, ∃ c > 0, ∃ L : Space n ≃ₗ[ℝ] Space n, ∀ τ x,
      cubic s τ x = Published2.BirthDeath.unfolding n k (c * τ) (L x)) ↔ ∀ i, s i ≠ 0 := by
  constructor
  · rintro ⟨k, -, c, -, L, h⟩
    exact ne_zero_of_eq_unfolding (h 0)
  · intro hs
    obtain ⟨c, hc, L, h⟩ := exists_cubic_eq_unfolding hs
    exact ⟨_, (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n), c, hc, L, h⟩

end Published2.Links.BirthDeath
