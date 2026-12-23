/-
Webs that change at one brick from row to row.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderStrips
import Canon.Lemmas.FoamCategories.Sl2.Webs.Stretches

/-!
# Changing one column after the other

Every web is stretched until only one of its columns changes from each row to the next one.

* `FoamCat.Sl2.IsWeb.exists_columns`: **every web is isomorphic to one that changes at one brick
  from row to row.**
-/

open GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {W : ℤ × ℤ → ℤ}

/-- Quotients of two numbers that differ by at most the divisor. -/
theorem ediv_eq_or {M x y : ℤ} (hM : 0 < M) (h : x ≤ y) (h' : y ≤ x + M) :
    y / M = x / M ∨ y / M = x / M + 1 := by
  have h₁ := Int.ediv_le_ediv hM h
  have h₂ := Int.ediv_le_ediv hM h'
  rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hM.ne'] at h₂
  omega

/-- The row that is drawn at each brick when the rows from `-r - 1` to `r + 1` of a web are
stretched until only one of the columns from `-r` to `r` changes from each row to the next one. -/
def slowRow (r : ℕ) (q : ℤ × ℤ) : ℤ := max (-r - 1) (min (r + 1) ((q.2 - q.1) / (2 * r + 2)))

/-- This is a stretch. -/
theorem isStretch_slowRow (r : ℕ) : IsStretch (-r) r (slowRow r) := fun i j _ _ => by
  have hM : (0 : ℤ) < 2 * r + 2 := by positivity
  have h₁ := ediv_eq_or hM (x := j - i) (y := j + 1 - i) (by omega) (by omega)
  have h₂ := ediv_eq_or hM (x := j - (i + 1)) (y := j - i) (by omega) (by omega)
  have h₃ := ediv_eq_or hM (x := j - (i + 1)) (y := j + 1 - i) (by omega) (by omega)
  simp only [slowRow]
  omega

/-- Only one column changes from each row to the next one. -/
theorem exists_slowRow_succ (r : ℕ) (j : ℤ) : ∃ i₀ : ℤ, ∀ i, -(r : ℤ) ≤ i → i ≤ r → i ≠ i₀ →
    slowRow r (i, j + 1) = slowRow r (i, j) := by
  have hM : (0 : ℤ) < 2 * r + 2 := by positivity
  refine ⟨(j + 1 + r) % (2 * r + 2) - r, fun i h₁ h₂ h => ?_⟩
  simp only [slowRow]
  rcases ediv_eq_or hM (x := j - i) (y := j + 1 - i) (by omega) (by omega) with e | e
  · rw [e]
  · refine absurd ?_ h
    have h₃ := Int.mul_ediv_self_le (x := j + 1 - i) hM.ne'
    have h₄ := Int.lt_mul_ediv_self_add (x := j - i) hM
    rw [e, mul_add, mul_one] at h₃
    rw [show j + 1 + r = i + r + (2 * r + 2) * ((j - i) / (2 * r + 2) + 1) by
      rw [mul_add, mul_one]; omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega

/-- Far below, the last row is drawn. -/
theorem slowRow_of_le {r : ℕ} {i j : ℤ} (hi : i ≤ r) (h : (2 * r + 2) * (r + 2) ≤ j) :
    slowRow r (i, j) = r + 1 := by
  have : (r + 1 : ℤ) ≤ (j - i) / (2 * r + 2) := by
    rw [Int.le_ediv_iff_mul_le (by positivity)]
    nlinarith
  simp only [slowRow]
  omega

/-- Far above, the first row is drawn. -/
theorem slowRow_of_le_neg {r : ℕ} {i j : ℤ} (hi : -(r : ℤ) ≤ i)
    (h : j ≤ -((2 * r + 2) * (r + 2))) : slowRow r (i, j) = -r - 1 := by
  have : (j - i) / (2 * r + 2) ≤ -(r + 1 : ℤ) := by
    rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul (by positivity)]
    nlinarith
  simp only [slowRow]
  omega

/-- **Every web is isomorphic to one that changes at one brick from row to row.** -/
theorem IsWeb.exists_columns (hφ : φ (X 0) ≠ φ (X 1)) {ℓ ℓ' : Labels m} (hW : IsWeb ℓ ℓ' W) :
    ∃ (r s : ℕ) (V : ℤ × ℤ → ℤ), m ≤ r ∧ IsPlaneWeb V ∧ StripIso φ W V ∧
      (∀ i j : ℤ, i < -r → V (i, j) = 0) ∧ (∀ i j : ℤ, r < i → V (i, j) = labelSum ℓ m) ∧
      (∀ i j : ℤ, j ≤ -s → V (i, j) = labelSum ℓ' i.toNat) ∧
      (∀ i j : ℤ, s ≤ j → V (i, j) = labelSum ℓ i.toNat) ∧
      ∀ j : ℤ, ∃ i₀, ∀ i ≠ i₀, V (i, j + 1) = V (i, j) := by
  obtain ⟨n, hn⟩ := hW.straight
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℕ, m ≤ r ∧ n ≤ r := ⟨max m n, le_max_left _ _, le_max_right _ _⟩
  have hsum : labelSum ℓ' m = labelSum ℓ m := by
    rw [labelSum, labelSum, Finset.filter_true_of_mem fun s _ => s.2, ← Nat.cast_sum,
      ← Nat.cast_sum, hW.sum_eq]
  have hout : ∀ i j : ℤ, (i < -r ∨ r < i ∨ j < -r ∨ r < j) →
      W (i, j) = labelSum (if j < 0 then ℓ' else ℓ) i.toNat := fun i j h =>
    hn _ fun h' => by
      rw [mem_box] at h'
      omega
  have hleft : ∀ i j : ℤ, i < -r → W (i, j) = 0 := fun i j h => by
    rw [hout i j (.inl h), Int.toNat_of_nonpos (by omega), labelSum]
    simp
  have hright : ∀ i j : ℤ, r < i → W (i, j) = labelSum ℓ m := fun i j h => by
    rw [hout i j (.inr (.inl h)), labelSum_of_le _ (by omega)]
    split_ifs <;> simp [hsum]
  have htop : ∀ i j : ℤ, j < -r → W (i, j) = labelSum ℓ' i.toNat := fun i j h => by
    rw [hout i j (.inr (.inr (.inl h))), if_pos (by omega)]
  have hbot : ∀ i j : ℤ, r < j → W (i, j) = labelSum ℓ i.toNat := fun i j h => by
    rw [hout i j (.inr (.inr (.inr h))), if_neg (by omega)]
  have hc : ∀ i j j' : ℤ, (i < -r ∨ r < i) → W (i, j) = W (i, j') := by
    rintro i j j' (h | h)
    · rw [hleft i j h, hleft i j' h]
    · rw [hright i j h, hright i j' h]
  refine ⟨r, (2 * r + 2) * (r + 2), fun q => W (q.1, slowRow r q), hr,
    hW.isPlaneWeb.stretch hc (isStretch_slowRow r), ?_, fun i j h => hleft _ _ h,
    fun i j h => hright _ _ h, fun i j h => ?_, fun i j h => ?_, fun j => ?_⟩
  · have hfast : IsStretch (-r) r fun q => max (-r - 1) (min (r + 1) q.2) := fun i j _ _ => by
      refine ⟨?_, fun _ => ⟨.inl rfl, ?_⟩⟩ <;> simp only <;> omega
    have h := stripIso_of_isStretch hφ hW.isPlaneWeb hc hfast (isStretch_slowRow r) ?_
    · convert h using 2 with q
      obtain ⟨i, j⟩ := q
      simp only
      rcases lt_or_ge j (-r - 1) with h₁ | h₁
      · rw [htop i j (by omega), htop i _ (by omega)]
      · rcases lt_or_ge (r + 1 : ℤ) j with h₂ | h₂
        · rw [hbot i j (by omega), hbot i _ (by omega)]
        · congr 2
          omega
    · refine ((Set.finite_Icc (-(r : ℤ)) r).prod (Set.finite_Icc
        (-((2 * r + 2) * (r + 2)) : ℤ) ((2 * r + 2) * (r + 2)))).subset ?_
      rintro ⟨i, j⟩ ⟨hi, hne⟩
      refine ⟨hi, ?_, ?_⟩
      · by_contra h
        refine hne ?_
        rw [slowRow_of_le_neg hi.1 (by simpa using (not_le.1 h).le)]
        have : (r : ℤ) + 1 ≤ (2 * r + 2) * (r + 2) := by nlinarith
        simp only at h ⊢
        omega
      · by_contra h
        refine hne ?_
        rw [slowRow_of_le hi.2 (by simpa using (not_le.1 h).le)]
        have : (r : ℤ) + 1 ≤ (2 * r + 2) * (r + 2) := by nlinarith
        simp only at h ⊢
        omega
  · push_cast at h
    simp only
    rcases lt_or_ge i (-r) with hi | hi
    · rw [hleft _ _ hi, Int.toNat_of_nonpos (by omega), labelSum]
      simp
    · rw [slowRow_of_le_neg hi h, htop _ _ (by omega)]
  · push_cast at h
    simp only
    rcases lt_or_ge (r : ℤ) i with hi | hi
    · rw [hright _ _ hi, labelSum_of_le ℓ (i := i.toNat) (by omega)]
    · rw [slowRow_of_le hi h, hbot _ _ (by omega)]
  · obtain ⟨i₀, h⟩ := exists_slowRow_succ r j
    refine ⟨i₀, fun i hi => ?_⟩
    by_cases h' : -(r : ℤ) ≤ i ∧ i ≤ r
    · simp only [h i h'.1 h'.2 hi]
    · exact hc _ _ _ (by omega)

end FoamCat.Sl2
