/-
Centred power sums of multisets of complex numbers.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PowerSum
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Centred power sums

The centred power sums of a multiset of complex numbers are the power sums of the differences to the
mean.  They do not change under translations, are homogeneous, are polynomials in the power sums and
the inverse of the number of members, and determine the multiset up to translations.

## Main definitions

* `GromovWitten.centredPowerSum`.

## Main results

* `GromovWitten.eq_of_powerSum_eq`: power sums determine a multiset.
* `GromovWitten.centredPowerSum_map_affine`.
* `GromovWitten.centredPowerSum_eq_sum`.
* `GromovWitten.exists_eq_map_add_of_centredPowerSum_eq`.
* `GromovWitten.eq_replicate_of_centredPowerSum_eq_zero`.
-/

open MvPolynomial

noncomputable section

namespace GromovWitten

/-- The power sum of degree zero is the number of members. -/
@[simp]
theorem powerSum_zero (B : Multiset ℂ) : powerSum 0 B = Multiset.card B := by
  simp [powerSum_apply]

/-- The power sum of degree one is the sum. -/
@[simp]
theorem powerSum_one (B : Multiset ℂ) : powerSum 1 B = B.sum := by
  simp [powerSum_apply]

/-- Elementary symmetric functions are determined by the power sums up to the same degree. -/
theorem aeval_esymm_eq {r : ℕ} {x y : Fin r → ℂ} {m : ℕ}
    (h : ∀ l, 1 ≤ l → l ≤ m → ∑ i, x i ^ l = ∑ i, y i ^ l) :
    aeval x (esymm (Fin r) ℂ m) = aeval y (esymm (Fin r) ℂ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have key : ∀ z : Fin r → ℂ, (m : ℂ) * aeval z (esymm (Fin r) ℂ m) = (-1) ^ (m + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m with a.1 < m,
          (-1) ^ a.1 * aeval z (esymm (Fin r) ℂ a.1) * ∑ i, z i ^ a.2 := fun z => by
      simpa [psum] using congrArg (aeval z) (mul_esymm_eq_sum (Fin r) ℂ m)
    refine mul_left_cancel₀ hm' ?_
    rw [key, key]
    refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
    obtain ⟨ha, ham⟩ := Finset.mem_filter.1 ha
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.1 ha
    rw [ih a.1 ham fun l h1 h2 => h l h1 (by omega), h a.2 (by omega) (by omega)]

/-- **Power sums determine a multiset** of complex numbers. -/
theorem eq_of_powerSum_eq {B B' : Multiset ℂ} (hcard : Multiset.card B = Multiset.card B')
    (h : ∀ l, 1 ≤ l → l ≤ Multiset.card B → powerSum l B = powerSum l B') : B = B' := by
  obtain ⟨r, hr⟩ : ∃ r, Multiset.card B = r := ⟨_, rfl⟩
  have hex : ∀ S : Multiset ℂ, Multiset.card S = r → ∃ x : Fin r → ℂ, Finset.univ.val.map x = S :=
    fun S hS => by
      obtain ⟨L, rfl⟩ := Quot.exists_rep S
      obtain rfl : L.length = r := hS
      exact ⟨L.get, (Fin.univ_val_map L.get).trans (congrArg _ (List.ofFn_get L))⟩
  obtain ⟨x, rfl⟩ := hex B hr
  obtain ⟨y, rfl⟩ := hex B' (hcard ▸ hr)
  have hprod : ((Finset.univ.val.map x).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((Finset.univ.val.map y).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcard]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← aeval_esymm_eq_multiset_esymm (Fin r) ℂ, ← aeval_esymm_eq_multiset_esymm (Fin r) ℂ,
      aeval_esymm_eq fun l h1 h2 => ?_]
    have := h l h1 (by rw [hcard]; exact h2.trans (Finset.mem_range_succ_iff.1 hj))
    rwa [powerSum_apply, powerSum_apply, Multiset.map_map, Multiset.map_map] at this
  rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map x), hprod,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- The sum of the powers of the differences to the mean. -/
def centredPowerSum (l : ℕ) (B : Multiset ℂ) : ℂ :=
  powerSum l (B.map (· - B.sum / Multiset.card B))

/-- **Affine changes**: centred power sums are invariant under translations and homogeneous. -/
theorem centredPowerSum_map_affine (l : ℕ) (B : Multiset ℂ) (t c : ℂ) :
    centredPowerSum l (B.map fun b => t * b + c) = t ^ l * centredPowerSum l B := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp [centredPowerSum]
  have hB' : (Multiset.card B : ℂ) ≠ 0 := by
    exact_mod_cast (Multiset.card_pos.2 hB).ne'
  have hsum : (B.map fun b => t * b + c).sum = t * B.sum + Multiset.card B * c := by
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_id', Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul]
  rw [centredPowerSum, centredPowerSum, hsum, Multiset.card_map, powerSum_apply, powerSum_apply,
    Multiset.map_map, Multiset.map_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun b _ => ?_)
  simp only [Function.comp_apply]
  rw [← mul_pow]
  congr 1
  field_simp
  ring

/-- Centred power sums in terms of power sums. -/
theorem centredPowerSum_eq_sum (l : ℕ) (B : Multiset ℂ) :
    centredPowerSum l B = ∑ j ∈ Finset.range (l + 1),
      powerSum j B * (-(powerSum 1 B / Multiset.card B)) ^ (l - j) * l.choose j := by
  rw [centredPowerSum, powerSum_apply, Multiset.map_map, powerSum_one]
  simp only [Function.comp_apply, sub_eq_add_neg, add_pow, powerSum_apply,
    ← Multiset.sum_map_mul_right]
  exact Multiset.sum_map_sum ..

/-- Centred power sums determine a multiset up to translations. -/
theorem exists_eq_map_add_of_centredPowerSum_eq {B B' : Multiset ℂ}
    (hcard : Multiset.card B = Multiset.card B')
    (h : ∀ l, 2 ≤ l → l ≤ Multiset.card B → centredPowerSum l B = centredPowerSum l B') :
    ∃ c, B' = B.map (· + c) := by
  rcases eq_or_ne B 0 with rfl | hB
  · exact ⟨0, by simpa [eq_comm] using hcard⟩
  have key : ∀ S : Multiset ℂ, Multiset.card S ≠ 0 →
      (S.map (· - S.sum / Multiset.card S)).sum = 0 := fun S hS => by
    have hS' : (Multiset.card S : ℂ) ≠ 0 := by exact_mod_cast hS
    rw [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul, mul_div_cancel₀ _ hS', sub_self]
  have hB' : Multiset.card B ≠ 0 := (Multiset.card_pos.2 hB).ne'
  have heq := eq_of_powerSum_eq (B := B.map (· - B.sum / Multiset.card B))
    (B' := B'.map (· - B'.sum / Multiset.card B')) (by simpa using hcard) fun l h1 h2 => by
      rcases h1.eq_or_lt with rfl | h1
      · rw [powerSum_one, powerSum_one, key B hB', key B' (hcard ▸ hB')]
      · exact h l h1 (by simpa using h2)
  refine ⟨B'.sum / Multiset.card B' - B.sum / Multiset.card B, ?_⟩
  have := congrArg (Multiset.map (· + B'.sum / Multiset.card B')) heq
  simp only [Multiset.map_map, Function.comp_def, sub_add_cancel, Multiset.map_id'] at this
  exact this.symm.trans (Multiset.map_congr rfl fun b _ => by ring)

/-- Only repeated numbers have all centred power sums zero. -/
theorem eq_replicate_of_centredPowerSum_eq_zero {B : Multiset ℂ}
    (h : ∀ l, 2 ≤ l → l ≤ Multiset.card B → centredPowerSum l B = 0) :
    ∃ c, B = .replicate (Multiset.card B) c := by
  obtain ⟨c, hc⟩ := exists_eq_map_add_of_centredPowerSum_eq
    (B := .replicate (Multiset.card B) 0) (B' := B) (by simp) fun l h1 h2 => by
      have hl : l ≠ 0 := by omega
      rw [h l h1 (by simpa using h2), centredPowerSum, Multiset.map_replicate, powerSum_replicate]
      simp [hl]
  exact ⟨c, by simpa using hc⟩

end GromovWitten
