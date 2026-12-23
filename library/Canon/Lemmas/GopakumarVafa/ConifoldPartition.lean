/-
The partition function of numbers supported on the multiples of one class.
-/
import Canon.Lemmas.GopakumarVafa.ConifoldExponential
import Canon.Lemmas.SkeinStructure.Deformation.ExpCoeff

/-!
# The partition function of one class

When the invariants live on the positive multiples of a class `C` of infinite order, the
coefficient at `n C` of the exponential of their series is the complete function of `k` times the
series at `k C`.  At `q = e ^ (i λ)` the exponential of the resolved conifold then determines the
numbers, `i ς`-series being genus series with plain signs.

## Main results

* `GopakumarVafa.finsum_mem_lists_eq_completeOfPowerSum`: the exponential on one class.
* `GopakumarVafa.map_genusSeries_conifoldNumber`: the genus series at `q = e ^ (i λ)`.
* `GopakumarVafa.eq_conifoldNumber_of_exp_rotated`: uniqueness of the logarithm there.
-/

noncomputable section

namespace GopakumarVafa

open GromovWitten SymmetricFunction Homfly.TorusKnot Finset

/-- **The exponential on the multiples of one class**. -/
theorem finsum_mem_lists_eq_completeOfPowerSum {M K : Type*} [AddCommMonoid M] [CommRing K]
    [Algebra ℚ K] {C : M} (hC : Function.Injective fun k : ℕ => k • C) {f : M → K}
    (hf : ∀ b, f b ≠ 0 → ∃ k : ℕ, b = k • C) (n : ℕ) :
    ∑ᶠ c ∈ {c : List M | (0 : M) ∉ c ∧ c.sum = n • C},
      algebraMap ℚ K (c.length.factorial : ℚ)⁻¹ * (c.map f).prod =
      completeOfPowerSum (fun k => (k : K) * f (k • C)) n := by
  classical
  let ι : Composition n → List M := fun c => c.blocks.map (· • C)
  have hι : Function.Injective ι := fun c c' h => Composition.ext (hC.list_map h)
  rw [← SkeinStructure.Deformation.sum_composition_eq_completeOfPowerSum,
    finsum_mem_eq_sum_of_inter_support_eq _ (t := univ.image ι) ?_, sum_image hι.injOn]
  · exact sum_congr rfl fun c _ => by simp [ι, List.map_map, Function.comp_def]
  · ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, coe_image, coe_univ,
      Set.image_univ, Set.mem_range]
    refine ⟨fun ⟨⟨h0, hs⟩, hne⟩ => ⟨?_, hne⟩, fun ⟨⟨a, ha⟩, hne⟩ => ⟨⟨?_, ?_⟩, hne⟩⟩
    · have hmem : ∀ b ∈ c, ∃ k : ℕ, b = k • C := fun b hb => hf b fun hz =>
        hne (by rw [List.prod_eq_zero (List.mem_map.2 ⟨b, hb, hz⟩), mul_zero])
      have hlift : ∀ c : List M, (∀ b ∈ c, ∃ k : ℕ, b = k • C) →
          ∃ l : List ℕ, l.map (· • C) = c := fun c hc => by
        induction c with
        | nil => exact ⟨[], rfl⟩
        | cons b c ih =>
          obtain ⟨k, rfl⟩ := hc b List.mem_cons_self
          obtain ⟨l, rfl⟩ := ih fun b hb => hc b (List.mem_cons_of_mem _ hb)
          exact ⟨k :: l, rfl⟩
      obtain ⟨l, rfl⟩ := hlift c hmem
      refine ⟨⟨l, fun {i} hi => Nat.pos_of_ne_zero fun hi0 =>
        h0 (List.mem_map.2 ⟨i, hi, by rw [hi0, zero_smul]⟩), hC ?_⟩, rfl⟩
      have hsum : ∀ l : List ℕ, (l.map (· • C)).sum = l.sum • C := fun l => by
        induction l with
        | nil => simp
        | cons k l ih => simp [ih, add_smul]
      simpa [hsum] using hs
    · subst ha
      simp only [ι, List.mem_map, not_exists, not_and]
      intro k hk hk0
      exact (a.blocks_pos hk).ne' (hC (by simpa using hk0))
    · subst ha
      have hsum : ∀ l : List ℕ, (l.map (· • C)).sum = l.sum • C := fun l => by
        induction l with
        | nil => simp
        | cons k l ih => simp [ih, add_smul]
      simp [ι, hsum, a.blocks_sum]

/-- `ς(i d) ^ (-2)` in powers of `λ`. -/
theorem coeff_inv_varsigma_sq_rotated {d : ℕ} (hd : d ≠ 0) (g : ℕ) :
    ((varsigma (Complex.I * d))⁻¹ ^ 2).coeff (2 * (g : ℤ) - 2) =
      -((doubleSinCoeff g : ℂ) * (d : ℂ) ^ (2 * (g : ℤ) - 2)) := by
  have hc : Complex.I * (d : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.2 hd)
  rw [inv_varsigma_sq hc, HahnSeries.coeff_single_mul,
    show 2 * (g : ℤ) - 2 - -2 = ((2 * g : ℕ) : ℤ) by push_cast; ring,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    PowerSeries.coeff_expand_mul, halfSinhcInvSq, PowerSeries.coeff_mk, doubleSinCoeff, mul_pow,
    pow_mul Complex.I, Complex.I_sq, mul_zpow, show (Complex.I) ^ (-2 : ℤ) = -1 by
      rw [zpow_neg, zpow_ofNat, Complex.I_sq, inv_neg, inv_one],
    show 2 * (g : ℤ) - 2 = ((2 * g : ℕ) : ℤ) + -2 by push_cast; ring,
    zpow_add₀ (Nat.cast_ne_zero.2 hd : (d : ℂ) ≠ 0) ((2 * g : ℕ) : ℤ), zpow_natCast]
  simp only [eq_ratCast]
  push_cast
  ring

/-- **The genus series at `q = e ^ (i λ)`** is `-d⁻¹ ς(i d) ^ (-2)`. -/
theorem map_genusSeries_conifoldNumber {d : ℕ} (hd : d ≠ 0) :
    (genusSeries fun g => conifoldNumber g d).map (algebraMap ℚ ℂ) =
      -(HahnSeries.C ((d : ℂ)⁻¹) * (varsigma (Complex.I * d))⁻¹ ^ 2) := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  ext m
  rw [HahnSeries.map_coeff, HahnSeries.coeff_neg, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]
  by_cases hm : ∃ g : ℕ, m = 2 * (g : ℤ) - 2
  · obtain ⟨g, rfl⟩ := hm
    rw [coeff_genusSeries, coeff_inv_varsigma_sq_rotated hd, conifoldNumber,
      show 2 * (g : ℤ) - 2 = 2 * (g : ℤ) - 3 + 1 by ring, zpow_add_one₀ hd']
    simp only [eq_ratCast]
    push_cast
    field_simp
  · simp only [not_exists] at hm
    rw [coeff_genusSeries_of_ne _ hm, map_zero,
      inv_varsigma_sq (mul_ne_zero Complex.I_ne_zero hd'), HahnSeries.coeff_single_mul,
      PowerSeries.coeff_coe]
    split_ifs with hneg
    · simp
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map,
        PowerSeries.coeff_expand_of_not_dvd _ two_ne_zero]
      · simp
      · rintro ⟨j, hj⟩
        exact hm j (by omega)

/-- **Uniqueness of the logarithm at `q = e ^ (i λ)`**. -/
theorem eq_conifoldNumber_of_exp_rotated {N : ℕ → ℕ → ℚ}
    (h : ∀ n, completeOfPowerSum (fun k => (k : LaurentSeries ℂ) *
        (genusSeries fun g => N g k).map (algebraMap ℚ ℂ)) n =
      completeOfPowerSum (fun k => -(varsigma (Complex.I * k))⁻¹ ^ 2) n) {g d : ℕ} (hd : 0 < d) :
    N g d = conifoldNumber g d := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 := eq_of_completeOfPowerSum_eq h d hd
  have h2 : (d : LaurentSeries ℂ) *
      (genusSeries fun g => conifoldNumber g d).map (algebraMap ℚ ℂ) =
      -(varsigma (Complex.I * d))⁻¹ ^ 2 := by
    rw [map_genusSeries_conifoldNumber hd.ne']
    rw [mul_neg (α := LaurentSeries ℂ), ← mul_assoc,
      ← map_natCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ), ← map_mul, mul_inv_cancel₀ hd',
      map_one, one_mul]
  rw [← h2] at h1
  have h3 : (d : LaurentSeries ℂ) ≠ 0 := by
    rw [← map_natCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
    exact HahnSeries.C_ne_zero hd'
  have h4 := congrArg (fun s : LaurentSeries ℂ => s.coeff (2 * (g : ℤ) - 2))
    (mul_left_cancel₀ h3 h1)
  simp only [HahnSeries.map_coeff, coeff_genusSeries] at h4
  exact (algebraMap ℚ ℂ).injective h4

end GopakumarVafa
