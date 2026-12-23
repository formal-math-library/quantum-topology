import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Strong approximation in a Dedekind domain

Elements of the fraction field of a Dedekind domain that are given at all nonzero primes, integral
at almost all of them, can be matched by one element, up to integral elements at every prime.

## Main result

* `IsDedekindDomain.exists_forall_valuation_sub_le_one`
-/

namespace IsDedekindDomain

variable {A F : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F]

open HeightOneSpectrum

/-- **Strong approximation.** Let `r u` be elements of the fraction field of a Dedekind domain, one
for each nonzero prime `u`, integral at `u` for almost all `u`. Then one element `f` differs from
every `r u` by an element that is integral at `u`. -/
theorem exists_forall_valuation_sub_le_one (r : HeightOneSpectrum A → F)
    (hr : {u : HeightOneSpectrum A | ¬ u.valuation F (r u) ≤ 1}.Finite) :
    ∃ f : F, ∀ u : HeightOneSpectrum A, u.valuation F (r u - f) ≤ 1 := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (hr.toFinset.image r)
  have hd0 : algebraMap A F d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  -- the numerators
  have hc (u : HeightOneSpectrum A) : ∃ c : A, u.valuation F (r u - algebraMap A F c /
      algebraMap A F d) ≤ 1 := by
    by_cases hu : u.valuation F (r u) ≤ 1
    · exact ⟨0, by simpa using hu⟩
    · obtain ⟨c, hc⟩ := hd (r u) (Finset.mem_image_of_mem r (hr.mem_toFinset.2 hu))
      refine ⟨c, ?_⟩
      rw [hc, Algebra.smul_def, mul_div_cancel_left₀ _ hd0, sub_self, map_zero]
      exact zero_le_one
  choose c hc using hc
  -- the order of the denominator
  have he (u : HeightOneSpectrum A) : ∃ e : ℕ, u.intValuation (d : A) = .exp (-(e : ℤ)) :=
    ⟨_, u.intValuation_if_neg (nonZeroDivisors.coe_ne_zero d)⟩
  choose e he using he
  have hfin := Support.finite A (algebraMap A F d)⁻¹
  obtain ⟨y, hy⟩ := exists_forall_sub_mem_ideal (s := hfin.toFinset) (fun u => u.asIdeal) e
    (fun u _ => u.prime) (fun u _ v _ huv h => huv (HeightOneSpectrum.ext h)) fun u => c u
  refine ⟨algebraMap A F y / algebraMap A F d, fun u => ?_⟩
  have h1 : u.valuation F (algebraMap A F (y - c u) / algebraMap A F d) ≤ 1 := by
    by_cases hu : u ∈ hfin.toFinset
    · have h := (u.intValuation_le_pow_iff_mem (y - c u) (e u)).2 (hy u hu)
      rw [← he u] at h
      rw [map_div₀, valuation_of_algebraMap, valuation_of_algebraMap]
      exact div_le_one_of_le₀ h zero_le
    · have hu : u.valuation F (algebraMap A F d)⁻¹ ≤ 1 := by
        by_contra h
        exact hu (hfin.mem_toFinset.2 (not_le.1 h))
      rw [div_eq_mul_inv, map_mul]
      exact mul_le_one' (u.valuation_le_one _) hu
  have h2 : r u - algebraMap A F y / algebraMap A F d = r u - algebraMap A F (c u) /
      algebraMap A F d - algebraMap A F (y - c u) / algebraMap A F d := by
    rw [map_sub]
    ring
  rw [h2]
  exact (Valuation.map_sub _ _ _).trans (max_le (hc u) h1)

end IsDedekindDomain
