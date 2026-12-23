/-
Series in `q` that are Borel resummations of their expansions at `q = e^h`.
-/
import Canon.Lemmas.GukovManolescu.BorelProduct
import Canon.Lemmas.GukovManolescu.SeriesUniqueness
import Canon.Lemmas.FurtherProofs.StokesIntegrality.Ambiguity
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion

/-!
# Borel resummation of expansions in `h`

A formal series in `h` has at most one Borel resummation that is a series in `q = e^h`.  Linear
relations between formal series whose coefficients are sums of exponentials `c e^{μ h}` hold for
their Borel resummations too, with `c q^μ` in place of `c e^{μ h}`.

* `AdditionalLemmas.KnotSeries.IsBorelResummation`: the values of a series in `q` are the means of the
  lateral Borel sums.
* `AdditionalLemmas.KnotSeries.IsBorelResummation.eq`: it is unique.
* `AdditionalLemmas.KnotSeries.isBorelResummation_of_finite_support`: finite series are resummations.
* `AdditionalLemmas.KnotSeries.sum_single_mul_eq_zero`: linear relations pass to the resummations.
-/

open Filter GukovManolescu PowerSeries
open scoped Topology

namespace AdditionalLemmas.KnotSeries

/-- The series `φ` in powers of `q` is **the Borel resummation** of `∑ a_r h^r`: it converges in the
unit disc, and its value at `q = e^h` is the mean of the two lateral Borel sums, for `h < 0` near
`0`. -/
def IsBorelResummation (a : ℕ → ℚ) (φ : HahnSeries ℚ ℚ) : Prop :=
  ConvergesInUnitDisc φ ∧ ∀ᶠ h : ℝ in 𝓝[<] 0, ∃ s₁ s₂ : ℂ,
    (PowerSeries.mk fun r => (a r : ℂ)).HasUpperLateralBorelSum h s₁ ∧
    (PowerSeries.mk fun r => (a r : ℂ)).HasLowerLateralBorelSum h s₂ ∧
    (evalExp φ h : ℂ) = (s₁ + s₂) / 2

variable {a : ℕ → ℚ} {φ ψ : HahnSeries ℚ ℚ}

/-- A formal series has at most one Borel resummation. -/
theorem IsBorelResummation.eq (hφ : IsBorelResummation a φ) (hψ : IsBorelResummation a ψ) :
    φ = ψ := by
  refine eq_of_evalExp_eq hφ.1 hψ.1 ?_
  filter_upwards [hφ.2, hψ.2] with h ⟨s₁, s₂, h₁, h₂, hs⟩ ⟨t₁, t₂, k₁, k₂, ht⟩
  obtain ⟨θ, hθ, hθ'⟩ := (h₁.and k₁).exists
  obtain ⟨η, hη, hη'⟩ := (h₂.and k₂).exists
  rw [LogLaplace.sum_unique hθ hθ', LogLaplace.sum_unique hη hη', ← ht] at hs
  exact_mod_cast hs

/-- A finite series is the Borel resummation of its expansion. -/
theorem isBorelResummation_of_finite_support (hφ : φ.support.Finite)
    (hexp : HasExpExpansion φ fun r => a r) : IsBorelResummation a φ := by
  refine ⟨fun r _ => summable_of_ne_finset_zero (s := hφ.toFinset) fun e he => by
    rw [show φ.coeff e = 0 by simpa using he, Rat.cast_zero, zero_mul],
    Eventually.of_forall fun h => ?_⟩
  have h1 := FurtherNotions.BorelRay.hasLateralBorelSum_of_finite_support hφ hexp h
  simp only [Complex.ofReal_ratCast] at h1
  exact ⟨_, _, h1.1, h1.2, by ring⟩

/-- The value of a monomial times a series. -/
theorem hasSum_single_mul {x s : ℝ}
    (h : HasSum (fun e : ℚ => (φ.coeff e : ℝ) * Real.exp (e * x)) s) (μ c : ℚ) :
    HasSum (fun e : ℚ => ((HahnSeries.single μ c * φ).coeff e : ℝ) * Real.exp (e * x))
      (c * Real.exp (μ * x) * s) := by
  refine ((Equiv.subRight μ).hasSum_iff.2 (h.mul_left (c * Real.exp (μ * x)))).congr_fun fun e => ?_
  rw [HahnSeries.coeff_single_mul, Function.comp_apply, Equiv.subRight_apply, mul_mul_mul_comm,
    ← Real.exp_add]
  push_cast
  ring_nf

/-- The value of a series that converges in the unit disc. -/
theorem hasSum_evalExp_of_neg (hφ : ConvergesInUnitDisc φ) {x : ℝ} (hx : x < 0) :
    HasSum (fun e : ℚ => (φ.coeff e : ℝ) * Real.exp (e * x)) (evalExp φ x) := by
  refine hasSum_evalExp ((hφ (Real.exp x) ⟨Real.exp_pos x, Real.exp_lt_one_iff.2 hx⟩).congr
    fun e => ?_)
  rw [← Real.exp_mul, mul_comm x]

/-- A series whose values are sums at all `h < 0` converges in the unit disc. -/
theorem convergesInUnitDisc_of_summable
    (h : ∀ x : ℝ, x < 0 → Summable fun e : ℚ => (φ.coeff e : ℝ) * Real.exp (e * x)) :
    ConvergesInUnitDisc φ := fun r hr => by
  refine (h (Real.log r) (Real.log_neg hr.1 hr.2)).congr fun e => ?_
  rw [mul_comm (e : ℝ), Real.exp_mul, Real.exp_log hr.1]

/-- Multiples of Borel resummations. -/
theorem IsBorelResummation.smul (hφ : IsBorelResummation a φ) (c : ℚ) :
    IsBorelResummation (fun r => c * a r) (c • φ) := by
  have h1 : ∀ x : ℝ, x < 0 → HasSum (fun e : ℚ => ((c • φ).coeff e : ℝ) * Real.exp (e * x))
      (c * evalExp φ x) := fun x hx => by
    refine ((hasSum_evalExp_of_neg hφ.1 hx).mul_left (c : ℝ)).congr_fun fun e => ?_
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    push_cast
    ring
  have h2 : (PowerSeries.mk fun r => ((c * a r : ℚ) : ℂ)) =
      (c : ℂ) • PowerSeries.mk fun r => (a r : ℂ) := by
    ext r
    simp
  refine ⟨convergesInUnitDisc_of_summable fun x hx => (h1 x hx).summable, ?_⟩
  filter_upwards [hφ.2, self_mem_nhdsWithin] with x ⟨s₁, s₂, h₁, h₂, hs⟩ hx
  rw [h2]
  refine ⟨c * s₁, c * s₂, h₁.mono fun θ hθ =>
    FurtherProofs.StokesIntegrality.hasBorelSumAlong_smul _ hθ, h₂.mono fun θ hθ =>
    FurtherProofs.StokesIntegrality.hasBorelSumAlong_smul _ hθ, ?_⟩
  rw [← ofReal_evalExp, evalExp_eq_tsum_exp, (h1 x hx).tsum_eq, Complex.ofReal_mul, ofReal_evalExp,
    hs, Complex.ofReal_ratCast]
  ring

/-- The series `0` is its own Borel resummation. -/
theorem isBorelResummation_zero : IsBorelResummation (fun _ => 0) 0 := by
  have h : (PowerSeries.mk fun _ : ℕ => ((0 : ℚ) : ℂ)) = 0 := by
    ext r
    simp
  refine ⟨fun r _ => by simp, Eventually.of_forall fun x => ?_⟩
  rw [h]
  exact ⟨0, 0, Eventually.of_forall (BorelSum.zero x), Eventually.of_forall (BorelSum.zero x), by
    simp [evalExp]⟩

/-- A linear relation with sums of exponentials as coefficients passes to the Borel sums in one
direction. -/
theorem sum_exp_mul_eq_zero {ι : Type*} (A : Finset ι) (c μ : ι → ℚ) {b : ι → PowerSeries ℚ}
    (h : ∑ i ∈ A, PowerSeries.C (c i) * ((expUnitB (μ i) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
      b i = 0) {x θ : ℝ} (hθ : 0 < Real.cos θ) {s : ι → ℂ}
    (hs : ∀ i ∈ A, HasBorelSumAlong (PowerSeries.mk fun r => ((coeff r (b i) : ℚ) : ℂ)) x θ
      (s i)) :
    ∑ i ∈ A, (c i : ℂ) * (Complex.exp (μ i * x) * s i) = 0 := by
  set r : ℝ := (|x| + 1) / Real.cos θ with hr
  have hx : ‖(x : ℂ)‖ < r * Real.cos θ := by
    rw [hr, div_mul_cancel₀ _ hθ.ne', Complex.norm_real, Real.norm_eq_abs]
    exact lt_add_one _
  have hexp : ∀ i, ∑' k : ℕ, (μ i : ℂ) ^ k / (k.factorial : ℂ) * (x : ℂ) ^ k =
      Complex.exp (μ i * x) := fun i => by
    rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp ((μ i : ℂ) * x)).tsum_eq]
    exact tsum_congr fun k => by rw [mul_pow]; ring
  have key : ∀ i ∈ A, HasBorelSumAlong ((c i : ℂ) • (PowerSeries.mk (fun k : ℕ =>
      (μ i : ℂ) ^ k / (k.factorial : ℂ)) * PowerSeries.mk fun r => ((coeff r (b i) : ℚ) : ℂ))) x θ
      (c i * (Complex.exp (μ i * x) * s i)) := fun i hi => by
    rw [← hexp]
    refine FurtherProofs.StokesIntegrality.hasBorelSumAlong_smul _ (BorelSum.mul_of_le
      (C := Real.exp (|(μ i : ℝ)| * r)) (by positivity) (fun k => ?_) hx (hs i hi))
    have h1 := Real.pow_div_factorial_le_exp (|(μ i : ℝ)| * r) (by positivity) k
    rwa [norm_div, norm_pow, Complex.norm_natCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs, div_mul_eq_mul_div, ← mul_pow]
  have hsum : ∀ B ⊆ A, HasBorelSumAlong (∑ i ∈ B, (c i : ℂ) • (PowerSeries.mk (fun k : ℕ =>
      (μ i : ℂ) ^ k / (k.factorial : ℂ)) * PowerSeries.mk fun r => ((coeff r (b i) : ℚ) : ℂ))) x θ
      (∑ i ∈ B, c i * (Complex.exp (μ i * x) * s i)) := fun B => by
    classical
    induction B using Finset.induction_on with
    | empty => exact fun _ => BorelSum.zero x θ
    | insert i B hi ih =>
      intro hB
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact BorelSum.add (key i (hB (Finset.mem_insert_self i B)))
        (ih ((Finset.subset_insert i B).trans hB))
  refine LogLaplace.sum_unique (hsum A subset_rfl) ?_
  have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) h
  rw [map_zero, map_sum] at h1
  refine cast (congrArg (HasBorelSumAlong · _ _ _) ?_) (BorelSum.zero (x : ℂ) θ)
  refine h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_assoc, map_mul, map_mul, PowerSeries.map_C, ← PowerSeries.smul_eq_C_mul]
  congr 2
  · ext k
    simp [coeff_coe_expUnit]
  · ext k
    simp

/-- **Linear relations pass to Borel resummations.**  If formal series `b i` in `h` have Borel
resummations `φ i` and `∑ c_i e^{μ_i h} b_i = 0`, then `∑ c_i q^{μ_i} φ_i = 0`. -/
theorem sum_single_mul_eq_zero {ι : Type*} (A : Finset ι) (c μ : ι → ℚ) {b : ι → PowerSeries ℚ}
    {φ : ι → HahnSeries ℚ ℚ}
    (hφ : ∀ i ∈ A, IsBorelResummation (fun r => coeff r (b i)) (φ i))
    (h : ∑ i ∈ A, PowerSeries.C (c i) * ((expUnitB (μ i) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
      b i = 0) :
    ∑ i ∈ A, HahnSeries.single (μ i) (c i) * φ i = 0 := by
  have hval : ∀ x : ℝ, x < 0 → HasSum (fun e : ℚ =>
      ((∑ i ∈ A, HahnSeries.single (μ i) (c i) * φ i).coeff e : ℝ) * Real.exp (e * x))
      (∑ i ∈ A, c i * Real.exp (μ i * x) * evalExp (φ i) x) := fun x hx => by
    refine (hasSum_sum fun i hi => hasSum_single_mul (hasSum_evalExp_of_neg (hφ i hi).1 hx) (μ i)
      (c i)).congr_fun fun e => ?_
    rw [HahnSeries.coeff_sum, Rat.cast_sum, Finset.sum_mul]
  refine eq_of_evalExp_eq (convergesInUnitDisc_of_summable fun x hx => (hval x hx).summable)
    isBorelResummation_zero.1 ?_
  have hcos : ∀ᶠ θ : ℝ in 𝓝 0, 0 < Real.cos θ :=
    Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [(Filter.eventually_all_finset A).2 fun i hi => (hφ i hi).2, self_mem_nhdsWithin]
    with x hx hx0
  choose! s₁ s₂ h₁ h₂ hs using hx
  obtain ⟨θ, hθ, hθ'⟩ := (((Filter.eventually_all_finset A).2 h₁).and
    (hcos.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨η, hη, hη'⟩ := (((Filter.eventually_all_finset A).2 h₂).and
    (hcos.filter_mono nhdsWithin_le_nhds)).exists
  have k₁ := sum_exp_mul_eq_zero A c μ h hθ' hθ
  have k₂ := sum_exp_mul_eq_zero A c μ h hη' hη
  rw [evalExp_eq_tsum_exp, (hval x hx0).tsum_eq]
  refine Complex.ofReal_injective ?_
  calc ((∑ i ∈ A, c i * Real.exp (μ i * x) * evalExp (φ i) x : ℝ) : ℂ)
      = ∑ i ∈ A, (c i * (Complex.exp (μ i * x) * s₁ i) +
          c i * (Complex.exp (μ i * x) * s₂ i)) / 2 := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        push_cast
        rw [hs i hi]
        ring
    _ = 0 := by rw [← Finset.sum_div, Finset.sum_add_distrib, k₁, k₂, add_zero, zero_div]
    _ = ((evalExp (0 : HahnSeries ℚ ℚ) x : ℝ) : ℂ) := by simp [evalExp]

end AdditionalLemmas.KnotSeries
