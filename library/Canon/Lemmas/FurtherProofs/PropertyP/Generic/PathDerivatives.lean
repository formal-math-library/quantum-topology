/-
The derivatives of the holonomy along a family of paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathWeights

/-!
# Derivatives of the holonomy

The derivatives on the box of the holonomy and of its first variation are bounded by the averages
over the paths of the derivatives of the forms.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_boxSize_holonomy_le`,
  `FurtherProofs.PropertyP.PathFamily.exists_boxSize_holonomyDeriv_le`: the estimates.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- Products with a unit quaternion. -/
theorem boxSize_const_mul {a : ℍ[ℝ]} (ha : ‖a‖ = 1) {h : (Fin 4 → ℝ) → ℍ[ℝ]} (hh : ContDiff ℝ ∞ h)
    (m : ℕ) (p : Fin 4 → ℝ) : boxSize m (fun p => a * h p) p = boxSize m h p := by
  let L : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] :=
    { toLinearMap := LinearMap.mulLeft ℝ a
      norm_map' := fun v => by simp [ha] }
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := L.norm_iteratedFDeriv_comp_left (hh.contDiffAt (x := p)) (i := i) (mod_cast le_top)
  rw [← ofReal_norm, ← ofReal_norm]
  exact congrArg ENNReal.ofReal h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

namespace PathFamily

variable (γ : PathFamily e G)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem sweep_mono {u v : M → ℝ≥0∞} (h : u ≤ v) : γ.sweep u ≤ γ.sweep v :=
  γ.push_mono fun _ _ => lintegral_mono fun _ => h _

/-- Two orders at once. -/
theorem exists_familySize_add_le (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ i ≤ m, ∀ A : Fin 4 → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A j)) →
      ∀ p ∈ γ.box, ∀ T : ℝ≥0, γ.sweep (orderSize e i A) (γ.coord p) ≤ T →
        familySize i (γ.along A) p + familySize (i - 1) (γ.along A) p ≤ c * T := by
  choose C hC using γ.exists_familySize_le he
  have hC0 : ∀ i ≤ m, (C i : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), (C i : ℝ) := fun i hi =>
    Finset.single_le_sum (f := fun i => (C i : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  refine ⟨1 + 2 * ∑ i ∈ Finset.range (m + 1), (C i : ℝ), le_add_of_nonneg_right
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _)),
    fun i hi A hA p hp T hT => ?_⟩
  have h1 : ∀ k ≤ i, familySize k (γ.along A) p ≤
      (∑ i ∈ Finset.range (m + 1), (C i : ℝ)) * T := fun k hk => by
    have hmono : orderSize e k A ≤ orderSize e i A := by
      induction hk with
      | refl => exact le_rfl
      | @step n hn ih =>
        exact (ih (by omega) ((γ.sweep_mono (orderSize_le_succ n A) _).trans hT)).trans
          (orderSize_le_succ n A)
    have h2 := (hC k A hA p hp).trans (mul_le_mul_right ((γ.sweep_mono hmono _).trans hT) _)
    rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), NNReal.coe_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (hC0 k (hk.trans hi)) (NNReal.coe_nonneg _))
  nlinarith [h1 i le_rfl, h1 (i - 1) (Nat.sub_le i 1), NNReal.coe_nonneg T]

/-- **Derivatives of the holonomy.** -/
theorem exists_boxSize_holonomy_le (he : IsLocalFrameOn I E ∞ e univ) (hq : ‖q γ.element‖ = 1)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ (A : Fin 4 → M → ℍ[ℝ]) (p : Fin 4 → ℝ) (R : ℝ≥0), IsConnection I q A →
      p ∈ γ.box → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → γ.sweep (orderSize e i A) (γ.coord p) ≤ R ^ i) →
        boxSize m (γ.holonomy q A) p ≤ C * R ^ m := by
  obtain ⟨c, hc1, hc⟩ := γ.exists_familySize_add_le he m
  choose D hD0 hD using exists_norm_iteratedFDeriv_transport_le (Y := Fin 4 → ℝ)
  refine ⟨(∑ n ∈ Finset.range (m + 1), (D n).toNNReal * c.toNNReal ^ n), fun A p R hA hp hR h => ?_⟩
  have hR' : (1 : ℝ) ≤ R := mod_cast hR
  have hb := γ.isImaginaryFamily hA
  have h1 : ∀ n ≤ m, ‖iteratedFDeriv ℝ n
      (fun p => transport (fun s => γ.along A (s, p)) 1) p‖ₑ ≤
        ((D n).toNNReal * c.toNNReal ^ n : ℝ≥0) * (R : ℝ≥0∞) ^ m := fun n hn => by
    have h2 := hD n (γ.along A) p (c * R) hb (by positivity) fun i hi1 hi => by
      have h3 := hc i (hi.trans hn) A (fun j => (hA j).1) p hp (R ^ i) (by
        rw [ENNReal.coe_pow]
        exact h i hi1 (hi.trans hn))
      refine h3.trans ?_
      rw [mul_pow, NNReal.coe_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc1 (by omega)) (by positivity)
    rw [← ofReal_norm, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    rw [mul_pow, ← mul_assoc, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow,
      Real.coe_toNNReal _ (hD0 n), Real.coe_toNNReal c (zero_le_one.trans hc1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR' hn)
      (mul_nonneg (hD0 n) (pow_nonneg (zero_le_one.trans hc1) n))
  have hs : ‖star (q γ.element)‖ = 1 := by rw [Quaternion.norm_star, hq]
  refine (boxSize_const_mul hs hb.contDiff_transport m p).le.trans ?_
  refine (Finset.sum_le_sum fun n hn =>
    h1 n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).trans_eq ?_
  rw [← Finset.sum_mul, ENNReal.ofNNReal_finsetSum]

/-- **Derivatives of the first variation.** -/
theorem exists_boxSize_holonomyDeriv_le (he : IsLocalFrameOn I E ∞ e univ)
    (hq : ‖q γ.element‖ = 1) (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : Fin 4 → M → ℍ[ℝ]) (p : Fin 4 → ℝ)
      (R B : ℝ≥0), IsConnection I q A → IsConnection I q a → p ∈ γ.box → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → γ.sweep (orderSize e i A) (γ.coord p) ≤ R ^ i) →
      (∀ i ≤ m, γ.sweep (orderSize e i a) (γ.coord p) ≤ B * R ^ i) →
        boxSize m (γ.holonomyDeriv q A a) p ≤ C * B * R ^ m := by
  obtain ⟨c, hc1, hc⟩ := γ.exists_familySize_add_le he m
  choose D hD0 hD using exists_norm_iteratedFDeriv_transportDeriv_le (Y := Fin 4 → ℝ)
  refine ⟨(∑ n ∈ Finset.range (m + 1), (D n * c).toNNReal * c.toNNReal ^ n),
    fun A a p R B hA ha hp hR h ha' => ?_⟩
  have hR' : (1 : ℝ) ≤ R := mod_cast hR
  have hc0 := zero_le_one.trans hc1
  have hb := γ.isImaginaryFamily hA
  have hba := γ.isImaginaryFamily ha
  have h1 : ∀ n ≤ m, ‖iteratedFDeriv ℝ n (fun p => transportDeriv (fun s => γ.along A (s, p))
      fun s => γ.along a (s, p)) p‖ₑ ≤
        ((D n * c).toNNReal * c.toNNReal ^ n : ℝ≥0) * (B * (R : ℝ≥0∞) ^ m) := fun n hn => by
    have h2 : ∀ ε : ℝ, 0 < ε → ‖iteratedFDeriv ℝ n (fun p => transportDeriv
        (fun s => γ.along A (s, p)) fun s => γ.along a (s, p)) p‖ ≤
          D n * (c * (B + ε)) * (c * R) ^ n := fun ε hε => by
      refine hD n (γ.along A) (γ.along a) p (c * R) (c * (B + ε)) hb hba (by positivity)
        (by positivity) (fun i hi1 hi => ?_) fun i hi => ?_
      · have h3 := hc i (hi.trans hn) A (fun j => (hA j).1) p hp (R ^ i) (by
          rw [ENNReal.coe_pow]
          exact h i hi1 (hi.trans hn))
        refine h3.trans ?_
        rw [mul_pow, NNReal.coe_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc1 (by omega)) (by positivity)
      · have h3 := hc i (hi.trans hn) a (fun j => (ha j).1) p hp (B * R ^ i) (by
          rw [ENNReal.coe_mul, ENNReal.coe_pow]
          exact ha' i (hi.trans hn))
        refine h3.trans ?_
        rw [NNReal.coe_mul, NNReal.coe_pow, mul_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc1)
    have h3 : ‖iteratedFDeriv ℝ n (fun p => transportDeriv (fun s => γ.along A (s, p))
        fun s => γ.along a (s, p)) p‖ ≤ D n * (c * B) * (c * R) ^ n := by
      have ht : Filter.Tendsto (fun ε : ℝ => D n * (c * (B + ε)) * (c * R) ^ n) (𝓝[>] 0)
          (𝓝 (D n * (c * (B + 0)) * (c * R) ^ n)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [add_zero] at ht
      exact ge_of_tendsto ht (by
        filter_upwards [self_mem_nhdsWithin] with ε hε using h2 ε hε)
    rw [← ofReal_norm, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
    rw [mul_pow, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow,
      Real.coe_toNNReal _ (mul_nonneg (hD0 n) hc0), Real.coe_toNNReal c hc0]
    calc D n * (c * B) * (c ^ n * (R : ℝ) ^ n) = D n * c * c ^ n * (B * (R : ℝ) ^ n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR' hn)
        (NNReal.coe_nonneg B)) (mul_nonneg (mul_nonneg (hD0 n) hc0) (pow_nonneg hc0 n))
  have hs : ‖star (q γ.element)‖ = 1 := by rw [Quaternion.norm_star, hq]
  refine (boxSize_const_mul hs (hb.contDiff_transportDeriv hba) m p).le.trans ?_
  refine (Finset.sum_le_sum fun n hn =>
    h1 n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).trans_eq ?_
  rw [← Finset.sum_mul, ENNReal.ofNNReal_finsetSum, mul_assoc]

end PathFamily

end FurtherProofs.PropertyP
