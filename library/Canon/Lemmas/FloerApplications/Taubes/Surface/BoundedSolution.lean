/-
Bounded solutions of a massive Cauchy-Riemann equation on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.LocalSolution

/-!
# Bounded solutions on a punctured surface

The equation `df(X) + i df(iX) + B f + r f̄ = g` with a bounded potential `B` and a large mass `r`
has exactly one bounded solution for every bounded right side.

## Main result

* `FarFloer.Taubes.exists_forall_existsUnique_bounded`
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {f : v.Domain → ℂ} {z : v.Domain}

/-- The operators with two potentials. -/
theorem surfaceOperator_sub_surfaceOperator (hz : z ∈ v.interior) (T T' : v.Domain → ℂ →L[ℝ] ℂ) :
    surfaceOperator v X T f z - surfaceOperator v X T' f z = T z (f z) - T' z (f z) := by
  obtain ⟨L, hL, h1⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := f) hz
  obtain ⟨L', hL', h2⟩ := surfaceOperator_of_mem (X := X) (T := T') (f := f) hz
  rw [h1, h2, hL, hL', add_sub_add_left_eq_sub]

/-- Solutions up to half of the right side, with a bounded potential. -/
private theorem exists_half_solution [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (K : ℝ) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ≥ r₀, ∀ B : v.Domain → ℂ →L[ℝ] ℂ, (∀ z ∈ v.interior, ‖B z‖ ≤ K) →
      ∀ g : v.Domain → ℂ, (∀ p ∈ v.punctures, g p = 0) →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior → ∀ G : ℝ, (∀ z, ‖g z‖ ≤ G) →
          ∃ f : v.Domain → ℂ, (∀ p ∈ v.punctures, f p = 0) ∧
            ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ (∀ z, ‖f z‖ ≤ C * G) ∧
              ∀ z, ‖g z - surfaceOperator v X (fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)) f z‖ ≤
                G * (1 / 2) := by
  obtain ⟨C, r₀, hr₀, h⟩ := exists_approximate_solution hX
  refine ⟨|C| / r₀, max r₀ (2 * (|C| * (1 + |K|))), by positivity,
    fun r hr B hB g hg0 hg G hG => ?_⟩
  have hr0 : 0 < r := hr₀.trans_le ((le_max_left _ _).trans hr)
  obtain ⟨f, hf0, hf, h1⟩ := h r ((le_max_left _ _).trans hr) g hg0 hg G hG
  have h2 (z : v.Domain) {a : ℝ} (ha : r * a ≤ C * G) : a ≤ |C| * G / r := by
    rw [le_div_iff₀ hr0, mul_comm]
    exact ha.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ((norm_nonneg _).trans (hG z)))
  refine ⟨f, hf0, hf, fun z => (h2 z (h1 z).1).trans ?_, fun z => ?_⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) ((norm_nonneg _).trans (hG z))) hr₀
      ((le_max_left _ _).trans hr)
  by_cases hz : z ∈ v.interior
  · have h3 := surfaceOperator_sub_surfaceOperator (X := X) (f := f) hz
      (fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)) (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ))
    rw [← sub_apply, add_sub_cancel_right] at h3
    have h4 : ‖B z (f z)‖ ≤ |K| * (|C| * G / r) :=
      ((B z).le_of_opNorm_le ((hB z hz).trans (le_abs_self K)) _).trans
        (mul_le_mul_of_nonneg_left (h2 z (h1 z).1) (abs_nonneg K))
    have h5 : |C| * G / r + |K| * (|C| * G / r) ≤ G * (1 / 2) := by
      have h6 : |C| * G / r + |K| * (|C| * G / r) = |C| * (1 + |K|) * G / r := by ring
      rw [h6, div_le_iff₀ hr0]
      linarith [mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hr)
        ((norm_nonneg _).trans (hG z))]
    rw [norm_sub_rev, ← sub_add_sub_cancel _
      (surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f z), h3]
    linarith [norm_add_le (B z (f z))
      (surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f z - g z), h2 z (h1 z).2]
  · rw [hg0 z (not_not.1 hz), surfaceOperator_of_mem_punctures (not_not.1 hz), sub_zero, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hG z)) (by norm_num)

/-- **Bounded solutions exist and are unique** if the mass `r` is large. -/
theorem exists_forall_existsUnique_bounded [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (K : ℝ) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, ∀ B : v.Domain → ℂ →L[ℝ] ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ B v.interior → (∀ z ∈ v.interior, ‖B z‖ ≤ K) →
      ∀ g : v.Domain → ℂ, (∀ p ∈ v.punctures, g p = 0) →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g v.interior → (∃ C, ∀ z, ‖g z‖ ≤ C) →
        ∃! f : v.Domain → ℂ, ((∀ p ∈ v.punctures, f p = 0) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ ∃ C, ∀ z, ‖f z‖ ≤ C) ∧
          surfaceOperator v X (fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)) f = g := by
  obtain ⟨C₁, r₁, hr₁, h1⟩ := exists_norm_le_of_surfaceOperator hX K
  obtain ⟨C, r₂, hr₂, h2⟩ := exists_half_solution hX K
  refine ⟨max r₁ r₂, fun r hr B hB hBK g hg0 hg ⟨G, hG⟩ => ?_⟩
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  set T : v.Domain → ℂ →L[ℝ] ℂ := fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)
  have hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior := hB.add contMDiffOn_const
  have hc := fun z (hz : z ∈ v.interior) => exists_isCoordinate hX hz
  refine existsUnique_of_exists_of_unique ?_
    fun f f' ⟨⟨hf0, hf, F, hF⟩, hfg⟩ ⟨⟨hf0', hf', F', hF'⟩, hfg'⟩ => funext fun z => ?_
  swap
  · by_cases hz : z ∈ v.interior
    · have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((-1 : ℝ) • f') v.interior :=
        (contMDiffOn_const (I' := 𝓘(ℝ))).smul hf'
      have h3 := h1 r hr1 B hBK (f + (-1 : ℝ) • f') (hf.add hs) ⟨F + F', fun z =>
        (norm_add_le _ _).trans (add_le_add (hF z) (by simpa using hF' z))⟩ 0 (fun z _ => ?_) z hz
      · rw [mul_zero] at h3
        have h4 := norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 (hr₁.trans_le hr1))
        simpa [add_neg_eq_zero] using h4
      · rw [surfaceOperator_add (fun z => mdifferentiableAt_of_contMDiffOn hf)
          fun z => mdifferentiableAt_of_contMDiffOn hs,
          surfaceOperator_smul fun z => mdifferentiableAt_of_contMDiffOn hf', hfg, hfg']
        simp
    · rw [hf0 z (not_not.1 hz), hf0' z (not_not.1 hz)]
  -- the errors and the corrections
  choose! R hR0 hR hRG hRT using h2 r ((le_max_right _ _).trans hr) B hBK
  let S : ℕ → v.Domain → ℂ := fun n => Nat.rec g
    (fun n g => g - surfaceOperator v X T (R g (G * (1 / 2) ^ n))) n
  have hS (n : ℕ) : (∀ p ∈ v.punctures, S n p = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (S n) v.interior ∧ ∀ z, ‖S n z‖ ≤ G * (1 / 2) ^ n := by
    induction n with
    | zero => exact ⟨hg0, hg, fun z => by rw [pow_zero, mul_one]; exact hG z⟩
    | succ n ih =>
      obtain ⟨h3, h4, h5⟩ := ih
      refine ⟨fun p hp => ?_,
        h4.sub (contMDiffOn_surfaceOperator hc hT (hR _ h3 h4 _ h5)), fun z => ?_⟩
      · exact (congrArg₂ (· - ·) (h3 p hp) (surfaceOperator_of_mem_punctures hp)).trans (sub_zero 0)
      · rw [pow_succ, ← mul_assoc]
        exact hRT _ h3 h4 _ h5 z
  let f : ℕ → v.Domain → ℂ := fun n => R (S n) (G * (1 / 2) ^ n)
  have hf (n : ℕ) := hR _ (hS n).1 (hS n).2.1 _ (hS n).2.2
  have hfG (n : ℕ) := hRG _ (hS n).1 (hS n).2.1 _ (hS n).2.2
  have hsum (N : ℕ) : surfaceOperator v X T (∑ n ∈ Finset.range N, f n) = g - S N := by
    rw [surfaceOperator_sum _ fun n _ z hz => mdifferentiableAt_of_contMDiffOn (hf n) hz]
    have h3 (n : ℕ) : surfaceOperator v X T (f n) = S n - S (n + 1) :=
      (sub_sub_cancel (S n) (surfaceOperator v X T (f n))).symm
    exact (Finset.sum_congr rfl fun n _ => h3 n).trans (Finset.sum_range_sub' S N)
  have hs : Summable fun n : ℕ => C * (G * (1 / 2) ^ n) :=
    (summable_geometric_two.mul_left G).mul_left C
  have h3 := contMDiffOn_of_tendstoUniformlyOn hc hT (f := fun N => ∑ n ∈ Finset.range N, f n)
    (fun N => contMDiffOn_finsetSum' fun n _ => hf n) (g := fun z => ∑' n, f n z) (h := g) ?_ ?_ hg
  · refine ⟨fun z => ∑' n, f n z, ⟨fun p hp => ?_, h3.1, _, fun z =>
      tsum_of_norm_bounded hs.hasSum fun n => hfG n z⟩, funext fun z => ?_⟩
    · exact (tsum_congr fun n => hR0 _ (hS n).1 (hS n).2.1 _ (hS n).2.2 p hp).trans tsum_zero
    · by_cases hz : z ∈ v.interior
      · exact h3.2 z hz
      · rw [surfaceOperator_of_mem_punctures (not_not.1 hz), hg0 z (not_not.1 hz)]
  · have h4 := tendstoUniformly_tsum_nat hs hfG
    refine h4.tendstoUniformlyOn.congr (Eventually.of_forall fun N z _ => ?_)
    exact (Finset.sum_apply z _ _).symm
  · simp only [hsum]
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h4 : Tendsto (fun n : ℕ => G * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul G
    filter_upwards [h4.eventually_lt_const hε] with N hN z _
    rw [dist_eq_norm, Pi.sub_apply, sub_sub_cancel]
    exact ((hS N).2.2 z).trans_lt hN

end FarFloer.Taubes
