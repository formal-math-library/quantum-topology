/-
Cauchy sequences of smooth sections over the cylinder have limits.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ChartNorms
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.SquareIntegrable
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Completeness of the weighted Sobolev spaces

A sequence of smooth sections over the cylinder that is a Cauchy sequence in the norm of one finite
cover of the bifold tends to a section, after the choice of a subsequence.  So operators of first
order that are bounded for these norms act from `exp (-ε t) L²₁` to `exp (-ε t) L²`.

## Main results

* `InstantonFloer.Admissible.exists_tendsToIn_of_cauchy`: the limits.
* `InstantonFloer.Admissible.exists_isImage`: the operators.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ} {k : ℕ} {φ : ℕ → ℝ → FramePair A}

/-- A sequence of continuous functions whose square distances decay like powers converges almost
everywhere. -/
private theorem ae_exists_tendsto {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {C : Set (ℝ × Coord 3)} (hC : MeasurableSet C) {f : ℕ → ℝ × Coord 3 → F}
    (hf : ∀ n, ContinuousOn (f n) C) {c : ENNReal} (hc : c ≠ ⊤)
    (h : ∀ N n m, N ≤ n → N ≤ m → ∫⁻ p in C, ‖f n p - f m p‖ₑ ^ 2 ≤ (c * 2⁻¹ ^ N) ^ 2) :
    ∀ᵐ p ∂volume.restrict C, ∃ l, Tendsto (fun n => f n p) atTop (𝓝 l) := by
  refine Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hf n).aestronglyMeasurable hC) one_le_two
    (B := fun N => (c + 1) * 2⁻¹ ^ N) ?_ fun N n m hn hm => ?_
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (by finiteness) (by simp)
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    have h1 := ENNReal.rpow_le_rpow (h N n m hn hm) (z := ((2 : ℕ) : ℝ)⁻¹) (by positivity)
    rw [ENNReal.pow_rpow_inv_natCast two_ne_zero] at h1
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_mul_left (by simp) (by finiteness)
      (ENNReal.lt_add_right hc one_ne_zero))
    simpa using h1

variable [T2Space M]

/-- The values in the charts converge almost everywhere if the distances decay like powers. -/
private theorem ae_exists_tendsto_valueAt {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) (hφ : ∀ n, φ n ∈ testSections P)
    (h : ∀ N, ∀ n ≥ N, ∀ m ≥ N, totalNormSq K ε k (φ n - φ m) ≤ (2⁻¹ ^ N) ^ 2) (i : A.Index) :
    ∀ᵐ p, ∃ l, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 l) := by
  refine measure_null_of_locally_null _ fun p hp => ?_
  have hpi : p.2 ∈ A.domain i := by
    by_contra hpi
    refine hp ⟨0, tendsto_const_nhds.congr fun n => ?_⟩
    exact (Prod.ext (((hφ n).1 p.1).1.2.1 i p.2 hpi) (((hφ n).1 p.1).2.2.1 i p.2 hpi)).symm
  obtain ⟨r, hr, hri⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((A.isOpen_domain i).mem_nhds hpi)
  have hC := isCompact_closedBall p.2 r
  obtain ⟨c, hc, hcK⟩ := exists_normSq_le_sum P (s := K.1) hK.1 hC hri ε k
  have h2 : MeasurableSet ((univ : Set ℝ) ×ˢ Metric.closedBall p.2 r) :=
    MeasurableSet.univ.prod hC.measurableSet
  have h3 := ae_exists_tendsto h2 (c := c + 1)
    (f := fun n q => Real.exp (ε * q.1) • valueAt (φ n) i q) (fun n =>
      (contDiffOn_weighted ((hφ n).2.1 i)).continuousOn.mono (prod_mono_right hri))
    (by finiteness) fun N n m hn hm => ?_
  · refine ⟨_, inter_mem_nhdsWithin _ (prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds p.2 hr)),
      measure_mono_null (fun q hq => ?_) (ae_iff.1 ((ae_restrict_iff' h2).1 h3))⟩
    refine fun h => hq.1 ?_
    obtain ⟨l, hl⟩ := h hq.2
    refine ⟨_, (hl.const_smul (Real.exp (ε * q.1))⁻¹).congr fun n => ?_⟩
    exact inv_smul_smul₀ (Real.exp_pos _).ne' _
  · have h4 : φ n - φ m ∈ testSections P := (testSubmodule P).sub_mem (hφ n) (hφ m)
    have h5 : ∫⁻ q in univ ×ˢ Metric.closedBall p.2 r, ‖Real.exp (ε * q.1) • valueAt (φ n) i q -
        Real.exp (ε * q.1) • valueAt (φ m) i q‖ₑ ^ 2 ≤
          normSq ε k i (Metric.closedBall p.2 r) (φ n - φ m) := by
      refine le_trans (le_of_eq (lintegral_congr fun q => ?_))
        (lintegral_iteratedFDeriv_le_normSq ε (Nat.zero_le k) i _ _)
      rw [enorm_iteratedFDeriv_zero, ← smul_sub]
      rfl
    have h6 := hcK _ h4.1 h4.2.1 fun t x _ hx => absurd (by
      obtain ⟨l, hl, y, hy, e⟩ := hK.2 (A.chart i x)
      exact mem_iUnion₂.2 ⟨l, hl, y, hy, e⟩) hx
    refine h5.trans (h6.trans ?_)
    rw [mul_pow]
    exact mul_le_mul' (le_self_add.trans (le_self_pow le_add_self two_ne_zero)) (h N n hn m hm)

/-- **Cauchy sequences of smooth sections** in the norm of one cover tend to a section, after the
choice of a subsequence. -/
theorem exists_tendsToIn_of_cauchy {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) (hφ : ∀ n, φ n ∈ testSections P)
    (h : Tendsto (fun n : ℕ × ℕ => totalNormSq K ε k (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    ∃ (ns : ℕ → ℕ) (v : ℝ → FramePair A), StrictMono ns ∧ TendsToIn ε k (fun n => φ (ns n)) v := by
  classical
  have h1 (N : ℕ) : ∀ᶠ a in atTop, ∀ n ≥ a, ∀ m ≥ a,
      totalNormSq K ε k (φ n - φ m) ≤ (2⁻¹ ^ N : ENNReal) ^ 2 := by
    obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 (h.eventually_le_const
      (u := (2⁻¹ ^ N : ENNReal) ^ 2) (by simp [pos_iff_ne_zero]))
    filter_upwards [eventually_ge_atTop (max a b)] with r hr n hn m hm
    exact hab (n, m) ⟨(le_max_left _ _).trans (hr.trans hn), (le_max_right _ _).trans (hr.trans hm)⟩
  obtain ⟨ns, hns, hN⟩ := extraction_forall_of_eventually h1
  have key := ae_exists_tendsto_valueAt hK (fun n => hφ (ns n)) fun N n hn m hm =>
    hN N _ (hns.monotone hn) _ (hns.monotone hm)
  have h2 : Tendsto (Prod.map ns ns) atTop atTop := hns.tendsto_atTop.prod_atTop hns.tendsto_atTop
  have h3 := h.comp h2
  let L (i : A.Index) (p : ℝ × Coord 3) : End3 × (Fin 3 → End3) :=
    if h : ∃ l, Tendsto (fun n => valueAt (φ (ns n)) i p) atTop (𝓝 l) then h.choose else 0
  refine ⟨ns, fun t => (fun i x => (L i (t, x)).1, fun i x => (L i (t, x)).2), hns,
    (tendsToIn_iff_of_mem hK fun n => hφ (ns n)).2 ⟨fun i => ?_, h3⟩⟩
  filter_upwards [key i] with p hp
  have e : L i p = hp.choose := dif_pos hp
  have hl := hp.choose_spec
  rwa [← e] at hl

/-- **Operators of first order** that are bounded on the smooth sections act from `exp (-ε t) L²₁`
to `exp (-ε t) L²`. -/
theorem exists_isImage {K : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A)
    {D : (ℝ → FramePair A) → ℝ → FramePair A} (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hs : ∀ φ ∈ testSections P, ∀ ψ ∈ testSections P, D (φ - ψ) = D φ - D ψ) {c : ENNReal}
    (hc : c ≠ ⊤) (hb : ∀ φ ∈ testSections P, totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ)
    {u : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) :
    ∃ w ∈ sobolevSpace P ε 0, IsImage P ε D u w := by
  obtain ⟨v, φ, hv, hφ, h⟩ := hu
  have h0 := ENNReal.Tendsto.const_mul (h.2.2 K hK) (.inr hc)
  rw [mul_zero] at h0
  have h1 : Tendsto (fun n : ℕ × ℕ => totalNormSq K ε 0 (D (φ n.1) - D (φ n.2))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun n => ?_
    rw [← hs _ (hφ n.1) _ (hφ n.2)]
    exact hb _ ((testSubmodule P).sub_mem (hφ n.1) (hφ n.2))
  obtain ⟨ns, v', hns, h'⟩ := exists_tendsToIn_of_cauchy hK (fun n => hD _ (hφ n)) h1
  have h2 : Tendsto (Prod.map ns ns) atTop atTop := hns.tendsto_atTop.prod_atTop hns.tendsto_atTop
  have h3 := (h.2.2 K hK).comp h2
  refine ⟨Submodule.Quotient.mk v', ⟨v', _, rfl, fun n => hD _ (hφ (ns n)), h'⟩, v, v',
    fun n => φ (ns n), hv, rfl, fun n => hφ (ns n),
    (tendsToIn_iff_of_mem hK fun n => hφ (ns n)).2 ⟨fun i => ?_, h3⟩, h'⟩
  filter_upwards [h.1 i] with p hp using hp.comp hns.tendsto_atTop

end InstantonFloer.Admissible
