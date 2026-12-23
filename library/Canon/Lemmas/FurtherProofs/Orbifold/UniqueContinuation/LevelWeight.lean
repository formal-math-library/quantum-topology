/-
The weighted estimate for operators of Dirac type near the levels of a function on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.LevelWeight
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.ProductTime

/-!
# The weighted estimate near levels

Let `t` be a function without critical points on an open set of a Riemannian orbifold.  Operators of
Dirac type are bounded below for the weights `exp (l / 2 * (t - b) ^ 2)`, by large multiples of `l`,
on sections with support in a given compact set and near the level `b`.  This holds on the manifold
over the orbifold, where a section is cut off by a smooth function.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_integral_weight_le`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol contDiff_neckWeight neckWeight)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} [I.Boundaryless]

/-- The derivatives of a function along the frame of the manifold. -/
theorem IsDiffFunctionAt.frameDeriv_proj {t : X → ℝ} {y : Cover I X}
    (ht : IsDiffFunctionAt I t (proj y)) (i : Fin n) :
    frameDeriv T.cover.frame i (t ∘ proj) y = T.frameDeriv i t (proj y) := by
  have h := MetricBundle.IsDiffAt.deriv_proj (F := MetricBundle.trivial T ℝ) (f := t) ht i
  rwa [MetricBundle.deriv_trivial, MetricBundle.trivial_cover,
    InstantonKnot.MetricBundle.deriv_trivial] at h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

omit [I.Boundaryless] in
/-- Integrals over a compact set of the manifold. -/
private theorem integral_comp_proj_le {K : Set X} {L : Set (Cover I X)} {C : ℝ≥0}
    (h : (T.cover.volume.restrict L).map proj ≤ (C : ℝ≥0∞) • T.volume.restrict K) {g : X → ℝ}
    (hg : Integrable g T.volume) (h0 : 0 ≤ g) :
    ∫ y in L, g (proj y) ∂T.cover.volume ≤ C * ∫ x, g x ∂T.volume := by
  have h1 : Integrable g ((C : ℝ≥0∞) • T.volume.restrict K) :=
    hg.restrict.smul_measure ENNReal.coe_ne_top
  rw [← integral_map continuous_proj.measurable.aemeasurable (h1.1.mono_measure h)]
  refine (integral_mono_measure h (.of_forall h0) h1).trans ?_
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_measure Measure.restrict_le_self (.of_forall h0) hg) C.2

/-- Integrals over a compact set of the orbifold. -/
private theorem integral_le_comp_proj {K : Set X} {L : Set (Cover I X)}
    (h : T.volume.restrict K ≤ (T.cover.volume.restrict L).map proj) {g : X → ℝ}
    (hg : AEStronglyMeasurable g T.volume) (hgL : IntegrableOn (g ∘ proj) L T.cover.volume)
    (h0 : 0 ≤ g) (hgK : ∀ x ∉ K, g x = 0) :
    ∫ x, g x ∂T.volume ≤ ∫ y in L, g (proj y) ∂T.cover.volume := by
  have h1 : AEStronglyMeasurable g ((T.cover.volume.restrict L).map proj) := hg.mono_ac
    ((Measure.restrict_le_self.absolutelyContinuous.map continuous_proj.measurable).trans
      T.quasiMeasurePreserving_proj.absolutelyContinuous)
  have h2 := continuous_proj.measurable.aemeasurable (μ := T.cover.volume.restrict L)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgK, ← integral_map h2 h1]
  exact integral_mono_measure h (.of_forall h0) ((integrable_map_measure h1 h2).2 hgL)

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {v : X → V}
  [T2Space X] {N : Set X} {t : X → ℝ}

/-- Products of smooth sections and weights are square integrable. -/
private theorem memLp_weight (hN : IsOpen N)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ (t ∘ (proj : Cover I X → X)) (proj ⁻¹' N)) (hv : F.IsSmooth v)
    (hc : HasCompactSupport v) (hvN : tsupport v ⊆ N) (l b : ℝ) :
    MemLp (fun x => neckWeight l b (t x) • v x) 2 T.volume := by
  have h0 (x : X) (hx : x ∉ tsupport v) : neckWeight l b (t x) • v x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have h1 : F.IsSmooth fun x => neckWeight l b (t x) • v x :=
    InstantonKnot.MetricBundle.isSmooth_of_isClosed ((isClosed_tsupport v).preimage continuous_proj)
      (fun y hy => (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hv y).smul
        ((contDiff_neckWeight l b).contMDiff.contMDiffAt.comp y
          (ht.contMDiffAt ((hN.preimage continuous_proj).mem_nhds (hvN hy)))))
      fun y hy => h0 _ hy
  exact h1.memLp 2 (.intro hc h0)

/-- **The weighted estimate near levels.** -/
theorem exists_integral_weight_le [NeZero n] (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hN : IsOpen N) (ht : ContMDiffOn I 𝓘(ℝ) ∞ (t ∘ (proj : Cover I X → X)) (proj ⁻¹' N))
    (hdt : ∀ x ∈ N, ∃ i, T.frameDeriv i t x ≠ 0) {K : Set X} (hK : IsCompact K) (hKN : K ⊆ N) :
    ∃ η > 0, ∃ C c : ℝ, 0 ≤ C ∧ ∀ v, F.IsSmooth v → tsupport v ⊆ K → ∀ l ≥ c, ∀ b,
      (∀ y ∈ tsupport v, |t y - b| ≤ η) →
        (l - c) * ∫ y, ‖neckWeight l b (t y) • v y‖ ^ 2 ∂T.volume ≤
          C * ∫ y, ‖neckWeight l b (t y) • ∑ i, γ i (F.deriv i v y)‖ ^ 2 ∂T.volume := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have := Manifold.locallyCompact_of_finiteDimensional (M := Cover I X) I
  obtain ⟨K', hK', hKK, hKN'⟩ := exists_compact_between hK hN hKN
  obtain ⟨L, L', hL, hL', hLL, hLK, -, hm, C₁, hC₁, hm'⟩ := T.exists_compact_pair hK hKK
  have hN' : IsOpen (proj ⁻¹' N : Set (Cover I X)) := hN.preimage continuous_proj
  obtain ⟨η, hη, C, c, hC, hE⟩ := InstantonKnot.MetricBundle.exists_integral_weight_le
    (t := t ∘ proj) hF hγ hN' ht (fun y hy => by
      obtain ⟨i, hi⟩ := hdt _ hy
      refine ⟨i, ?_⟩
      rw [IsDiffFunctionAt.frameDeriv_proj]
      · exact hi
      · refine (ht.contMDiffAt (hN'.mem_nhds ?_)).of_le (by simp)
        rwa [mem_preimage, proj_lift]) hL' fun y hy => hKN' (hLK hy)
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hL.isClosed hLL
  have hχL : tsupport χ ⊆ L' := closure_minimal (Function.support_subset_iff'.2 hχ0) hL'.isClosed
  obtain ⟨G, hG⟩ := (InstantonKnot.MetricBundle.isBoundedCutoff_of_hasCompactSupport T.cover
    χ.contMDiff (hL'.of_isClosed_subset (isClosed_tsupport _) hχL)).exists_bound
  refine ⟨η, hη, 2 * C * C₁, c + 2 * C * (n * G) ^ 2 * C₁, by positivity,
    fun v hv hvK l hl b hb => ?_⟩
  have hc1 : 0 ≤ 2 * C * (n * G) ^ 2 * C₁ := by positivity
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have h0 (x : X) (hx : x ∉ tsupport v) : ∑ i, γ i (F.deriv i v x) = 0 := by
    simp [deriv_eq_zero_of_notMem_tsupport _ hx]
  have hDv : F'.IsSmooth fun x => ∑ i, γ i (F.deriv i v x) := by
    simpa [gradient_apply] using (isParallelSymbol_iff.1 hF).isSmooth (isSmooth_gradient hv)
  -- the section on the orbifold and on the manifold
  have m1 := memLp_weight hN ht hv hvc (hvK.trans hKN) l b
  have m2 := memLp_weight hN ht hDv (.intro hvc h0) ((closure_minimal
    (Function.support_subset_iff'.2 h0) (isClosed_tsupport v)).trans (hvK.trans hKN)) l b
  have i1 := m1.integrable_norm_pow two_ne_zero
  have i2 := m2.integrable_norm_pow two_ne_zero
  have m3 := MetricFrame.memLp_comp_proj hC₁ hm' one_le_two (m1.restrict K')
  have m4 := MetricFrame.memLp_comp_proj hC₁ hm' one_le_two (m2.restrict K')
  set g₁ : X → ℝ := fun x => ‖neckWeight l b (t x) • v x‖ ^ 2
  set g₂ : X → ℝ := fun x => ‖neckWeight l b (t x) • ∑ i, γ i (F.deriv i v x)‖ ^ 2
  have j1 : IntegrableOn (fun y => g₁ (proj y)) L' T.cover.volume :=
    m3.integrable_norm_pow two_ne_zero
  have j2 : IntegrableOn (fun y => g₂ (proj y)) L' T.cover.volume :=
    m4.integrable_norm_pow two_ne_zero
  set u : Cover I X → V := fun y => χ y • v (proj y)
  have hu : F.cover.IsSmooth u := InstantonKnot.MetricBundle.IsSmooth.smul χ.contMDiff hv
  have e1 := hE u hu ((tsupport_smul_subset_left _ _).trans hχL) l (by linarith) b fun y hy =>
    hb _ (tsupport_comp_subset_preimage v continuous_proj (tsupport_smul_subset_right _ _ hy))
  -- the two sides
  have k1 : Integrable (fun y => ‖neckWeight l b ((t ∘ proj) y) • u y‖ ^ 2) T.cover.volume := by
    have h1 (y : Cover I X) : neckWeight l b ((t ∘ proj) y) • u y =
        χ y • neckWeight l b (t (proj y)) • v (proj y) := smul_comm _ _ _
    simp only [h1]
    refine (integrableOn_iff_integrable_of_support_subset (s := L') fun y hy => ?_).1
      (Integrable.mono' j1 ((χ.contMDiff.continuous.aestronglyMeasurable.smul m3.1).norm.pow 2)
        (.of_forall fun y => ?_))
    · by_contra h
      simp [hχ0 y h] at hy
    · rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow]
      refine mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) ?_)
      rw [Real.norm_of_nonneg (hχ y).1]
      exact (hχ y).2
  have e2 : ∫ x, g₁ x ∂T.volume ≤
      ∫ y, ‖neckWeight l b ((t ∘ proj) y) • u y‖ ^ 2 ∂T.cover.volume := by
    refine (integral_le_comp_proj hm i1.1 (IntegrableOn.mono_set j1 (hLL.trans interior_subset))
      (fun x => by positivity) fun x hx => ?_).trans ?_
    · simp [g₁, image_eq_zero_of_notMem_tsupport fun h => hx (hvK h)]
    · refine (setIntegral_congr_fun hL.measurableSet fun y hy => ?_).trans_le
        (setIntegral_le_integral k1 (.of_forall fun y => by positivity))
      simp [g₁, u, hχ1.self_of_nhdsSet y hy]
  have e3 : ∫ y, ‖neckWeight l b ((t ∘ proj) y) • ∑ i, γ i (F.cover.deriv i u y)‖ ^ 2
      ∂T.cover.volume ≤ 2 * ∫ y in L', g₂ (proj y) ∂T.cover.volume +
        2 * (n * G) ^ 2 * ∫ y in L', g₁ (proj y) ∂T.cover.volume := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (j2.const_mul 2) (j1.const_mul _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L') fun y hy => by
        simp [InstantonKnot.MetricBundle.deriv_eq_zero_of_notMem_tsupport (F := F.cover) (f := u) _
          fun h => hy (hχL (tsupport_smul_subset_left _ _ h))]]
    refine integral_mono_of_nonneg (.of_forall fun y => by positivity)
      ((j2.const_mul 2).add (j1.const_mul _)) (.of_forall fun y => ?_)
    have h1 : ‖∑ i, γ i (F.cover.deriv i u y)‖ ≤
        ‖∑ i, γ i (F.deriv i v (proj y))‖ + n * G * ‖v (proj y)‖ := by
      have h2 (i : Fin n) : F.cover.deriv i u y =
          frameDeriv T.cover.frame i χ y • v (proj y) + χ y • F.deriv i v (proj y) := by
        rw [show F.deriv i v (proj y) = F.cover.deriv i (v ∘ proj) y from
          congrFun (hv.deriv_comp_proj i) y]
        exact InstantonKnot.MetricBundle.deriv_smul (χ.contMDiff.mdifferentiableAt (by simp))
          (InstantonKnot.MetricBundle.IsSmooth.isDiffAt hv y)
      simp only [h2, map_add, Finset.sum_add_distrib]
      rw [add_comm]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [map_smul, ← Finset.smul_sum]
        rw [norm_smul, Real.norm_of_nonneg (hχ y).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ y).2
      · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (G * ‖v (proj y)‖)
          fun i _ => ?_).trans_eq (by simp; ring))
        rw [hγ.norm_map, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hG y).2 i) (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      add_sq_le) (sq_nonneg (neckWeight l b (t (proj y))))
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, g₁, g₂, Function.comp_apply] at h2 ⊢
    linarith
  have e4 := integral_comp_proj_le hm' i1 fun x => by positivity
  have e5 := integral_comp_proj_le hm' i2 fun x => by positivity
  have e6 := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ l - c)
  have e7 := mul_le_mul_of_nonneg_left (e3.trans (add_le_add
    (mul_le_mul_of_nonneg_left e5 zero_le_two) (mul_le_mul_of_nonneg_left e4 (by positivity)))) hC
  linarith

end MetricBundle

end FurtherProofs.Orbifold
