/-
Limits of connections in Sobolev spaces over a closed bifold.
-/
import Canon.Lemmas.InstantonFloer.Webs.CompactParts
import Canon.Lemmas.InstantonFloer.Webs.LocalLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.CauchySections
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.ComponentNorms

/-!
# Limits in `L²_k` over a closed bifold

The Sobolev norms of one-forms over a closed bifold can be taken over the orbifold, with covariant
derivatives, or over the compact parts of the charts, with partial ones.  Over a closed bifold of
dimension three the connections which converge in `L²_k`, for a `k ≥ 3`, form a Cauchy sequence with
their first derivatives.

## Main results

* `FurtherProofs.Orbifold.Official.tendsto_lintegral_orderSize_iff`: the two kinds of norms.
* `FurtherProofs.Orbifold.Official.tendsto_lintegral_gradient_iff`: gradients which tend to zero.
* `FurtherProofs.Orbifold.Official.eventually_orderSize_toForm_le`: Cauchy sequences.
* `FurtherProofs.Orbifold.Official.tendstoUniformlyOn_of_isConnectionLimit`: uniform limits.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis FurtherProofs.Orbifold.OrbifoldSpace
open FarTopology.Excision.ParallelFrame (spinCLM)
open InstantonFloer.Admissible (exists_compactParts)
open FurtherProofs.InstantonKnot.Official (coordinates)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [T2Space M] {S : Set M}

section Forms

variable {n : ℕ} {A : BifoldAtlas n I M S} (g : BifoldMetric A) (hA : ∀ i, Convex ℝ (A.domain i))

/-- Limits of one-forms over the orbifold. -/
private theorem tendsto_toForm {τ : Type*} {l : Filter τ} {b : τ → FrameOneForm A}
    {b' : FrameOneForm A} (h : ∀ i, ∀ x ∈ A.domain i, Tendsto (fun m => b m i x) l (𝓝 (b' i x)))
    (p : Bifold A) : Tendsto (fun m => toForm g hA (b m) p) l (𝓝 (toForm g hA b' p)) := by
  refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp (tendsto_pi_nhds.2 fun j => ?_)
  have h1 (b : FrameOneForm A) := (toForm_over g hA (overForm b) (lift p) j).trans
    (congrArg spinValue (formValue_over (overForm b) (lift p) ((overFrame g hA).frame j (lift p))))
  have h2 (μ : Fin n) := (((continuous_apply μ).tendsto _).comp (h (Over.index (lift p)) _
    (Over.coord_mem (lift p)))).const_smul (coordinates (overAtlas A) (Over.index (lift p)) (lift p)
      ((overFrame g hA).frame j (lift p)) μ)
  exact (((spinCLM.continuous.tendsto _).comp (tendsto_finsetSum _ fun μ _ => h2 μ)).congr
    fun m => (h1 (b m)).symm).trans_eq (congrArg 𝓝 (h1 b').symm)

variable [MeasurableSpace M] [BorelSpace M] (ho : A.IsOriented) {P : BifoldBundle A}
  {D : FrameOneForm A} (hD : P.IsConnection D)

/-- **One-forms which tend to zero in `L²_k`** over a closed bifold and over its charts. -/
theorem tendsto_lintegral_orderSize_iff {τ : Type*} {l : Filter τ} {b : τ → FrameOneForm A}
    (hb : ∀ m, P.IsOneForm (b m)) (k : ℕ) :
    Tendsto (fun m =>
      ∫⁻ p, (quaternionBundle g ho hA hD).forms.orderSize k (toForm g hA (b m)) p ^ 2
        ∂(metricFrame g ho hA).volume) l (𝓝 0) ↔ ∀ i C, IsCompact C → C ⊆ A.domain i → ∀ j ≤ k,
      Tendsto (fun m => eLpNorm (iteratedFDeriv ℝ j (b m i)) 2 (volume.restrict C)) l (𝓝 0) := by
  have hs (b : {b : FrameOneForm A // P.IsOneForm b}) := isSmooth_toForm g ho hA hD b.2
  have hr (i) (x) (hx : x ∈ A.domain i) := isReadAt_toForm g ho hA hD hx
  refine ⟨fun h i C hC hCi => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := MetricBundle.exists_lintegral_components_le (μ := volume) hC
      (fun x hx => hr i x (hCi hx)) hs k
    refine tendsto_sum_lintegral_iff.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.Tendsto.const_mul (a := c) h (.inr ENNReal.coe_ne_top)).trans_eq (by simp))
        (fun _ => zero_le) fun m => ?_)
    refine le_trans (Finset.sum_le_sum fun j _ => lintegral_mono_set (subset_inter subset_rfl
      fun _ _ => mem_univ _)) ((hc ⟨b m, hb m⟩ univ .univ).trans_eq ?_)
    rw [setLIntegral_univ]
  · obtain ⟨t, K, hK, hKt⟩ := exists_compactParts A
    choose K' hK' hK'c c hc using fun i => MetricBundle.exists_lintegral_orderSize_le (μ := volume)
      (A.isOpen_domain i) (hK i).1 (hK i).2 (hr i) hs k
    have h1 := tendsto_finsetSum t fun i _ => ENNReal.Tendsto.const_mul (a := c i)
      (tendsto_sum_lintegral_iff.2 (h i _ (hK'c i) (hK' i))) (.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.trans_eq (by simp))
      (fun _ => zero_le) fun m => ?_
    have h2 : (univ : Set (Bifold A)) ⊆ ⋃ i : t, (fun x => (A.chart i x : Bifold A)) '' K i :=
      fun p _ => by
        obtain ⟨i, hi, x, hx, e⟩ := hKt p
        exact mem_iUnion.2 ⟨⟨i, hi⟩, x, hx, e⟩
    beta_reduce
    rw [← setLIntegral_univ, ← Finset.sum_coe_sort]
    refine ((lintegral_mono_set h2).trans (lintegral_iUnion_le _ _)).trans
      ((tsum_fintype _).trans_le (Finset.sum_le_sum fun i _ => ?_))
    refine (lintegral_mono_set (subset_inter subset_rfl fun _ _ => mem_univ _)).trans
      ((hc i ⟨b m, hb m⟩ univ .univ).trans (mul_le_mul_right (Finset.sum_le_sum fun j _ =>
        lintegral_mono_set inter_subset_left) _))

end Forms

variable [MeasurableSpace M] [BorelSpace M] {A : BifoldAtlas 3 I M S} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B D : FrameOneForm A}
  (hD : P.IsConnection D) {β : ℕ → FrameOneForm A}

/-- **Gradients which tend to zero** over the orbifold and in the charts. -/
theorem tendsto_lintegral_gradient_iff [IsManifold I ∞ M] {U w : Set M}
    {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (S ∪ w))}
    {V : SliceTerm (quaternionBundle g ho hA hD)} (hV : IsTermOf g ho hA π L hD V)
    (hβ : ∀ m, P.IsConnection (β m)) : Tendsto (fun m =>
    ∫⁻ p, ‖V.gradient (toForm g hA (β m - D)) p‖ₑ ^ 2 ∂(metricFrame g ho hA).volume) atTop (𝓝 0) ↔
      ∀ i C, IsCompact C → C ⊆ A.domain i → Tendsto (fun m =>
        eLpNorm (vectorField g π L (β m) i) 2 (volume.restrict C)) atTop (𝓝 0) := by
  have h1 (m : ℕ) := isOneForm_vectorField g ho hA π L (hβ m)
  have h2 (m : ℕ) : V.gradient (toForm g hA (β m - D)) = toForm g hA
      fun i => (A.domain i).indicator (vectorField g π L (β m) i) := by
    rw [toForm_indicator]
    funext p
    ext1 i
    exact (SliceTerm.gradient_apply ..).trans (toForm_vectorField g ho hA hD hV (hβ m) i p).symm
  have h3 := tendsto_lintegral_orderSize_iff g hA ho hD h1 0 (l := atTop)
  simp only [MetricBundle.orderSize_zero, ← h2, Nat.le_zero, forall_eq] at h3
  refine h3.trans (forall₄_congr fun i C hC hCi => tendsto_congr fun m =>
    eLpNorm_congr_norm_ae ((ae_restrict_mem hC.measurableSet).mono fun x hx => ?_))
  rw [norm_iteratedFDeriv_zero, indicator_of_mem (hCi hx)]

variable {k : ℕ} (hk : 3 ≤ k) (h : P.IsConnectionLimit k β B)
include hk h

/-- Connections which converge in `L²_k` form a Cauchy sequence with their first derivatives. -/
theorem eventually_orderSize_toForm_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ × ℕ in atTop, ∀ x,
    (quaternionBundle g ho hA hD).forms.orderSize 1 (toForm g hA (β p.1 - D) -
      toForm g hA (β p.2 - D)) x ≤ ENNReal.ofReal ε := by
  have hb (p : ℕ × ℕ) := isOneForm_sub (h.isConnection p.1) (h.isConnection p.2)
  have h1 (p : ℕ × ℕ) : toForm g hA (β p.1 - D) - toForm g hA (β p.2 - D) =
      toForm g hA (β p.1 - β p.2) := by rw [← toForm_sub, sub_sub_sub_cancel_right]
  simp only [h1]
  exact MetricBundle.eventually_orderSize_le (F := (quaternionBundle g ho hA hD).forms) (m := 1)
    (k := 2) (fun p => isSmooth_toForm g ho hA hD (hb p)) (by simp)
      ((tendsto_lintegral_orderSize_iff g hA ho hD hb 3).2 fun i C hC hCi j hj =>
        (h.isLocalLimit i).tendsto_sub hC hCi j (hj.trans hk)) hε

include ho hD in
/-- Connections which converge in `L²_k` converge uniformly. -/
theorem eventually_norm_toForm_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop, ∀ x,
    ‖toForm g hA (β m - D) x - toForm g hA (B - D) x‖ ≤ ε := by
  obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atTop.1 (eventually_orderSize_toForm_le g ho hA hD hk h hε)
  filter_upwards [eventually_ge_atTop N] with m hm x
  refine le_of_tendsto ((tendsto_toForm g hA (fun i y hy =>
    ((h.isLocalLimit i).tendsto_apply hy).sub_const (D i y)) x).const_sub _).norm ?_
  filter_upwards [eventually_ge_atTop N'] with l hl
  have h1 := (MetricBundle.enorm_le_orderSize _ 1 _ x).trans (hN (m, l) ⟨hm, hl⟩ x)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h1

include g ho hA in
/-- **Connections which converge in `L²_k` converge uniformly** on the compact parts of charts. -/
theorem tendstoUniformlyOn_of_isConnectionLimit {i : A.Index} {K : Set (Coord 3)}
    (hK : K ⊆ A.domain i) (hKc : IsCompact K) :
    TendstoUniformlyOn (fun m => β m i) (B i) atTop K := by
  have hD := h.isConnection 0
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1
    (Metric.tendstoLocallyUniformlyOn_iff.2 fun a ha z hz => ?_)
  obtain ⟨C, hC⟩ := (isReadAt_toForm g ho hA hD (hK hz)).exists_enorm_iteratedFDeriv_le
    (fun b => isSmooth_toForm g ho hA hD b.2) 0
  obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atTop.1 (eventually_orderSize_toForm_le g ho hA hD hk h
    (ε := a / (C + 1) / 2) (by positivity))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem hC ((A.isOpen_domain i).mem_nhds (hK hz))),
    (eventually_ge_atTop N).mono fun m hm y hy => ?_⟩
  have h1 : dist (B i y) (β m i y) ≤ C * (a / (C + 1) / 2) := by
    refine le_of_tendsto (((h.isLocalLimit i).tendsto_apply hy.2).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop N'] with l hl
    have h1 := hy.1 ⟨β m - β l, isOneForm_sub (h.isConnection m) (h.isConnection l)⟩ 0 le_rfl
    set x : Bifold A := A.chart i y
    have h2 := (MetricBundle.enorm_le_orderSize _ 1 _ x).trans (hN (m, l) ⟨hm, hl⟩ x)
    rw [← toForm_sub, sub_sub_sub_cancel_right] at h2
    rw [MetricBundle.orderSize_zero, ← ofReal_norm, norm_iteratedFDeriv_zero] at h1
    have h3 := h1.trans (mul_le_mul_right h2 C)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rwa [dist_comm, dist_eq_norm]
  refine h1.trans_lt ?_
  rw [div_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [C.coe_nonneg]

end FurtherProofs.Orbifold.Official
