/-
Regularity of solutions over closed three-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ClosedBound
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.ClosedLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet

/-!
# Regularity over closed three-orbifolds

Let `w = (f, a)` be a limit of pairs over a closed three-orbifold which solves an equation
`D w + q w w = κ`, with `D w = (div a, curl a - grad f)`, a quadratic term `q` and a right side `κ`
that has as many derivatives as `w`.  Then `w` is smooth.  For this, pairs are read as one-forms on
the cylinder.

## Main results

* `FurtherProofs.Orbifold.convergesLocally_comp_snd`: convergence of functions which do not
  depend on the time.
* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_of_hessianSymbol`: limits are smooth.
* `FurtherProofs.Orbifold.MetricBundle.eventually_norm_sub_le`: uniform convergence.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (ConvergesLocally)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ae_eq_of_convergesInMean consForm hessianMap_hessianMap)
open FurtherProofs.InstantonKnot (hessianSymbol inner_hessianMap isDiracSymbol_of_skew)
open FurtherProofs.InstantonKnot (isDiracSymbol_valueSymbol symbolMap symbolMap_apply)
open FurtherProofs.InstantonKnot (valueSymbol valueSymbol_succ)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N]

omit [T2Space N] [CompactSpace N] in
/-- Functions which do not depend on the time converge on compact sets. -/
theorem convergesLocally_comp_snd {n : ℕ} (T : MetricFrame I N n) {V : Type*}
    [NormedAddCommGroup V] {u : ℕ → N → V} {f : N → V} (h : ConvergesInMean 2 T.volume u f) :
    ConvergesLocally 2 T.cylinder.volume (fun k p => u k p.2) fun p => f p.2 := fun K hK => by
  have := OrbifoldSpace.secondCountableTopology_quotient I N
  set ν := (volume : Measure ℝ).restrict (Prod.fst '' K)
  have hν : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hK.image continuous_fst).measure_lt_top⟩
  have h1 : T.cylinder.volume.restrict K ≤ ν.prod T.volume := by
    rw [T.volume_cylinder, ← Measure.restrict_univ (μ := T.volume), Measure.prod_restrict,
      Measure.restrict_univ]
    have h2 : K ⊆ (Prod.fst '' K) ×ˢ univ := fun p hp => ⟨mem_image_of_mem _ hp, mem_univ _⟩
    exact Measure.restrict_mono h2 le_rfl
  refine ⟨fun k => ((h.1 k).comp_snd ν).mono_measure h1, (h.2.1.comp_snd ν).mono_measure h1, ?_⟩
  have h2 : Tendsto (fun k => (ν univ) ^ (1 / (2 : ℝ≥0∞)).toReal •
      eLpNorm (u k - f) 2 T.volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h.2.2 (Or.inr (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun k => (eLpNorm_mono_measure _ h1).trans_eq ?_
  have h3 : AEStronglyMeasurable (u k - f) (Measure.map Prod.snd (ν.prod T.volume)) := by
    rw [Measure.map_snd_prod]
    exact (((h.1 k).sub h.2.1).1).smul_measure _
  rw [← eLpNorm_smul_measure_of_ne_top (by simp), ← Measure.map_snd_prod,
    eLpNorm_map_measure h3 measurable_snd.aemeasurable]
  rfl

omit [CompactSpace N] in
/-- Limits of pairs over the slices are limits of forms on the cylinder. -/
private theorem isLocalJet_consForm {n : ℕ} {T : MetricFrame I N n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {w : ℕ → N → WithLp 2 (V × PiLp 2 fun _ : Fin n => V)}
    {f : N → WithLp 2 (V × PiLp 2 fun _ : Fin n => V)}
    {a : N → PiLp 2 fun _ : Fin n => WithLp 2 (V × PiLp 2 fun _ : Fin n => V)}
    (hw : ∀ k, (F.prod F.forms).IsSmooth (w k)) (hf : ConvergesInMean 2 T.volume w f)
    (ha : ConvergesInMean 2 T.volume (fun k => (F.prod F.forms).gradient (w k)) a) :
    F.cylinder.forms.IsLocalJet (fun p => consForm n V (f p.2)) fun p =>
      WithLp.toLp 2 (Fin.cons 0 fun i => consForm n V (a p.2 i)) := by
  have := OrbifoldSpace.secondCountableTopology_quotient I N
  let L : WithLp 2 (V × PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin (n + 1) => V :=
    (consForm n V).toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ConvergesInMean 2 T.volume (fun k x => consForm n V (w k x))
      fun x => consForm n V (f x) := hf.clm L
  have h2 (i : Fin n) : ConvergesInMean 2 T.volume
      (fun k x => consForm n V ((F.prod F.forms).deriv i (w k) x)) fun x => consForm n V (a x i) :=
    ha.clm (L ∘L PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => _) i)
  refine .of_convergesLocally (fun k => (MetricBundle.isSmooth_consForm (hw k)).isLocalJet)
    (convergesLocally_comp_snd T h1) fun i K hK => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · have h3 : ConvergesInMean 2 (T.cylinder.volume.restrict K)
      (fun _ _ => (0 : PiLp 2 fun _ : Fin (n + 1) => V)) fun _ => 0 := .const MemLp.zero'
    refine h3.congr (fun k => ae_of_all _ fun p => ?_) (ae_eq_refl _)
    exact (MetricBundle.deriv_consForm_zero (hw k) p).symm
  · refine (convergesLocally_comp_snd T (h2 i) K hK).congr (fun k => ae_of_all _ fun p => ?_)
      (ae_eq_refl _)
    exact (MetricBundle.deriv_consForm_succ (hw k) p i).symm

/-- **Regularity of solutions over closed three-orbifolds.** -/
theorem MetricBundle.exists_isSmooth_of_hessianSymbol [Nonempty N] {T : MetricFrame I N 3}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V}
    {w : ℕ → N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)}
    {f g : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)}
    (hw : ∀ k, (F.prod F.forms).IsSmooth (w k)) (hf : ConvergesInMean 2 T.volume w f)
    (hg : ConvergesInMean 2 T.volume (fun k x =>
      ∑ i, hessianSymbol V i ((F.prod F.forms).deriv i (w k) x)) g)
    {q : (PiLp 2 fun _ : Fin 4 => V) →ₗ[ℝ] (PiLp 2 fun _ : Fin 4 => V) →ₗ[ℝ]
      PiLp 2 fun _ : Fin 4 => V}
    (hq : IsParallelPairing F.cylinder.forms F.cylinder.forms F.cylinder.values q)
    {κ : ℝ × N → PiLp 2 fun _ : Fin 4 => V} (heq : ∀ᵐ p ∂T.cylinder.volume, consForm 3 V (g p.2) +
      q (consForm 3 V (f p.2)) (consForm 3 V (f p.2)) = κ p)
    (hκ : ∀ m, F.cylinder.forms.MemLoc (m + 1) (fun p => consForm 3 V (f p.2)) →
      F.cylinder.values.MemLoc (m + 1) κ) : ∃ v, (F.prod F.forms).IsSmooth v ∧ f =ᵐ[T.volume] v ∧
        g =ᵐ[T.volume] fun x => ∑ i, hessianSymbol V i ((F.prod F.forms).deriv i v x) := by
  have := OrbifoldSpace.secondCountableTopology_quotient I N
  have hE : finrank ℝ (ℝ × E) = 4 := by
    rw [finrank_prod, finrank_self, T.finrank_eq]
  have hγ : PropertyP.IsDiracSymbol (hessianSymbol V) :=
    isDiracSymbol_of_skew inner_hessianMap hessianMap_hessianMap
  -- the derivatives converge
  obtain ⟨a, ha⟩ := IsParallelSymbol.exists_gradient_convergesInMean
    (isParallelSymbol_hessianSymbol F) hγ hw hf hg
  have h1 : (F.prod F.forms).IsLocalJet f a := ⟨w, hw, hf.convergesLocally, fun i =>
    (ha.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => _) i)).convergesLocally⟩
  have h2 : g =ᵐ[T.volume] fun x => ∑ i, hessianSymbol V i (a x i) :=
    ae_eq_of_convergesInMean two_ne_zero two_ne_zero hg <|
      (ha.clm (symbolMap (hessianSymbol V))).congr
        (fun k => ae_of_all _ fun x => symbolMap_apply _ _)
        (ae_of_all _ fun x => symbolMap_apply _ _)
  have h3 := isLocalJet_consForm hw hf ha
  have h4 : ∀ᵐ p ∂T.cylinder.volume, g p.2 = ∑ i, hessianSymbol V i (a p.2 i) := by
    rw [T.volume_cylinder]
    exact Measure.quasiMeasurePreserving_snd.ae h2
  obtain ⟨b, hb, hfb⟩ := h3.exists_isSmooth hE F.cylinder.isParallelSymbol_valueSymbol
    isDiracSymbol_valueSymbol (Z := 0) (κ := κ) (fun y _ _ =>
      InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt y) hq (by
      filter_upwards [heq, h4] with p hp hp'
      have h5 : ∑ k, valueSymbol V k ((WithLp.toLp 2 (Fin.cons 0 fun i => consForm 3 V (a p.2 i)) :
          PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) k) = consForm 3 V (g p.2) := by
        rw [hp', map_sum, Fin.sum_univ_succ]
        simp [valueSymbol_succ]
      rw [h5, ← hp, Pi.zero_apply, zero_apply, add_zero]) hκ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ᵐ x ∂T.volume, consForm 3 V (f x) = b (t, x) := by
    rw [T.volume_cylinder] at hfb
    exact (Measure.ae_ae_of_ae_prod hfb).exists
  set v : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) := fun x => (consForm 3 V).symm (b (t, x))
  have hv : (F.prod F.forms).IsSmooth v := (F.isParallel_consForm.symm.isSmooth hb).slice t
  have hfv : f =ᵐ[T.volume] v := ht.mono fun x hx => by
    rw [← (consForm 3 V).symm_apply_apply (f x), hx]
  refine ⟨v, hv, hfv, ?_⟩
  filter_upwards [h2, (h1.congr hfv (ae_eq_refl a)).ae_eq hv.isLocalJet] with x hx hx'
  rw [hx, hx']

/-- **Uniform convergence** of bounded pairs with bounded images which converge almost
everywhere. -/
theorem MetricBundle.eventually_norm_sub_le {T : MetricFrame I N 3} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {w : ℕ → N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)}
    {v : N → WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)} (hw : ∀ k, (F.prod F.forms).IsSmooth (w k))
    (hv : (F.prod F.forms).IsSmooth v) {m : ℝ} (hm : ∀ k x, ‖w k x‖ ≤ m ∧
      ‖∑ i, hessianSymbol V i ((F.prod F.forms).deriv i (w k) x)‖ ≤ m)
    (hae : ∀ᵐ x ∂T.volume, Tendsto (fun k => w k x) atTop (𝓝 (v x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, ‖w k x - v x‖ ≤ ε := by
  have := OrbifoldSpace.secondCountableTopology_quotient I N
  obtain ⟨K, hK⟩ := F.exists_norm_curvatureMap_le isCompact_univ
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_hessianSymbol T V
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuous_norm.continuousOn
  obtain ⟨M', hM'⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isSmooth_gradient hv).continuous_norm.continuousOn
  have hDv (x : N) : ‖∑ i, hessianSymbol V i ((F.prod F.forms).deriv i v x)‖ ≤
      (∑ i, ‖hessianSymbol V i‖) * M' := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => (hessianSymbol V i).le_of_opNorm_le_of_le le_rfl ?_
    have h1 := (hM' x (mem_univ x))
    rw [norm_norm] at h1
    exact (PiLp.norm_apply_le ((F.prod F.forms).gradient v x) i).trans h1
  set m' := m + (M + (∑ i, ‖hessianSymbol V i‖) * M') with hm'
  have hz (k : ℕ) : (F.prod F.forms).IsSmooth fun x => w k x - v x := (hw k).sub hv
  have hzm (k : ℕ) (x : N) : ‖w k x - v x‖ ≤ m' ∧
      ‖∑ i, hessianSymbol V i ((F.prod F.forms).deriv i (fun x => w k x - v x) x)‖ ≤ m' := by
    have h1 := hM x (mem_univ x)
    rw [norm_norm] at h1
    have h2 := (norm_nonneg _).trans h1
    have h3 := (norm_nonneg _).trans (hDv x)
    refine ⟨(norm_sub_le _ _).trans (by linarith [(hm k x).1]), ?_⟩
    simp only [MetricBundle.deriv_sub ((hw k).isDiffAt x) (hv.isDiffAt x), map_sub,
      Finset.sum_sub_distrib]
    exact (norm_sub_le _ _).trans (by linarith [(hm k x).2, hDv x])
  have hJ : Tendsto (fun k => ∫ x, ‖w k x - v x‖ ^ 2 ∂T.volume) atTop (𝓝 0) := by
    rw [← integral_zero N ℝ (μ := T.volume)]
    refine tendsto_integral_of_dominated_convergence (fun _ => m' ^ 2)
      (fun k => ((hz k).continuous_norm.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun x => ?_) (hae.mono fun x hx => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hzm k x).1 2
    · simpa using ((hx.sub_const (v x)).norm.pow 2)
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, C * ((r + r ^ 2 * K) * m') < ε / 2 ∧ r ∈ Ioc (0 : ℝ) 1 := by
    have h1 : Continuous fun r : ℝ => C * ((r + r ^ 2 * K) * m') := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact ((h2.eventually_lt_const (by simpa using hε)).and (Ioc_mem_nhdsGT one_pos)).exists
  have h1 : Tendsto (fun k => C * ((r ^ 2)⁻¹ * √(∫ x, ‖w k x - v x‖ ^ 2 ∂T.volume))) atTop
      (𝓝 (C * ((r ^ 2)⁻¹ * √0))) := ((hJ.sqrt).const_mul _).const_mul _
  rw [Real.sqrt_zero, mul_zero, mul_zero] at h1
  filter_upwards [h1.eventually_lt_const (half_pos hε)] with k hk x
  have h2 := h F (fun x => w k x - v x) r K m' (hz k) hr0.1 hr0.2
    (fun i j x => hK x (mem_univ x) i j) (hzm k) x
  linarith

end FurtherProofs.Orbifold
