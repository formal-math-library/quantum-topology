/-
Regularity of solutions over closed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Equation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedRegularity.Core

/-!
# Regularity over closed three-manifolds

Let `w = (f, a)` be a limit of pairs over a closed three-manifold which solves an equation
`D w + q w w = κ`, with `D w = (div a, curl a - grad f)`, a quadratic term `q` and a right side `κ`
that has as many derivatives as `w`.  Then `w` is smooth.  For this, pairs are read as one-forms on
the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmooth_of_hessianSymbol`: limits are smooth.
* `FurtherProofs.InstantonKnot.MetricBundle.eventually_norm_sub_le`: uniform convergence.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (ConvergesLocally)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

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
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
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

/-- **Regularity of solutions over closed three-manifolds.** -/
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
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hE : finrank ℝ (ℝ × E) = 4 := by
    have h1 : finrank ℝ E = 3 := (finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt
      (T.mem_source_index (Classical.arbitrary N)))).trans (Fintype.card_fin 3)
    rw [finrank_prod, finrank_self, h1]
  have hγ : PropertyP.IsDiracSymbol (hessianSymbol V) :=
    isDiracSymbol_of_skew inner_hessianMap hessianMap_hessianMap
  -- the derivatives converge
  obtain ⟨a, ha⟩ := (isParallelSymbol_hessianSymbol F).exists_gradient_convergesInMean hγ hw hf hg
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
    isDiracSymbol_valueSymbol (Z := 0) (κ := κ) (fun x _ _ => isSmooth_zero.isSmoothAt x) hq (by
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
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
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

end FurtherProofs.InstantonKnot
