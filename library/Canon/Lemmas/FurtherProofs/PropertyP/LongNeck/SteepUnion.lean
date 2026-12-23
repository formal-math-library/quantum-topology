/-
Critical points of a neck with several components.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Steep
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietParts
import Mathlib.Algebra.Order.Field.Pi

/-!
# Steepness on a disjoint union

Let a closed framed three-manifold be the disjoint union of finitely many open parts, and let a term
on it restrict to terms on the parts.  If solutions between the critical points on each part raise
the index, the same holds on the union, where the levels are the sums of those on the parts.

## Main results

* `FurtherProofs.PropertyP.frameVolume_eq_sum`: the volume of the union.
* `FurtherProofs.PropertyP.SliceTerm.isSteep_union`
* `FurtherProofs.PropertyP.SliceTerm.function_union`: the function with the gradient.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Function
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- Continuous functions are integrable on compact parts of the cylinder. -/
private theorem integrable_prod_frameVolume [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
    [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
    {e : Fin 3 → (y : N) → TangentSpace J y} (he : IsLocalFrameOn J E ∞ e univ)
    {F : ℝ × N → ℝ} {a b : ℝ} (hF : ∀ p : ℝ × N, p.1 ∈ Icc a b → ContinuousAt F p) :
    Integrable F ((volume.restrict (Ioc a b)).prod (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : IntegrableOn F (Icc a b ×ˢ univ) (volume.prod (frameVolume e)) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
      fun p hp => (hF p hp.1).continuousWithinAt
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
    ← restrict_Ioc_eq_restrict_Icc] at h1

section Part

variable {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [IsManifold J ∞ K] [MulAction G K]
  {e : Fin 3 → (y : K) → TangentSpace J y} {he : IsLocalFrameOn J E ∞ e univ} {φ : K → N}
  (h : IsFrameEmbedding J J G e f φ) {u : N → ℍ[ℝ]} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {O : Set ℝ}
include h

omit [FiniteDimensional ℝ E] [IsManifold J ∞ N] [IsManifold J ∞ K] in
/-- Gauge transformations restrict to parts. -/
theorem IsFrameEmbedding.comp_mem_gaugeGroup (hu : u ∈ gaugeGroup J q) :
    (fun y => u (φ y)) ∈ gaugeGroup J q :=
  ⟨hu.1.comp h.isLocalDiffeomorph.contMDiff, fun _ => hu.2.1 _, fun g y =>
    (congrArg (fun z => u z * q g) (h.map_smul g y)).trans (hu.2.2 g (φ y))⟩

omit [FiniteDimensional ℝ E] [IsManifold J ∞ N] [IsManifold J ∞ K] in
/-- Transforms restrict to parts. -/
theorem IsFrameEmbedding.gaugeTransform_apply (hu : u ∈ gaugeGroup J q) (A : Fin 3 → N → ℍ[ℝ])
    (i : Fin 3) (y : K) : gaugeTransform e (fun y => u (φ y)) (fun i y => A i (φ y)) i y =
      gaugeTransform f u A i (φ y) := by
  have h1 := frameDeriv_eq_of_mfderiv (h.isLocalDiffeomorph.mdifferentiable (by simp) y)
    (h.mfderiv_eq i y) (hu.1.mdifferentiableAt (by simp))
  simp only [gaugeTransform, h1]

/-- Slices near a connection restrict to parts. -/
theorem IsNearSlice.comp {x : Fin 3 → N → ℍ[ℝ]} {t ε : ℝ} (hB : IsConnectionOver J q O B)
    (ht : t ∈ O) (hx : IsNearSlice q hf B x t ε) :
    IsNearSlice q he (fun i p => B i (Prod.map id φ p)) (fun i y => x i (φ y)) t ε where
  exists_gauge := by
    obtain ⟨w, hw, hwx⟩ := hx.exists_gauge
    refine ⟨_, h.comp_mem_gaugeGroup hw, fun i y => ?_⟩
    have h1 := h.gaugeTransform_apply hw (fun i y => B i.succ (t, y)) i y
    have h2 := hwx i (φ y)
    rw [← h1] at h2
    exact h2
  energyDensity_le y := by
    have h1 := fun i k => h.curvature_cylinder (hf := hf) (hf' := he) hB ht i k y
    have h2 := hx.energyDensity_le (φ y)
    simpa only [energyDensity, h1] using h2

end Part

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ l, TopologicalSpace (K l)] [∀ l, ChartedSpace H (K l)]
  [∀ l, IsManifold J ∞ (K l)] [∀ l, MulAction G (K l)] [∀ l, MeasurableSpace (K l)]
  [∀ l, BorelSpace (K l)] [∀ l, BoundarylessManifold J (K l)] [∀ l, CompactSpace (K l)]
  {e : ∀ l, Fin 3 → (y : K l) → TangentSpace J y} {he : ∀ l, IsLocalFrameOn J E ∞ (e l) univ}
  {φ : ∀ l, K l → N} (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
  (hb : Bijective fun p : Σ l, K l => φ p.1 p.2)
include h hb

/-- **The volume of a disjoint union.** -/
theorem frameVolume_eq_sum : frameVolume f = ∑ l, (frameVolume (e l)).map (φ l) := by
  have h1 : ⋃ l, range (φ l) = univ := eq_univ_of_forall fun z => by
    obtain ⟨⟨l, y⟩, hy⟩ := hb.2 z
    exact mem_iUnion.2 ⟨l, y, hy⟩
  have h2 : Pairwise (Disjoint on fun l => range (φ l)) := fun l l' hl =>
    disjoint_left.2 fun z ⟨y, hy⟩ ⟨y', hy'⟩ =>
      hl (congrArg Sigma.fst (hb.1 (a₁ := ⟨l, y⟩) (a₂ := ⟨l', y'⟩) (hy.trans hy'.symm)))
  have h3 : ∀ l, IsOpen (range (φ l)) := fun l =>
    (h l).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range
  simp only [fun l => (h l).map_frameVolume]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion h2 fun l => (h3 l).measurableSet, h1,
    Measure.restrict_univ]

/-- The mean of a function on the union. -/
theorem lintegral_frameVolume_eq_sum (F : N → ℝ≥0∞) :
    ∫⁻ z, F z ∂frameVolume f = ∑ l, ∫⁻ y, F (φ l y) ∂frameVolume (e l) := by
  rw [frameVolume_eq_sum h hb, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact ((h l).isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    (h l).injective).measurableEmbedding.lintegral_map _

include he in
/-- The integral of a continuous function on the union. -/
theorem integral_frameVolume_eq_sum {F : N → ℝ} (hF : Continuous F) :
    ∫ z, F z ∂frameVolume f = ∑ l, ∫ y, F (φ l y) ∂frameVolume (e l) := by
  have h1 := fun l => ((h l).isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
    (h l).injective).measurableEmbedding
  rw [frameVolume_eq_sum h hb, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun l _ => (h1 l).integral_map _
  · refine fun l _ => (h1 l).integrable_map_iff.2 ?_
    have := isLocallyFiniteMeasure_frameVolume (he l)
    exact (hF.comp (h l).isLocalDiffeomorph.contMDiff.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)

variable {S : SliceTerm hf q} {P : ∀ l, SliceTerm (he l) q}
  (hS : ∀ l A i y, S.toFun A i (φ l y) = (P l).toFun (fun i y => A i (φ l y)) i y)
include hS

/-- **Levels on a disjoint union** are sums. -/
theorem SliceTerm.isSteep_union [∀ l, T2Space (K l)] {κ : ι → Type*}
    {x : ∀ l, κ l → Fin 3 → K l → ℍ[ℝ]}
    {X : (∀ l, κ l) → Fin 3 → N → ℍ[ℝ]} (hX : ∀ c l i y, X c i (φ l y) = x l (c l) i y)
    {m : ∀ l, κ l → ℝ} (hP : ∀ l, (P l).IsSteep (x l) (m l)) :
    S.IsSteep X fun c => ∑ l, m l (c l) := by
  intro δ hδ
  set δ' : ℝ := min (δ / (Fintype.card ι + 1)) 1 with hδ'
  have hδ0 : 0 < δ' := lt_min (by positivity) one_pos
  choose ε hε H using fun l => hP l δ' hδ0
  obtain ⟨ε₀, hε₀, hεl⟩ : ∃ s > 0, ∀ l, s ≤ ε l := by
    obtain ⟨s, hs, hsr⟩ := Pi.exists_forall_pos_add_lt hε
    exact ⟨s, hs, fun l => by simpa using (hsr l).le⟩
  refine ⟨ε₀, hε₀, fun O B a b c d hO hab habO hB h0 hc hd => ?_⟩
  have hXl : ∀ c l, (fun i y => X c i (φ l y)) = x l (c l) := fun c l =>
    funext₂ fun i y => hX c l i y
  have hBl := fun l => (h l).isConnectionOver hB
  have hF := fun l t ht i k y => (h l).curvature_cylinder (hf := hf) (hf' := he l) hB
    (habO (show t ∈ Icc a b from ht)) i k y
  have hn : ∀ {X' t} l, t ∈ Icc a b → IsNearSlice q hf B X' t ε₀ → IsNearSlice q (he l)
      (fun i p => B i (Prod.map id (φ l) p)) (fun i y => X' i (φ l y)) t (ε l) := fun l ht hx => by
    have h1 := IsNearSlice.comp (he := he l) (h l) hB (habO ht) hx
    exact ⟨h1.exists_gauge.imp fun w hw => ⟨hw.1, fun i y => (hw.2 i y).trans (hεl l)⟩,
      fun y => (h1.energyDensity_le y).trans (hεl l)⟩
  have key := fun l => H l O _ a b (c l) (d l) hO hab habO (hBl l) (fun t ht i y => by
    have h1 := h0 t ht i (φ l y)
    rw [hS] at h1
    rw [hF l t ht, hF l t ht]
    exact h1) (hXl c l ▸ hn l (left_mem_Icc.2 hab) hc) (hXl d l ▸ hn l (right_mem_Icc.2 hab) hd)
  have hc := fun l (p : ℝ × K l) (hp : p.1 ∈ Icc a b) i k =>
    (hBl l).continuousAt_curvature (he l) hO (habO hp) i k
  -- the energy and the charge are sums
  have hE : ∫⁻ t in Ioc a b, ∫⁻ z, ENNReal.ofReal (energyDensity (isLocalFrameOn_cylinderFrame hf) B
      (t, z)) ∂frameVolume f = ∑ l, ∫⁻ t in Ioc a b, ∫⁻ y, ENNReal.ofReal (energyDensity
        (isLocalFrameOn_cylinderFrame (he l)) (fun i p => B i (Prod.map id (φ l) p)) (t, y))
          ∂frameVolume (e l) := by
    rw [← lintegral_finsetSum']
    · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [lintegral_frameVolume_eq_sum h hb]
      refine Finset.sum_congr rfl fun l _ => lintegral_congr fun y => ?_
      simp only [energyDensity, hF l t (Ioc_subset_Icc_self ht)]
    · intro l _
      have h1 := integrable_prod_frameVolume (he l) (a := a) (b := b) (F := energyDensity
        (isLocalFrameOn_cylinderFrame (he l)) fun i p => B i (Prod.map id (φ l) p)) fun p hp =>
          tendsto_finsetSum _ fun i _ =>
            ((hc l p hp _ _).norm.pow 2).add ((hc l p hp _ _).norm.pow 2)
      have := isLocallyFiniteMeasure_frameVolume (he l)
      exact h1.aestronglyMeasurable.aemeasurable.ennreal_ofReal.lintegral_prod_right'
  have hQ : ∫ t in Ioc a b, ∫ z, chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, z)
      ∂frameVolume f = ∑ l, ∫ t in Ioc a b, ∫ y, chargeDensity
        (isLocalFrameOn_cylinderFrame (he l)) (fun i p => B i (Prod.map id (φ l) p)) (t, y)
          ∂frameVolume (e l) := by
    rw [← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht' := Ioc_subset_Icc_self ht
      have h1 : Continuous fun z => chargeDensity (isLocalFrameOn_cylinderFrame hf) B (t, z) :=
        continuous_iff_continuousAt.2 fun z => by
          have h2 := fun i k => (hB.continuousAt_curvature hf hO (p := (t, z)) (habO ht') i k).comp
            (Continuous.prodMk_right t).continuousAt
          exact (tendsto_finsetSum _ fun i _ => (h2 _ _).inner (h2 _ _)).neg
      rw [integral_frameVolume_eq_sum (he := he) h hb h1]
      refine Finset.sum_congr rfl fun l _ => integral_congr_ae (.of_forall fun y => ?_)
      simp only [chargeDensity, hF l t ht']
    · intro l _
      have h1 := integrable_prod_frameVolume (he l) (a := a) (b := b) (F := chargeDensity
        (isLocalFrameOn_cylinderFrame (he l)) fun i p => B i (Prod.map id (φ l) p)) fun p hp =>
          (tendsto_finsetSum _ fun i _ => (hc l p hp _ _).inner (hc l p hp _ _)).neg
      have := isLocallyFiniteMeasure_frameVolume (he l)
      exact h1.integral_prod_left
  rw [hE, hQ]
  -- parts on which nothing happens have little charge
  have hr : ∀ l, 0 ≤ 2 * ((2 * Real.pi ^ 2)⁻¹ * ∫ t in Ioc a b, ∫ y, chargeDensity
      (isLocalFrameOn_cylinderFrame (he l)) (fun i p => B i (Prod.map id (φ l) p)) (t, y)
        ∂frameVolume (e l)) + m l (d l) - m l (c l) + δ' := fun l => by
    rcases key l with ⟨h1, h2⟩ | h1
    · have h3 := (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun t =>
        (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (abs_chargeDensity_le _ _ _))).trans h2)
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hδ0.le] at h3
      have h4 : (Real.pi ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
      have h5 := mul_le_mul h4 h3 (abs_nonneg _) zero_le_one
      rw [one_mul, ← abs_of_pos (a := (Real.pi ^ 2)⁻¹) (by positivity), ← abs_mul] at h5
      rw [h1, add_sub_cancel_right, mul_inv, mul_assoc, mul_inv_cancel_left₀ two_ne_zero]
      linarith [(abs_le.1 h5).1]
    · linarith [min_le_right (δ / (Fintype.card ι + 1)) 1]
  have hn : Fintype.card ι * δ' ≤ δ := by
    have h1 : δ' ≤ δ / (Fintype.card ι + 1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  by_cases hall : ∀ l, ¬1 - δ' ≤ 2 * ((2 * Real.pi ^ 2)⁻¹ * ∫ t in Ioc a b, ∫ y, chargeDensity
      (isLocalFrameOn_cylinderFrame (he l)) (fun i p => B i (Prod.map id (φ l) p)) (t, y)
        ∂frameVolume (e l)) + m l (d l) - m l (c l)
  · have h1 := fun l => (key l).resolve_right (hall l)
    refine Or.inl ⟨funext fun l => (h1 l).1, (Finset.sum_le_sum fun l _ => (h1 l).2).trans ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn
  · push Not at hall
    obtain ⟨l, hl⟩ := hall
    have h1 := Finset.single_le_sum (fun l _ => hr l) (Finset.mem_univ l)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact Or.inr (by linarith)

/-- **The function with the gradient** is a sum. -/
theorem SliceTerm.function_union {A : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection J q A) :
    S.function A = ∑ l, (P l).function fun i y => A i (φ l y) := by
  have hAl : ∀ l, IsConnection J q fun i y => A i (φ l y) := fun l i =>
    ⟨(hA i).1.comp (h l).isLocalDiffeomorph.contMDiff, fun _ => (hA i).2.1 _, fun g y =>
      (congrArg (A i) ((h l).map_smul g y)).trans ((hA i).2.2 g _)⟩
  unfold SliceTerm.function
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 : Continuous fun z => ∑ i, inner ℝ (S.toFun (s • A) i z) (A i z) :=
      continuous_finsetSum _ fun i _ => (SliceTerm.isConnection (P := S)
        (hA.segment.isConnection s) i).1.continuous.inner (hA i).1.continuous
    beta_reduce
    rw [integral_frameVolume_eq_sum (he := he) h hb h1]
    simp only [hS]
    rfl
  · intro l _
    have := isLocallyFiniteMeasure_frameVolume (he l)
    have : IsFiniteMeasure (frameVolume (e l)) := CompactSpace.isFiniteMeasure
    refine Continuous.intervalIntegrable (continuous_iff_continuousAt.2 fun s => ?_) _ _
    exact (((P l).isConnectionPath (hAl l).segment).hasDerivAt_integral_inner
      (hAl l).path s).continuousAt

end FurtherProofs.PropertyP
