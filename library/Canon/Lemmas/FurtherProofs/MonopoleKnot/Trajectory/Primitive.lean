/-
Primitives of decaying paths of smooth vectors.
-/
import Canon.Lemmas.Analysis.ExponentialIntegrable
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Rate

/-!
# Primitives of decaying paths

A path of smooth vectors which decays exponentially in every order has a primitive that tends to
zero early and to a smooth vector late, in every order.

## Main result

* `FurtherProofs.MonopoleKnot.exists_pathPrimitive`: the primitive.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open scoped ContDiff
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Weighted paths are smooth in every order. -/
theorem contDiff_embed_of_mem {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {a b : ℝ} {w : ℝ → S}
    (hw : w ∈ InstantonKnot.weightedPaths hT a b) (n : ℕ) :
    ContDiff ℝ ∞ fun t => hT.embed n (w t) := by
  have h1 := (contDiff_weightExponent a b).neg.exp.smul
    (contDiff_of_forall_isBddSmooth (hw n))
  refine Eq.mp (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)) h1
  rw [Pi.smul_apply', map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- Smooth paths of compact support have every weight. -/
theorem mem_weightedPaths_of_eq_zero {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {p : ℝ → S}
    (hp : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) {R : ℝ} (h0 : ∀ t, R ≤ |t| → p t = 0)
    (a b : ℝ) : p ∈ InstantonKnot.weightedPaths hT a b := fun n j => by
  simp only [map_smul]
  refine isBddSmooth_of_hasCompactSupport ((contDiff_weightExponent a b).exp.smul (hp n))
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun t ht => ?_) j
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at ht
  rw [Pi.smul_apply', h0 t ht.le, map_zero, smul_zero]

/-- **Primitives of decaying paths.** -/
theorem exists_pathPrimitive {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} (hc : InstantonKnot.HasSmoothCore hT) {r : ℝ}
    (hr : 0 < r) {w : ℝ → S} (hw : w ∈ InstantonKnot.weightedPaths hT (-r) r) :
    ∃ (p : ℝ → S) (x : S), (∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n (w t)) t) ∧
      (∀ n, Tendsto (fun t => hT.embed n (p t)) atBot (𝓝 0)) ∧
        ∀ n, Tendsto (fun t => hT.embed n (p t)) atTop (𝓝 (hT.embed n x)) := by
  have hcont : ∀ n, Continuous fun t => hT.embed n (w t) := fun n =>
    (contDiff_embed_of_mem hw n).continuous
  have hint : ∀ n, Integrable fun t => hT.embed n (w t) := fun n => by
    obtain ⟨C, -, hC⟩ := exists_norm_embed_le_exp hr hw n
    exact ((integrable_exp_neg_abs_time hr).const_mul C).mono' (hcont n).aestronglyMeasurable
      (ae_of_all _ hC)
  -- the primitive in each order
  set I : ℕ → ℝ → Completion S := fun n t =>
    (∫ s in Iic 0, hT.embed n (w s)) + ∫ s in (0 : ℝ)..t, hT.embed n (w s) with hI
  have hI' : ∀ n t, (hT.inclusion ^ n) (I n t) = I 0 t := fun n t => by
    simp only [hI, map_add]
    rw [← ContinuousLinearMap.integral_comp_comm _ (hint n).integrableOn,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ ((hcont n).intervalIntegrable _ _)]
    simp only [inclusion_pow_embed_self, SolvableOperator.embed_zero]
  have hJ' : ∀ n, (hT.inclusion ^ n) (∫ s, hT.embed n (w s)) = ∫ s, hT.embed 0 (w s) := fun n => by
    rw [← ContinuousLinearMap.integral_comp_comm _ (hint n)]
    simp only [inclusion_pow_embed_self, SolvableOperator.embed_zero]
  choose p hp using fun t => hc (I 0 t) fun n => ⟨_, hI' n t⟩
  obtain ⟨x, hx⟩ := hc (∫ s, hT.embed 0 (w s)) fun n => ⟨_, hJ' n⟩
  have hpe : ∀ n, (fun t => hT.embed n (p t)) = I n := fun n => funext fun t =>
    hT.injective_inclusion_pow n (((inclusion_pow_embed_self hT n (p t)).trans (hp t)).trans
      (hI' n t).symm)
  have hxe : ∀ n, hT.embed n x = ∫ s, hT.embed n (w s) := fun n =>
    hT.injective_inclusion_pow n (((inclusion_pow_embed_self hT n x).trans hx).trans (hJ' n).symm)
  refine ⟨p, x, fun n t => ?_, fun n => ?_, fun n => ?_⟩
  · rw [hpe]
    exact (intervalIntegral.integral_hasDerivAt_right ((hcont n).intervalIntegrable _ _)
      (hcont n).stronglyMeasurable.stronglyMeasurableAtFilter (hcont n).continuousAt).const_add _
  · rw [hpe]
    have h1 := (intervalIntegral_tendsto_integral_Iic 0 (hint n).integrableOn
      (tendsto_id (α := ℝ) (x := atBot))).const_sub (∫ s in Iic 0, hT.embed n (w s))
    rw [sub_self] at h1
    refine h1.congr fun t => ?_
    rw [intervalIntegral.integral_symm, sub_neg_eq_add]
    rfl
  · rw [hpe, hxe, ← intervalIntegral.integral_Iic_add_Ioi (hint n).integrableOn
      (hint n).integrableOn]
    exact (intervalIntegral_tendsto_integral_Ioi 0 (hint n).integrableOn tendsto_id).const_add _

end FurtherProofs.MonopoleKnot
