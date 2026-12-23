/-
Averages over the loops of immersed solid tori as a bounded operator on all Lebesgue spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopConstant
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant

/-!
# Averages over loops

The loops of finitely many immersed solid tori `q j` in a Riemannian manifold of dimension three are
parametrised by a disc.  The average of a function at a point of a compact part of one of the tori
is the sum of its integrals over the loops through the parameter of this point.  These averages are
a bounded operator on all Lebesgue spaces.

## Main results

* `FurtherProofs.InstantonKnot.HasLoopBound.eLpNorm_lintegral_le`: integrals over the loops of a
  torus.
* `FurtherProofs.InstantonKnot.exists_loopMajorant`: the averages as a
  `FurtherProofs.PropertyP.Majorant`, with a bound.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {c : ℝ} {C : ℝ≥0}

/-- **Integrals over the loops** of a solid torus are bounded in every Lebesgue space. -/
theorem HasLoopBound.eLpNorm_lintegral_le {q : ℝ × EuclideanSpace ℝ (Fin 2) → N}
    (h : HasLoopBound T q c C) {f : N → ℝ≥0∞} {r : ℝ≥0∞} (hf : Measurable f) (hr : 1 ≤ r) :
    eLpNorm (fun y => ∫⁻ s in Icc 0 c, f (q (s, y))) r
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≤
      (max 1 c.toNNReal * C : ℝ≥0) * eLpNorm f r T.volume := by
  rcases le_or_gt c 0 with hc | hc
  · have h1 : volume.restrict (Icc 0 c) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_of_nonpos hc]
    simp [h1]
  set D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let ν : Measure ℝ := (ENNReal.ofReal c)⁻¹ • volume.restrict (Icc 0 c)
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
      ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top]⟩
  have hq := h.contMDiff.continuous
  have hfq : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f (q p) := hf.comp hq.measurable
  have h1 (y : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ s in Icc 0 c, f (q (s, y)) = ENNReal.ofReal c * ∫⁻ s, f (q (s, y)) ∂ν := by
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  have h2 : ν.prod (volume.restrict D) ≤
      ((max 1 c⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) • volume.restrict (Icc 0 c ×ˢ D) := by
    rw [Measure.prod_smul_left, Measure.prod_restrict, ← ENNReal.ofReal_inv_of_pos hc,
      ← Measure.volume_eq_prod]
    gcongr
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)
  calc eLpNorm (fun y => ∫⁻ s in Icc 0 c, f (q (s, y))) r (volume.restrict D)
      ≤ c.toNNReal * eLpNorm (fun y => ∫⁻ s, f (q (s, y)) ∂ν) r (volume.restrict D) :=
        (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun y => (h1 y).le) r).trans_eq
          (ENNReal.smul_def _ _)
    _ ≤ c.toNNReal * eLpNorm (fun p => f (q p)) r (ν.prod (volume.restrict D)) := by
        gcongr
        exact PropertyP.eLpNorm_lintegral_le hfq hr
    _ ≤ c.toNNReal * ((max 1 c⁻¹.toNNReal : ℝ≥0) *
          eLpNorm (fun p => f (q p)) r (volume.restrict (Icc 0 c ×ˢ D))) := by
        gcongr
        exact PropertyP.eLpNorm_le_mul_of_le_smul h2 (le_max_left _ _) hr _
    _ = c.toNNReal * ((max 1 c⁻¹.toNNReal : ℝ≥0) *
          eLpNorm f r ((volume.restrict (Icc 0 c ×ˢ D)).map q)) := by
        rw [eLpNorm_map_measure hf.aestronglyMeasurable hq.aemeasurable]
        rfl
    _ ≤ c.toNNReal * ((max 1 c⁻¹.toNNReal : ℝ≥0) * (C * eLpNorm f r T.volume)) := by
        gcongr
        exact PropertyP.eLpNorm_le_mul_of_le_smul h.map_le h.one_le hr _
    _ = _ := by
        have h3 : c.toNNReal * max 1 c⁻¹.toNNReal = max 1 c.toNNReal := by
          rw [mul_max, mul_one, ← Real.toNNReal_mul hc.le, mul_inv_cancel₀ hc.ne',
            Real.toNNReal_one, max_comm]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul, h3, ENNReal.coe_mul]

variable {ι : Type*} [Fintype ι]

/-- **The averages over the loops** as a majorant, for a part of one of the tori with a parameter of
the loops.  They are also measurable in a further variable, such as the time on a cylinder. -/
theorem exists_loopMajorant {q : ι → ℝ × EuclideanSpace ℝ (Fin 2) → N}
    (hq : ∀ j, HasLoopBound T (q j) c C) {k : ι} (b : Box T (q k))
    {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hqK : MeasurableSet (q k '' K))
    {y : N → EuclideanSpace ℝ (Fin 2)} (hy : Measurable y)
    (hyb : ∀ x ∈ q k '' K, y x = (b.map.invFun x).2) {A : ℝ≥0} (hA : 1 ≤ A)
    (hle : (T.volume.restrict (q k '' K)).map y ≤
      (A : ℝ≥0∞) • volume.restrict (Metric.closedBall 0 1)) :
    ∃ J : PropertyP.Majorant T.volume,
      J.bound = A * (Fintype.card ι * (max 1 c.toNNReal * C)) ∧
      (∀ f x, J.toFun f x = (q k '' K).indicator
        (fun x => ∑ j, ∫⁻ s in Icc 0 c, f (q j (s, (b.map.invFun x).2))) x) ∧
      ∀ f : ℝ × N → ℝ≥0∞, Measurable f →
        Measurable fun p : ℝ × N => J.toFun (fun y => f (p.1, y)) p.2 := by
  let g (f : N → ℝ≥0∞) (z : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ := ∑ j, ∫⁻ s in Icc 0 c, f (q j (s, z))
  have hind (f : N → ℝ≥0∞) : (q k '' K).indicator (fun x => g f (b.map.invFun x).2) =
      (q k '' K).indicator fun x => g f (y x) := by
    refine funext fun x => ?_
    by_cases hx : x ∈ q k '' K
    · rw [indicator_of_mem hx, indicator_of_mem hx, hyb x hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hqm (j : ι) : Measurable (q j) := (hq j).contMDiff.continuous.measurable
  have hgj {f : N → ℝ≥0∞} (hf : Measurable f) (j : ι) :
      Measurable fun z : EuclideanSpace ℝ (Fin 2) => ∫⁻ s in Icc 0 c, f (q j (s, z)) :=
    (hf.comp (hqm j)).lintegral_prod_left'
  have hg {f : N → ℝ≥0∞} (hf : Measurable f) : Measurable (g f) :=
    Finset.measurable_sum _ fun j _ => hgj hf j
  refine ⟨{
    toFun f := (q k '' K).indicator fun x => g f (b.map.invFun x).2
    bound := A * (Fintype.card ι * (max 1 c.toNNReal * C))
    mono {f h} hfh x := indicator_le_indicator (Finset.sum_le_sum fun j _ => lintegral_mono
      fun s => hfh _)
    add_le {f h} hf hh := by
      have h1 (z : EuclideanSpace ℝ (Fin 2)) : g (f + h) z = g f z + g h z := by
        simp only [g]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => lintegral_add_left
          (hf.comp ((hqm j).comp measurable_prodMk_right)) _
      simp only [h1]
      exact (indicator_add _ _ _).le
    smul a f hf := by
      have h1 (z : EuclideanSpace ℝ (Fin 2)) : g (fun x => a * f x) z = a * g f z := by
        simp only [g]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _
          (hf.comp ((hqm j).comp measurable_prodMk_right))
      simp only [h1]
      exact funext fun x => indicator_const_mul _ _ _ _
    measurable {f} hf := by
      rw [hind]
      exact ((hg hf).comp hy).indicator hqK
    eLpNorm_le {f r} hf hr := by
      rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hqK]
      calc eLpNorm (g f ∘ y) r (T.volume.restrict (q k '' K))
          = eLpNorm (g f) r ((T.volume.restrict (q k '' K)).map y) :=
            (eLpNorm_map_measure (hg hf).aestronglyMeasurable hy.aemeasurable).symm
        _ ≤ A * eLpNorm (g f) r (volume.restrict (Metric.closedBall 0 1)) :=
            PropertyP.eLpNorm_le_mul_of_le_smul hle hA hr _
        _ ≤ A * ∑ _j : ι, (max 1 c.toNNReal * C : ℝ≥0) * eLpNorm f r T.volume := by
            gcongr
            have h1 : g f = ∑ j, fun z :
              EuclideanSpace ℝ (Fin 2) => ∫⁻ s in Icc 0 c, f (q j (s, z)) :=
              funext fun z => by simp [g]
            rw [h1]
            exact (eLpNorm_sum_le (fun j _ => (hgj hf j).aestronglyMeasurable) hr).trans
              (Finset.sum_le_sum fun j _ => (hq j).eLpNorm_lintegral_le hf hr)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            push_cast
            ring }, rfl, fun f x => rfl, fun f hf => ?_⟩
  have h1 : (fun p : ℝ × N => (q k '' K).indicator
      (fun x => g (fun x => f (p.1, x)) (b.map.invFun x).2) p.2) =
        (Prod.snd ⁻¹' (q k '' K)).indicator fun p : ℝ × N => g (fun x => f (p.1, x)) (y p.2) := by
    simp only [hind]
    rfl
  refine Eq.mpr (congrArg Measurable h1) (Measurable.indicator
    (Finset.measurable_sum _ fun j _ => ?_) (measurable_snd hqK))
  have h2 : Measurable fun z : (ℝ × N) × ℝ => f (z.1.1, q j (z.2, y z.1.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk ((hqm j).comp (measurable_snd.prodMk
      (hy.comp (measurable_snd.comp measurable_fst)))))
  exact h2.lintegral_prod_right'

end FurtherProofs.InstantonKnot
