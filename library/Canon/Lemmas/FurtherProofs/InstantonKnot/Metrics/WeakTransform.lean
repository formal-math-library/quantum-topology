/-
Weak gauge transformations for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Embedding
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Minimiser

/-!
# Weak gauge transformations for another metric

Let two Riemannian metrics be equal off a compact set.  The sections of local class `L²_1` and the
weak gauge transformations for the second metric are those for the first one.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.stretch`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.of_stretch`: sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakTransform.stretch`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakTransform.of_stretch`: weak gauge
  transformations.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (ConvergesLocally)

/-- Convergence in the mean for another measure. -/
theorem convergesInMean_of_le_smul {X V : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NormedAddCommGroup V] {C : ℝ≥0} (hC : 1 ≤ C) (hν : ν ≤ (C : ℝ≥0∞) • μ) {F : ℕ → X → V}
    {f : X → V} (h : ConvergesInMean 2 μ F f) : ConvergesInMean 2 ν F f := by
  have h1 {g : X → V} (hg : MemLp g 2 μ) : MemLp g 2 ν :=
    hg.of_measure_le_smul ENNReal.coe_ne_top hν
  refine ⟨fun n => h1 (h.1 n), h1 h.2.1, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ => zero_le) fun n =>
      PropertyP.eLpNorm_le_mul_of_le_smul hν hC one_le_two _⟩
  simpa using ENNReal.Tendsto.const_mul h.2.2 (Or.inr ENNReal.coe_ne_top)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {G : T.Stretch}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] in
/-- The change of the components of one-forms is measurable. -/
private theorem stronglyMeasurable_componentMap (G : T.Stretch) :
    StronglyMeasurable (G.componentMap V) := by
  rw [funext fun x => G.componentMap_eq_sum V x]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _
    fun j _ => (G.stronglyMeasurable_apply i j).smul stronglyMeasurable_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
/-- The change of the components of one-forms is bounded on compact sets. -/
private theorem memLp_componentMap (G : T.Stretch) {L : Set M} (hL : IsCompact L) (μ : Measure M) :
    MemLp (G.componentMap V) ∞ (μ.restrict L) := by
  obtain ⟨C, hC⟩ := G.exists_abs_le hL
  refine memLp_top_of_bound (f := G.componentMap V)
    (stronglyMeasurable_componentMap G).aestronglyMeasurable (√n * (n * max C 0)) ?_
  filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
  exact G.norm_componentMap_le (le_max_right _ _) fun i j => (hC x hx i j).trans (le_max_left _ _)

variable {F : MetricBundle T V} {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- **Sections of local class `L²_1`** for another metric. -/
theorem MetricBundle.IsLocalJet.of_stretch {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V}
    (hf : (F.stretch G).IsLocalJet f g) : F.IsLocalJet f (G.inv.components g) := by
  obtain ⟨w, hw, h1, h2⟩ := hf
  obtain ⟨C, hC, -, hν⟩ := G.exists_volume_le hK h
  have hν' (L : Set M) : T.volume.restrict L ≤ (C : ℝ≥0∞) • (T.stretch G).volume.restrict L := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono le_rfl hν
  refine ⟨w, hw, fun L hL => convergesInMean_of_le_smul hC (hν' L) (h1 L hL), fun i L hL => ?_⟩
  have h3 : ConvergesInMean 2 ((T.stretch G).volume.restrict L)
      (fun k => (F.stretch G).gradient (w k)) g := convergesInMean_piLp fun i => h2 i L hL
  have h4 := (convergesInMean_top_bilin (ContinuousLinearMap.id ℝ _)
    (memLp_componentMap (V := V) G.inv hL _) h3).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)
  refine convergesInMean_of_le_smul hC (hν' L) (h4.congr (fun k => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_))
  · show G.inv.componentMap V x ((F.stretch G).gradient (w k) x) i = F.deriv i (w k) x
    rw [G.inv.componentMap_apply, F.gradient_stretch, G.components_inv]
    rfl
  · show G.inv.componentMap V x (g x) i = _
    rw [G.inv.componentMap_apply]

theorem MetricBundle.IsLocalJet.stretch {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V}
    (hf : F.IsLocalJet f g) : (F.stretch G).IsLocalJet f (G.components g) := by
  obtain ⟨w, hw, h1, h2⟩ := hf
  obtain ⟨C, hC, hν, -⟩ := G.exists_volume_le hK h
  have hν' (L : Set M) : (T.stretch G).volume.restrict L ≤ (C : ℝ≥0∞) • T.volume.restrict L := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono le_rfl hν
  refine ⟨w, hw, fun L hL => convergesInMean_of_le_smul hC (hν' L) (h1 L hL), fun i L hL => ?_⟩
  have h3 : ConvergesInMean 2 (T.volume.restrict L) (fun k => F.gradient (w k)) g :=
    convergesInMean_piLp fun i => h2 i L hL
  have h4 := (convergesInMean_top_bilin (ContinuousLinearMap.id ℝ _)
    (memLp_componentMap (V := V) G hL _) h3).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)
  refine convergesInMean_of_le_smul hC (hν' L) (h4.congr (fun k => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_))
  · show G.componentMap V x (F.gradient (w k) x) i = (F.stretch G).gradient (w k) x i
    rw [G.componentMap_apply, F.gradient_stretch]
  · show G.componentMap V x (g x) i = _
    rw [G.componentMap_apply]

/-- **Weak gauge transformations** for another metric. -/
theorem QuaternionBundle.IsWeakTransform.of_stretch {F : QuaternionBundle T}
    {A₀ A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}
    (hu : (F.stretch G).IsWeakTransform (G.components A₀) (G.components A) b u) :
    F.IsWeakTransform A₀ A (G.inv.components b) u where
  memLp := by
    obtain ⟨C, hC⟩ := G.inv.exists_enorm_components_le ℍ[ℝ] hK fun x hx => by
      show (G.toFun x)⁻¹ = 1
      rw [h x hx, inv_one]
    obtain ⟨v, -, -, hν⟩ := G.exists_volume_le hK h
    have h1 : MemLp b 2 T.volume := hu.memLp.of_measure_le_smul ENNReal.coe_ne_top hν
    refine h1.of_le_mul (c := C) ?_ (ae_of_all _ fun x => ?_)
    · refine ((ContinuousLinearMap.id ℝ _).aestronglyMeasurable_comp₂
        (stronglyMeasurable_componentMap (V := ℍ[ℝ]) G.inv).aestronglyMeasurable h1.1).congr
          (ae_of_all _ fun x => G.inv.componentMap_apply b x)
    · have h2 := hC b x
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul] at h2
      exact_mod_cast h2
  re_eq_zero x i := by
    rw [G.inv.components_apply]
    exact sum_mem (S := imaginary) fun j _ => imaginary.smul_mem _ (hu.re_eq_zero x j)
  isWeakGauge := by
    refine ⟨hu.isWeakGauge.norm_eq_one, ?_⟩
    have h1 := MetricBundle.IsLocalJet.of_stretch hK h hu.isWeakGauge.isLocalJet
    refine (congrArg (F.IsLocalJet u) (funext fun x => PiLp.ext fun i => ?_)).mp h1
    have h2 (B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
        ∑ j, G.inv.toFun x i j • G.components B x j = B x i :=
      congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) (congrFun (G.components_inv B) x)
    show _ = u x * (A x i + G.inv.components b x i) - A₀ x i * u x
    rw [← h2 A, ← h2 A₀, G.inv.components_apply, G.inv.components_apply]
    simp only [PiLp.add_apply, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_add, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem QuaternionBundle.IsWeakTransform.stretch {F : QuaternionBundle T}
    {A₀ A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} (hu : F.IsWeakTransform A₀ A b u) :
    (F.stretch G).IsWeakTransform (G.components A₀) (G.components A) (G.components b) u where
  memLp := by
    obtain ⟨C, hC⟩ := G.exists_enorm_components_le ℍ[ℝ] hK h
    obtain ⟨v, -, hν, -⟩ := G.exists_volume_le hK h
    have h1 : MemLp b 2 (T.stretch G).volume := hu.memLp.of_measure_le_smul ENNReal.coe_ne_top hν
    refine h1.of_le_mul (c := C) ?_ (ae_of_all _ fun x => ?_)
    · refine ((ContinuousLinearMap.id ℝ _).aestronglyMeasurable_comp₂
        (stronglyMeasurable_componentMap (V := ℍ[ℝ]) G).aestronglyMeasurable h1.1).congr
          (ae_of_all _ fun x => G.componentMap_apply b x)
    · have h2 := hC b x
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul] at h2
      exact_mod_cast h2
  re_eq_zero x i := by
    rw [G.components_apply]
    exact sum_mem (S := imaginary) fun j _ => imaginary.smul_mem _ (hu.re_eq_zero x j)
  isWeakGauge := by
    refine ⟨hu.isWeakGauge.norm_eq_one, ?_⟩
    have h1 := MetricBundle.IsLocalJet.stretch hK h hu.isWeakGauge.isLocalJet
    refine (congrArg ((F.stretch G).IsLocalJet u) (funext fun x => PiLp.ext fun i => ?_)).mp h1
    show _ = u x * (G.components A x i + G.components b x i) - G.components A₀ x i * u x
    simp only [G.components_apply, PiLp.add_apply, smul_sub, smul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]

end FurtherProofs.InstantonKnot
