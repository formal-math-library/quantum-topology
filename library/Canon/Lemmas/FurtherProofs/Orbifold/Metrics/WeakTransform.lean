/-
Weak gauge transformations for another Riemannian metric on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.WeakTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Embedding
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Minimiser

/-!
# Weak gauge transformations for another metric

Let two Riemannian metrics on an orbifold be equal off a compact set.  The sections of local class
`L²_1` and the weak gauge transformations for the second metric are those for the first one.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.stretch`,
  `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.of_stretch`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakTransform.stretch`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsWeakTransform.of_stretch`: weak gauge
  transformations.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (convergesInMean_of_le_smul convergesInMean_piLp convergesInMean_top_bilin
  imaginary)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {G : T.Stretch} [MeasurableSpace X]
  [BorelSpace X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The change of the components of one-forms is measurable. -/
private theorem stronglyMeasurable_componentMap (G : T.Stretch) :
    StronglyMeasurable (G.componentMap V) := by
  rw [funext fun x => G.componentMap_eq_sum V x]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _
    fun j _ => (G.stronglyMeasurable_apply i j).smul stronglyMeasurable_const

/-- The change of the components of one-forms is bounded on compact sets. -/
private theorem memLp_componentMap [T2Space X] (G : T.Stretch) {L : Set X} (hL : IsCompact L)
    (μ : Measure X) : MemLp (G.componentMap V) ∞ (μ.restrict L) := by
  obtain ⟨C, hC⟩ := G.exists_abs_le hL
  refine memLp_top_of_bound (f := G.componentMap V)
    (stronglyMeasurable_componentMap G).aestronglyMeasurable (√n * (n * max C 0)) ?_
  filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
  exact G.norm_componentMap_le (le_max_right _ _) fun i j => (hC x hx i j).trans (le_max_left _ _)

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space X] {F : MetricBundle T V}
  {K : Set X} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- **Sections of local class `L²_1`** for another metric. -/
theorem MetricBundle.IsLocalJet.of_stretch {f : X → V} {g : X → PiLp 2 fun _ : Fin n => V}
    (hf : (F.stretch G).IsLocalJet f g) : F.IsLocalJet f (G.inv.components g) := by
  obtain ⟨w, hw, h1, h2⟩ := hf
  obtain ⟨C, hC, -, hν⟩ := G.exists_volume_le hK h
  have hν' (L : Set X) : T.volume.restrict L ≤ (C : ℝ≥0∞) • (T.stretch G).volume.restrict L := by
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

theorem MetricBundle.IsLocalJet.stretch {f : X → V} {g : X → PiLp 2 fun _ : Fin n => V}
    (hf : F.IsLocalJet f g) : (F.stretch G).IsLocalJet f (G.components g) := by
  obtain ⟨w, hw, h1, h2⟩ := hf
  obtain ⟨C, hC, hν, -⟩ := G.exists_volume_le hK h
  have hν' (L : Set X) : (T.stretch G).volume.restrict L ≤ (C : ℝ≥0∞) • T.volume.restrict L := by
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
    {A₀ A b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : X → ℍ[ℝ]}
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
    have h2 (B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
        ∑ j, G.inv.toFun x i j • G.components B x j = B x i :=
      congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) (congrFun (G.components_inv B) x)
    show _ = u x * (A x i + G.inv.components b x i) - A₀ x i * u x
    rw [← h2 A, ← h2 A₀, G.inv.components_apply, G.inv.components_apply]
    simp only [PiLp.add_apply, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_add, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem QuaternionBundle.IsWeakTransform.stretch {F : QuaternionBundle T}
    {A₀ A b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : X → ℍ[ℝ]} (hu : F.IsWeakTransform A₀ A b u) :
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

end FurtherProofs.Orbifold
