/-
The numbers of a closed four-manifold for the metrics of a path.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CarriedBivector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.PathNumbers

/-!
# The numbers along a path of metrics

The charge of a bundle over a closed four-manifold is less than one.  Its numbers are the same for
two metrics, if for all metrics on a path between them the anti-self-dual connections are regular.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.areHomologous_carryBivector`: the same surface
  for two metrics.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasNumbers.of_metrics`: the numbers.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}

omit [T2Space M] in
/-- **The same surface** for two metrics. -/
theorem MetricFrame.Stretch.areHomologous_carryBivector (G : T.Stretch) :
    G.AreHomologous β (T.carryBivector (T.stretch G) β) := by
  refine ⟨0, ⟨MetricBundle.isSmooth_zero, .zero, fun x i j k => by simp, fun x i j k => by simp⟩,
    fun c _ => (T.integral_carryBivector_stretch G fun x i k => c x i k).trans ?_⟩
  have h (x : M) : (MetricBundle.trivial T ℝ).forms.forms.divergence 0 x = 0 :=
    Finset.sum_eq_zero fun i _ => congrFun (congrArg (·.ofLp)
      ((MetricBundle.trivial T ℝ).forms.forms.forms.deriv_eq_zero_of_notMem_tsupport (f := 0) i
        (by simp [tsupport]))) i
  simp [h]

variable {F : QuaternionBundle T}

/-- The equations of anti-self-duality for the metrics of a smooth family. -/
private def metricFamily {G : ℝ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (F : QuaternionBundle T) : Family F ℝ where
  metric := G
  isSmoothFamily_metric := hG
  core := univ
  isCompact_core := isCompact_univ
  metric_eq_one _ _ h := (h trivial).elim
  fixedTerm := 0
  Index := Empty
  localTerm := Empty.elim
  hasCompactDomain := Empty.rec
  support_subset := Empty.rec
  coefficient := Empty.elim
  contDiff_coefficient := Empty.rec
  isSeparated _ _ := .inr (.of_forall fun _ => ⟨id, Empty.rec⟩)

/-- **The numbers in other orthonormal frames** are the same. -/
theorem QuaternionBundle.HasNumbers.stretch {G : T.Stretch}
    (hG : ∀ x, G.toFun x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hβ : IsClosedBivector T β)
    {p q : ℝ} (h : F.HasNumbers β p q) :
    (F.stretch G).HasNumbers (T.carryBivector (T.stretch G) β) p q := by
  have h1 : (T.stretch G).IsIsometry T (.refl M) :=
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨_, hG x, fun i => by
      show mfderiv I I id x (∑ l, G.toFun x i l • T.frame l x) = _
      rw [mfderiv_id]
      rfl⟩⟩
  refine .of_isEquivalence
    (F.isEquivalence_stretch isCompact_univ fun _ h => (h (mem_univ _)).elim) h1
    hβ (hβ.carryBivector (T.isPositive_stretch G).symm) (fun x k l => ?_) h
  refine Eq.trans ?_ (h1.carryBivector_apply x k l)
  rw [MetricFrame.carryBivector_carryBivector, MetricFrame.carryBivector_self]
  rfl

/-- **The numbers for the metrics of a path** are the same. -/
theorem QuaternionBundle.HasNumbers.of_metrics [ConnectedSpace M] {G : ℝ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (hT : ∀ k, T.source k ≠ univ)
    (hq : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * π ^ 2)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A, (F.stretch (G s)).IsSolution 0 A →
      (0 : Perturbation (F.stretch (G s))).IsRegularPoint 4 A) (hβ : IsClosedBivector T β) {p q : ℝ}
    (h : (F.stretch (G 0)).HasNumbers (T.carryBivector (T.stretch (G 0)) β) p q) :
    (F.stretch (G 1)).HasNumbers (T.carryBivector (T.stretch (G 1)) β) p q := by
  have hterm (l : ℝ) : (metricFamily hG F).term l = 0 := funext₂ fun _ _ => add_zero _
  have hc (s : ℝ) := hβ.carryBivector (T.isPositive_stretch (G s)).symm
  have h0 (l : ℝ) : (0 : Perturbation (F.stretch (G l))).toFun =
      ((metricFamily hG F).rebase l).term l :=
    funext fun B => (congrFun (hterm l) ((G l).inv.components B)).symm
  let c (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)
  have hcs : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine Perturbation.HasNumbers.of_path (P := metricFamily hG F) (c := c) (hc := hcs) (l₀ := 0)
    (l₁ := 1) Perturbation.hasSmoothBounds_zero.isSmoothTerm Empty.rec
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun t ht => Real.smoothTransition.one_of_one_le (by linarith)) (fun t _ A hA => ?_)
    (fun t _ => Family.isProperAt_of_charge_lt hterm hT hq _) hβ (hc 0) (hc 1)
    (G 0).areHomologous_carryBivector (G 1).areHomologous_carryBivector (h0 0) (h0 1) h
  have h1 := Family.exists_hasGap_and_surjective (P := (metricFamily hG F).comp hcs) (l := t)
    (k := 4) (hterm (c t)) (hreg (c t) ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩) hA
  rwa [finrank_self] at h1

end FurtherProofs.InstantonKnot
