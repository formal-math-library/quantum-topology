/-
Sections with bounded covariant derivatives off a thin set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeFixing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.LocalJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Union
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.StripSize
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Bounded sections off a thin set

On a Riemannian manifold a section which is smooth off a thin set, with covariant derivatives of all
orders bounded there on compact sets, is a smooth section.  So gauge transformations which carry one
smooth connection to another off a thin set are smooth everywhere.

## Main results

* `FurtherProofs.InstantonKnot.IsThin.exists_isSmooth_of_orderSize`: sections.
* `FurtherProofs.InstantonKnot.IsThin.exists_isSmooth_of_deriv_eq`: gauge transformations.
-/

open Set Manifold Filter Topology MeasureTheory
open scoped Manifold ContDiff Quaternion ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {S : Set M} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {u : M → V}

/-- A section which is smooth off a closed set agrees near each point off it with a smooth one. -/
private theorem exists_isSmooth_near [T2Space M] (hS : IsClosed S)
    (hu : ∀ x ∉ S, F.IsSmoothAt u x) {x : M} (hx : x ∉ S) : ∃ v, F.IsSmooth v ∧ v =ᶠ[𝓝 x] u := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hS.isOpen_compl.mem_nhds hx)
  refine ⟨fun y => χ y • u y, MetricBundle.isSmooth_smul_of_eventually χ.contMDiff ?_ hu, ?_⟩
  · filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhdsSet.2 fun y hy h => hχ h hy]
      with y hy using image_eq_zero_of_notMem_tsupport hy
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]

/-- The bounds for the orders of a section bound those of its covariant derivative. -/
private theorem exists_orderSize_gradient_le
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F.orderSize m u x ≤ C) (m : ℕ)
    (K : Set M) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F.forms.orderSize m (F.gradient u) x ≤ C := by
  obtain ⟨C, hC⟩ := hb (m + 1) K hK
  refine ⟨C, fun x hx hxS => le_trans ?_ (hC x hx hxS)⟩
  rw [MetricBundle.orderSize_succ]
  exact le_add_self

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M]

variable [SigmaCompactSpace M]

/-- A section with bounded covariant derivatives off a thin set is of every Sobolev class. -/
private theorem IsThin.memLoc (hS : IsThin T S) (hu : ∀ x ∉ S, F.IsSmoothAt u x)
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F.orderSize m u x ≤ C) (m : ℕ) :
    F.MemLoc m u := by
  induction m generalizing V with
  | zero => exact (hS.isLocalJet hu (hb 1)).memLoc.of_le zero_le_one
  | succ m ih =>
    exact (hS.isLocalJet hu (hb 1)).memLoc_succ_of_deriv (ih hu hb)
      (ih (fun x hx => (hu x hx).gradient) (exists_orderSize_gradient_le hb))

/-- **Sections with bounded derivatives** off a thin set are smooth. -/
theorem IsThin.exists_isSmooth_of_orderSize (hS : IsThin T S) (hu : ∀ x ∉ S, F.IsSmoothAt u x)
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F.orderSize m u x ≤ C) :
    ∃ v, F.IsSmooth v ∧ ∀ x ∉ S, v x = u x := by
  obtain ⟨v, hv, huv⟩ := MetricBundle.exists_isSmooth_of_forall_memLoc (hS.memLoc hu hb)
  exact ⟨v, hv, fun x hx => (MetricBundle.eqOn_of_ae_eq hS.isClosed.isOpen_compl hu
    (fun y _ => hv.isSmoothAt y) (huv.mono fun y hy _ => hy) hx).symm⟩

/-- **Gauge transformations** between smooth connections off a thin set are smooth. -/
theorem IsThin.exists_isSmooth_of_deriv_eq {F : QuaternionBundle T} (hS : IsThin T S)
    {b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.forms.IsSmooth b) (hc : F.forms.IsSmooth c)
    {g : M → ℍ[ℝ]} (hg : ∀ x ∉ S, F.IsSmoothAt g x) (h1 : ∀ x ∉ S, ‖g x‖ = 1)
    (hd : ∀ i, ∀ x ∉ S, F.deriv i g x = g x * c x i - b x i * g x) :
    ∃ g', F.IsSmooth g' ∧ ∀ x ∉ S, g' x = g x := by
  refine hS.exists_isSmooth_of_orderSize hg fun m K hK => ?_
  induction m with
  | zero =>
    refine ⟨1, fun x _ hx => ?_⟩
    rw [MetricBundle.orderSize_zero, ← ofReal_norm, h1 x hx, ENNReal.ofReal_one, ENNReal.coe_one]
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := hc.exists_orderSize_le_of_isCompact hK m
    obtain ⟨Q', hQ'⟩ := hb.neg.exists_orderSize_le_of_isCompact hK m
    obtain ⟨C, hC⟩ := F.isParallelPairing_mul.forms.exists_orderSize_le m
    obtain ⟨C', hC'⟩ := F.isParallelPairing_mul.flip.forms.exists_orderSize_le m
    refine ⟨1 + (C * P * Q + C' * P * Q'), fun x hxK hx => ?_⟩
    obtain ⟨w, hw, hwg⟩ := exists_isSmooth_near hS.isClosed hg hx
    have h2 : F.gradient g =ᶠ[𝓝 x] fun y => mapForm n (LinearMap.mul ℝ ℍ[ℝ] (w y)) (c y) +
        mapForm n ((LinearMap.mul ℝ ℍ[ℝ]).flip (w y)) (-b y) := by
      filter_upwards [hwg, hS.isClosed.isOpen_compl.mem_nhds hx] with y hy hyS
      refine PiLp.ext fun i => (hd i y hyS).trans ?_
      simp [hy, sub_eq_add_neg]
    have h3 (i : ℕ) (hi : i ≤ m) : F.orderSize i w x ≤ P * 1 ^ i := by
      rw [one_pow, mul_one, MetricBundle.orderSize_congr_of_eventuallyEq i hwg]
      exact (MetricBundle.orderSize_le_orderSize hi).trans (hP x hxK hx)
    have h4 := hC w c hw hc x 1 P Q le_rfl h3 fun i hi => by
      rw [one_pow, mul_one]
      exact (MetricBundle.orderSize_le_orderSize hi).trans (hQ x hxK)
    have h5 := hC' w _ hw hb.neg x 1 P Q' le_rfl h3 fun i hi => by
      rw [one_pow, mul_one]
      exact (MetricBundle.orderSize_le_orderSize hi).trans (hQ' x hxK)
    rw [one_pow, mul_one] at h4 h5
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_congr_of_eventuallyEq m h2,
      ← ofReal_norm, h1 x hx, ENNReal.ofReal_one]
    push_cast
    exact add_le_add le_rfl ((MetricBundle.orderSize_add_le m
      (F.isParallelPairing_mul.forms.isSmooth hw hc)
      (F.isParallelPairing_mul.flip.forms.isSmooth hw hb.neg) x).trans (add_le_add h4 h5))

end FurtherProofs.InstantonKnot
