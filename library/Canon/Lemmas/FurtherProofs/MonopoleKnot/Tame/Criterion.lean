/-
A criterion for tame perturbations: gradients that are integrals of expressions in smoothing
operators.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SuperposedMap

/-!
# A criterion for tame perturbations

Let the gradient `q` of a gauge invariant function of pairs be an integral of expressions in
smoothing operators.  Then all estimates of a tame perturbation hold that concern Sobolev spaces of
order at least two on the cylinder, those of negative order, and those on a slice.

## Main results

* `FurtherProofs.MonopoleKnot.IsSuperposition.isTame`: the criterion.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {j k : ℕ}
include he

section Superposition

variable [T2Space Y] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L]
  [FiniteDimensional ℝ L] [BorelSpace L] {m : Measure L} [IsFiniteMeasureOnCompacts m] {K : Set L}

/-- **The derivatives of the map extend to the Sobolev completions** on the cylinder. -/
theorem IsSuperposition.extendsContinuously (hq : IsSuperposition e m K q) (hK : IsCompact K)
    (hjk : j ≤ k) (hk : 2 ≤ k) (n : ℕ) : ExtendsContinuously e q k
      (fun i : Fin n => pathNormNat e (if (i : ℕ) = 0 then j else k))
      (pathNormNat e (if n = 0 then k else j)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => hq.eventually_norm_sub_le he hK (isScale_cylinder he)
    (isSobolevNorm_cylinder he) hjk hk n hz hc hε⟩
  obtain ⟨C, hC⟩ := hq.exists_norm_le he hK (isScale_cylinder he) (isSobolevNorm_cylinder he) hjk hk
    n (pathNormNat e k z)
  exact ⟨C, fun h hh => (hC z z h hz hz hh le_rfl le_rfl).1⟩

/-- **The derivatives of the map are bounded on a slice.** -/
theorem IsSuperposition.exists_fieldNorm_le (hq : IsSuperposition e m K q) (hK : IsCompact K)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : ∃ C : ℝ, ∀ h, IsSmoothField h →
      fieldNorm e 1 (fieldDerivative q ![h] x) ≤ C * fieldNorm e 1 h := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (sliceMeasure e) := by unfold sliceMeasure; infer_instance
  obtain ⟨C, hC⟩ := hq.exists_norm_le he hK (isScale_slice he) (isSobolevNorm_slice he)
    (le_refl 1) le_rfl 1 (fieldNorm e 1 x)
  refine ⟨C, fun h hh => ?_⟩
  have h1 := (hC (fun _ => x) (fun _ => x) (fun _ _ => h) (isSmoothFamily_const hx)
    (isSmoothFamily_const hx) (fun _ => isSmoothFamily_const hh) le_rfl le_rfl).1
  simpa [slicewiseDerivative, Matrix.vec_single_eq_const] using h1

/-- **The derivatives of the map are continuous on a slice.** -/
theorem IsSuperposition.eventually_fieldNorm_le (hq : IsSuperposition e m K q) (hK : IsCompact K)
    (n : ℕ) {x : ℕ → MonopoleFloer.Field Y} (hx : ∀ i, IsSmoothField (x i))
    (hc : Filter.Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x p.1 - x p.2)) Filter.atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ × ℕ in Filter.atTop, ∀ h : Fin n → MonopoleFloer.Field Y,
      (∀ i, IsSmoothField (h i)) → fieldNorm e 1
        (fieldDerivative q h (x p.1) - fieldDerivative q h (x p.2)) ≤
          ε * ∏ i, fieldNorm e 1 (h i) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (sliceMeasure e) := by unfold sliceMeasure; infer_instance
  filter_upwards [hq.eventually_norm_sub_le he hK (isScale_slice he) (isSobolevNorm_slice he)
    (le_refl 1) le_rfl n (z := fun i _ => x i) (fun i => isSmoothFamily_const (hx i)) hc hε]
    with p hp h hh
  simpa [slicewiseDerivative] using hp (fun i _ => h i) fun i => isSmoothFamily_const (hh i)

variable {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **A criterion for tame perturbations.**  The gradient of a gauge invariant function which is an
integral of expressions in smoothing operators is tame if it is continuous in the norm of order one
on the cylinder, grows at most linearly and is bounded in covariant norms. -/
theorem IsSuperposition.isTame (hq : IsSuperposition e m K q) (hK : IsCompact K)
    {f : MonopoleFloer.Field Y → ℝ} (hf : IsGradientOf e f q)
    (hg : ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x)
    (h1 : ExtendsContinuously e q 1 (fun _ : Fin 0 => pathNormNat e 1) (pathNormNat e 1))
    (hl : ∃ C : ℝ, ∀ x, IsSmoothField x →
      fieldNorm e 0 (q x) ≤ C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1))
    (hc : ∀ (c₀ : ℝ → Y → ℝ) (a₀ : ℝ → Y → Fin 3 → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => a₀ p.1 p.2) →
      ∃ μ : ℝ → ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
        IsSmoothFamily z →
        √(covariantNormSq he u c (fun t => (z t).1) fun t => q (z t)) ≤
          μ √(covariantNormSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) +
            functionNormSq e (c - c₀))) :
    IsTame he u q := by
  have h0 : ∀ x : MonopoleFloer.Field Y, fieldNorm e 0 x ≤ fieldNorm e 1 x := fun x =>
    Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by simp))
      fun l _ _ => integral_nonneg fun y => add_nonneg (derivNormSq_nonneg _ _ _)
        (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))
  have hk : ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      ExtendsContinuously e q k (fun _ : Fin n => pathNormNat e k) (pathNormNat e k) :=
    fun k hk n => by simpa using hq.extendsContinuously he hK (le_refl k) hk n
  have hj : ∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, j ≤ k → ∀ n : ℕ, ExtendsContinuously e q k
      (Fin.cons (pathNormNat e j) fun _ : Fin n => pathNormNat e k) (pathNormNat e j) :=
    fun k hk j hjk n => by
    have h2 := hq.extendsContinuously he hK hjk hk (n + 1)
    have h3 : (fun i : Fin (n + 1) => pathNormNat e (if (i : ℕ) = 0 then j else k)) =
        Fin.cons (pathNormNat e j) fun _ : Fin n => pathNormNat e k :=
      funext fun i => by cases i using Fin.cases <;> simp
    simpa only [h3, Nat.succ_ne_zero, if_false] using h2
  refine ⟨⟨f, hg, hf⟩, hq.isSmoothMap he hK, hk, fun j hj1 => ?_, hj,
    fun k hk j hjk n => hf.extendsContinuously_dual he (hq.isSmoothMap he hK) (hj k hk j hjk n), hl,
    hc, fun x hx hx1 => ?_, fun x hx => ?_, fun x hx hx1 ε hε => ?_⟩
  · rcases hj1.eq_or_lt with rfl | hj1
    exacts [h1, hk j hj1 0]
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hq.eventually_fieldNorm_le he hK 0 hx hx1 (half_pos hε)] with p hp
    have h2 := hp Fin.elim0 fun i => i.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h2
    rw [Real.dist_0_eq_abs, abs_of_nonneg (show 0 ≤ fieldNorm e 0 _ from Real.sqrt_nonneg _)]
    exact ((h0 _).trans h2).trans_lt (half_lt_self hε)
  · obtain ⟨C, hC⟩ := hq.exists_fieldNorm_le he hK hx
    exact ⟨C, fun h hh => (h0 _).trans (hC h hh)⟩
  · filter_upwards [hq.eventually_fieldNorm_le he hK 1 hx hx1 hε] with p hp h hh
    have h2 := hp ![h] fun i => by simpa using hh
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h2
    exact (h0 _).trans h2

end Superposition

end FurtherProofs.MonopoleKnot
