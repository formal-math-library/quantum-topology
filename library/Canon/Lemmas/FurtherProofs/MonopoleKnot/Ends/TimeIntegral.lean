/-
Integrals of functions over the time on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Curves

/-!
# Integrals over the time on ends

A smooth function which vanishes off the ends has a primitive in the direction of the time.  On
compact sets the derivatives of the primitive are bounded by those of the function.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.gradient_map`: the gradient of the time.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_primitive`: the primitive.
* `FurtherProofs.InstantonKnot.IsEndSystem.orderSize_le_of_hasDerivAt`: the bound.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End (𝓡 3)} (h : IsEndSystem τ Φ)
include h

omit [FiniteDimensional ℝ E] in
/-- **The gradient of the time** on an end. -/
theorem gradient_map {k : κ} {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) :
    (MetricBundle.trivial T ℝ).gradient τ ((Φ k).map p) = EuclideanSpace.single 0 (Φ k).sign := by
  have h1 : τ ∘ (Φ k).map =ᶠ[𝓝 p] fun q => (Φ k).sign * q.1 := by
    filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq using h.apply_map k q hq
  refine PiLp.ext fun i => (MetricBundle.deriv_trivial i τ _).trans
    (((Φ k).isIdentification.frameDeriv_comp hp i
      (h.contMDiff.mdifferentiableAt (by simp))).symm.trans ?_)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) (fun q => (Φ k).sign * q.1) p :=
    (contMDiff_const.mul contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  rw [frameDeriv, h1.mfderiv_eq]
  show frameDeriv (cylinderFrame (Φ k).frame.frame) i (fun q => (Φ k).sign * q.1) p = _
  refine Fin.cases ((frameDeriv_cylinderFrame_zero h2).trans (by simp)) (fun i => ?_) i
  exact (frameDeriv_cylinderFrame_succ h2 i).trans
    (frameDeriv_fun_const (Φ k).frame.frame i ((Φ k).sign * p.1) p.2)

variable {R : ℝ} (hR : 0 < R) {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) (h0 : ∀ x, τ x ≤ R → a x = 0)
include hR ha h0

omit [FiniteDimensional ℝ E] in
/-- **Primitives.**  A function which vanishes off the ends is the derivative of such a function in
the direction of the time. -/
theorem exists_primitive : ∃ ξ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ξ ∧ (∀ x, τ x ≤ R → ξ x = 0) ∧
    ∀ k, ∀ p ∈ (Φ k).map.source, HasDerivAt (fun t => ξ ((Φ k).map (t, p.2)))
      ((Φ k).sign * a ((Φ k).map p)) p.1 := by
  let f (k : κ) : ℝ × (Φ k).Slice → ℝ := (Φ k).pull a
  have h0' (k : κ) : ∀ p ∈ (Φ k).map.source, (Φ k).sign * p.1 ≤ R → a ((Φ k).map p) = 0 :=
    fun p hp hpR => h0 _ ((h.apply_map k p hp).trans_le hpR)
  have hf (k : κ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (f k) :=
    MetricBundle.isSmooth_trivial.1 (MetricFrame.End.isSmooth_pull (Φ k).isIdentification.trivial
      (MetricBundle.isSmooth_trivial.2 ha) hR (h0' k))
  have hf0 (k : κ) (p : ℝ × (Φ k).Slice) (hp : (Φ k).sign * p.1 ≤ R) : f k p = 0 := by
    by_cases hp' : p ∈ (Φ k).map.source
    · exact (MetricFrame.End.pull_apply a hp').trans (h0' k p hp' hp)
    · exact indicator_of_notMem hp' _
  let Ξ (k : κ) (p : ℝ × (Φ k).Slice) : ℝ :=
    (Φ k).sign * (p.1 * ∫ s in (0 : ℝ)..1, f k (p.1 * s, p.2))
  have hΞ (k : κ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (Ξ k) :=
    contMDiff_const.mul (contMDiff_fst.mul (MonopoleKnot.contMDiff_integral_scaled (hf k)))
  have hΞ0 (k : κ) (p : ℝ × (Φ k).Slice) (hp : (Φ k).sign * p.1 ≤ R) : Ξ k p = 0 := by
    have h1 : EqOn (fun s => f k (p.1 * s, p.2)) 0 (uIcc 0 1) := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      refine hf0 k _ ?_
      show (Φ k).sign * (p.1 * s) ≤ R
      nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_right hp hs.1]
    show (Φ k).sign * (p.1 * _) = 0
    rw [intervalIntegral.integral_congr h1]
    simp
  have hΞ' (k : κ) (t : ℝ) (y : (Φ k).Slice) :
      HasDerivAt (fun t => Ξ k (t, y)) ((Φ k).sign * f k (t, y)) t := by
    have h1 : Continuous fun s => f k (s, y) :=
      (hf k).continuous.comp (continuous_id.prodMk continuous_const)
    refine HasDerivAt.const_mul _ ((intervalIntegral.integral_hasDerivAt_right
      (h1.intervalIntegrable 0 t) (h1.stronglyMeasurableAtFilter _ _)
        h1.continuousAt).congr_of_eventuallyEq (.of_forall fun t => ?_))
    simpa using intervalIntegral.smul_integral_comp_mul_left (f := fun s => f k (s, y)) (a := 0)
      (b := 1) (c := t)
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply Ξ
  let ξ : M → ℝ := {x | 0 < τ x}.indicator v
  have hξ (k : κ) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) : ξ ((Φ k).map p) = Ξ k p := by
    refine (indicator_of_mem ?_ _).trans (hv k p hp)
    exact ((h.apply_map k p hp).symm ▸ ((Φ k).mem_source_map p).1 hp :)
  have hξ0 (x : M) (hx : τ x ≤ R) : ξ x = 0 := by
    rcases le_or_gt (τ x) 0 with hx' | hx'
    · exact indicator_of_notMem (show x ∉ {x | 0 < τ x} from not_lt.2 hx') _
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx'
      rw [hξ k hp, hΞ0 k p ((h.apply_map k p hp).symm.trans_le hx)]
  refine ⟨ξ, fun x => ?_, hξ0, fun k p hp => ?_⟩
  · rcases lt_or_ge (τ x) R with hx | hx
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      exact hξ0 y (le_of_lt hy)
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (hR.trans_le hx)
      refine MetricBundle.isSmoothAt_trivial.1
        (((Φ k).isIdentification.trivial.isSmoothAt_comp_iff hp).1
          (MetricBundle.isSmoothAt_trivial.2 (((hΞ k) p).congr_of_eventuallyEq ?_)))
      filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq using hξ k hq
  · have h1 := hΞ' k p.1 p.2
    rw [show f k (p.1, p.2) = a ((Φ k).map p) from MetricFrame.End.pull_apply a hp] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(Continuous.prodMk_left p.2).continuousAt.preimage_mem_nhds
      ((Φ k).map.open_source.mem_nhds hp)] with t ht using hξ k ht

/-- **The derivatives of a primitive** are bounded by those of the function. -/
theorem orderSize_le_of_hasDerivAt {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ)
    (hξ0 : ∀ x, τ x ≤ R → ξ x = 0) (hd : ∀ k, ∀ p ∈ (Φ k).map.source, HasDerivAt
      (fun t => ξ ((Φ k).map (t, p.2))) ((Φ k).sign * a ((Φ k).map p)) p.1) (m : ℕ) {B : ℝ}
    {C : ℝ≥0∞} (hC : ∀ x, τ x ≤ B → (MetricBundle.trivial T ℝ).orderSize m a x ≤ C) {x : M}
    (hx : τ x ≤ B) : (MetricBundle.trivial T ℝ).orderSize m ξ x ≤ ENNReal.ofReal B * C := by
  rcases lt_or_ge (τ x) R with hxR | hxR
  · have h1 : ξ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hxR] with y hy
      exact hξ0 y (le_of_lt hy)
    rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (notMem_tsupport_iff_eventuallyEq.2 h1)]
    exact zero_le
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := h.exists_map_eq (hR.trans_le hxR)
  have hτ := h.apply_map k _ hp
  have h0' {f : M → ℝ} (hf : ∀ x, τ x ≤ R → f x = 0) : ∀ p ∈ (Φ k).map.source,
      (Φ k).sign * p.1 ≤ R → f ((Φ k).map p) = 0 :=
    fun p hp hpR => hf _ ((h.apply_map k p hp).trans_le hpR)
  have hs {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, τ x ≤ R → f x = 0) :
      (MetricBundle.trivial (Φ k).frame ℝ).cylinder.IsSmooth ((Φ k).pull f) :=
    MetricBundle.cylinder_trivial (T := (Φ k).frame) (V := ℝ) ▸ MetricFrame.End.isSmooth_pull
      (Φ k).isIdentification.trivial (MetricBundle.isSmooth_trivial.2 hf) hR (h0' hf0)
  have hm {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {p : ℝ × (Φ k).Slice}
      (hp : p ∈ (Φ k).map.source) : (MetricBundle.trivial (Φ k).frame ℝ).cylinder.orderSize m
        ((Φ k).pull f) p = (MetricBundle.trivial T ℝ).orderSize m f ((Φ k).map p) := by
    rw [MetricBundle.cylinder_trivial, MetricBundle.orderSize_congr_of_eventuallyEq m
      (MetricFrame.End.pull_eventuallyEq f hp)]
    exact (Φ k).isIdentification.trivial.orderSize_comp m hp
      ((MetricBundle.isSmooth_trivial.2 hf).isSmoothAt _)
  have hz {f : M → ℝ} (hf0 : ∀ x, τ x ≤ R → f x = 0) {p : ℝ × (Φ k).Slice}
      (hp : (Φ k).sign * p.1 < R) : (MetricBundle.trivial (Φ k).frame ℝ).cylinder.orderSize m
        ((Φ k).pull f) p = 0 :=
    MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (notMem_tsupport_iff_eventuallyEq.2
      (MetricFrame.End.pull_eventuallyEq_zero (h0' hf0) hp))
  -- the derivative of the primitive in the direction of the time
  have hd' : (fun p => _root_.deriv (fun r => (Φ k).pull ξ (r, p.2)) p.1) =
      fun p => (Φ k).sign * (Φ k).pull a p := funext fun p => by
    by_cases hp : p ∈ (Φ k).map.source
    · rw [MetricFrame.End.pull_apply a hp, ← (hd k p hp).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(Continuous.prodMk_left p.2).continuousAt.preimage_mem_nhds
        ((Φ k).map.open_source.mem_nhds hp)] with r hr using MetricFrame.End.pull_apply ξ hr
    · have h1 : (Φ k).sign * p.1 < R :=
        (not_lt.1 fun h1 => hp (((Φ k).mem_source_map p).2 h1)).trans_lt hR
      have h2 : (fun r => (Φ k).pull ξ (r, p.2)) =ᶠ[𝓝 p.1] fun _ => 0 :=
        (Continuous.prodMk_left p.2).continuousAt.eventually
          (MetricFrame.End.pull_eventuallyEq_zero (h0' hξ0) h1)
      rw [h2.deriv_eq, deriv_const, show (Φ k).pull a p = 0 from indicator_of_notMem hp _, mul_zero]
  rw [← hm hξ hp]
  refine ((MetricBundle.trivial (Φ k).frame ℝ).orderSize_cylinder_le m (hs hξ hξ0) 0 t y).trans ?_
  have hR' : (Φ k).sign * (0 : ℝ) < R := (mul_zero _).trans_lt hR
  rw [hz hξ0 (p := (0, y)) hR', zero_add, hd']
  have ht : |t| ≤ B := by
    rw [← one_mul |t|, ← (Φ k).abs_sign, ← abs_mul, ← hτ, abs_of_pos (hR.trans_le hxR)]
    exact hx
  have hC' (r : ℝ) (hr : r ∈ uIoc 0 t) : (MetricBundle.trivial (Φ k).frame ℝ).cylinder.orderSize m
      (fun p => (Φ k).sign * (Φ k).pull a p) (r, y) ≤ C := by
    have h1 : IsParallel (MetricBundle.trivial (Φ k).frame ℝ).cylinder
        (MetricBundle.trivial (Φ k).frame ℝ).cylinder ((Φ k).sign • LinearMap.id (M := ℝ)) := by
      rw [MetricBundle.cylinder_trivial]
      exact ⟨fun _ _ => rfl, fun _ _ _ => (map_zero _).symm⟩
    refine (h1.orderSize_le (fun v => ?_) m (hs ha h0) (r, y)).trans ?_
    · show ‖(Φ k).sign * v‖ ≤ ‖v‖
      rw [norm_mul, Real.norm_eq_abs, (Φ k).abs_sign, one_mul]
    · by_cases hr' : (r, y) ∈ (Φ k).map.source
      · rw [hm ha hr']
        refine hC _ ((h.apply_map k _ hr').trans_le ((le_abs_self _).trans ?_))
        rw [abs_mul, (Φ k).abs_sign, one_mul]
        exact le_trans (by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hr)) ht
      · rw [hz h0 ((not_lt.1 fun h1 => hr' (((Φ k).mem_source_map _).2 h1)).trans_lt hR)]
        exact zero_le
  refine (setLIntegral_mono' measurableSet_uIoc hC').trans ?_
  rw [setLIntegral_const, Real.volume_uIoc, sub_zero, mul_comm]
  gcongr

end IsEndSystem

end FurtherProofs.InstantonKnot
