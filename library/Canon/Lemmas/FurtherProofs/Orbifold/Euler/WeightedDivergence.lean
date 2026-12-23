/-
Functions of the time on the ends of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateTime

/-!
# Functions of the time on ends of orbifolds

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.gradient_map`: the gradient of a function of the time.
* `FurtherProofs.Orbifold.IsEndSystem.integral_eq_sum`: the integral of a function which vanishes
  before the ends.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (cylinderFrame frameDeriv_cylinderFrame_succ frameDeriv_cylinderFrame_zero)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- The gradient of a function which depends on the time only on an end. -/
theorem MetricFrame.End.gradient_map (e : T.End J) {φ : M → ℝ} {f : ℝ → ℝ}
    (hf : ∀ p ∈ e.map.source, φ (e.map p) = f p.1) {p : ℝ × e.Slice} (hp : p ∈ e.map.source)
    (hφ : IsDiffFunctionAt I φ (e.map p)) {t : ℝ} (ht : HasDerivAt f t p.1) :
    (trivial T ℝ).gradient φ (e.map p) = EuclideanSpace.single 0 t := by
  have h1 : φ ∘ e.map =ᶠ[𝓝 p] fun q => f q.1 := by
    filter_upwards [e.map.open_source.mem_nhds hp] with q hq using hf q hq
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × Cover J e.Slice => f q.1)
      (p.1, lift p.2) :=
    (ht.differentiableAt.mdifferentiableAt).comp (p.1, lift p.2) mdifferentiableAt_fst
  have h3 (i : Fin (n + 1)) : T.frameDeriv i φ (e.map p) = Manifold.frameDeriv
      (cylinderFrame e.frame.cover.frame) i (fun q => f q.1) (p.1, lift p.2) := by
    rw [← e.isIdentification.frameDeriv_comp hp i hφ, MetricFrame.frameDeriv_congr _ _ h1]
    rfl
  ext i
  rw [gradient_apply, deriv_trivial, h3]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [frameDeriv_cylinderFrame_zero h2]
    simpa using ht.deriv
  · rw [frameDeriv_cylinderFrame_succ h2]
    simpa using Manifold.frameDeriv_fun_const e.frame.cover.frame i (f p.1) (lift p.2)

/-- The time on some of the ends, on each of the ends. -/
theorem IsEndSystem.lateTimeOn_map_eq (h : IsEndSystem τ Φ) (S : Set κ) {k : κ}
    {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) : lateTimeOn τ Φ S ((Φ k).map p) =
      S.indicator 1 k * (lateTime ((Φ k).sign * p.1 - 1) + 1) - 1 := by
  by_cases hk : k ∈ S
  · rw [h.lateTimeOn_map hk hp, indicator_of_mem hk, Pi.one_apply, one_mul, add_sub_cancel_right]
  · rw [lateTimeOn, indicator_of_notMem, indicator_of_notMem hk, zero_mul]
    intro h1
    obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h1
    exact disjoint_left.1 (h.disjoint (ne_of_mem_of_not_mem hl hk)) hl' ((Φ k).map.map_source hp)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E']

/-- The integral of a function which vanishes before the ends. -/
theorem IsEndSystem.integral_eq_sum [J.Boundaryless] [I.Boundaryless] [Fintype κ]
    (h : IsEndSystem τ Φ) {f : M → ℝ}
    (hf : Integrable f T.volume)
    (h0 : ∀ x, τ x ≤ 0 → f x = 0) : ∫ x, f x ∂T.volume =
      ∑ k, ∫ p, (Φ k).pull f p ∂((volume : Measure ℝ).prod (Φ k).frame.volume) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | 0 < τ x}) fun x hx =>
    h0 x (not_lt.1 hx), h.setIntegral_eq_sum hf]
  simp only [MetricFrame.volume_cylinder]

end FurtherProofs.Orbifold
