/-
Critical connections near one of their bundle are, after gauge, near it with all derivatives.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugedQuotients
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.GaugeAnalysis.CritFinite.PerturbationClauses
import Canon.Lemmas.GaugeAnalysis.CritFinite.QuotientBootstrap

/-!
# Regularity of differences of critical connections

Let critical connections of one marked bundle differ from a critical connection by `O(δ)` on the
half cubes of a cover by patches, with `δ` tending to zero.  In axial gauges the differences are
then `O(δ)` with all derivatives.  Hence automorphisms compatible with the marking carry the
connections to critical connections whose differences from the limit are `O(δ)` with all
derivatives in the fixed frames of the patches.

## Main results

* `GaugeAnalysis.mem_criticalSet_carriedForm`: critical connections are carried to critical ones.
* `GaugeAnalysis.exists_gauge_quotient_bounded`: the regularity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb Gauge.RadialGauge
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Critical connections are carried to critical connections.** -/
theorem mem_criticalSet_carriedForm [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
    {g : BifoldMetric A} {π : Perturbation A U w} {P Q : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))} {B : FrameOneForm A}
    {τ : FrameZeroForm A} (hB : B ∈ criticalForms g π L) (hτ : P.IsBundleIso Q τ)
    (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) :
    Marking.carriedForm τ B ∈ criticalForms g π L' := by
  have hB' := Marking.isConnection_carriedForm hτ hB.1
  have hcar := Marking.carries_carriedForm (B := B) hτ
  refine ⟨hB', fun i x hx => funext fun μ => ?_⟩
  have hF : ∀ μ ν, curvature (Marking.carriedForm τ B) i x μ ν =
      τ i x * curvature B i x μ ν * star (τ i x) := fun μ ν => by
    rw [← curvature_mul_of_carries hτ.1 hB.1.1 hB'.1 hcar hx μ ν, mul_assoc,
      mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]
  have h0 : starTwo g (curvature B) i x μ + π.gradient g L B i x μ = 0 :=
    congrFun (hB.2 i x hx) μ
  show starTwo g (curvature (Marking.carriedForm τ B)) i x μ +
    π.gradient g L' (Marking.carriedForm τ B) i x μ = 0
  rw [starTwo_conj g hF μ, gradient_eq_conjForm π g hτ hcar hB.1 hB' hL, conjForm, ← add_mul,
    ← mul_add, h0, mul_zero, zero_mul]

variable {U w : Set M} {A : BifoldAtlas 3 I M (∅ : Set M)} {Q : BifoldBundle A}
  {g : BifoldMetric A} {π : Perturbation A U w} {s : Finset (Patch A)}
  (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
  (h : IsTamePerturbation g π (s : Set (Patch A)))
  {L : SpinLift Q (U \ (∅ ∪ w))} {B : FrameOneForm A} (hB : B ∈ criticalForms g π L)
  {B' : ℕ → FrameOneForm A} (hB' : ∀ n, B' n ∈ criticalForms g π L)
  {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
  (hbd : ∀ n, IsPatchBound (s : Set (Patch A)) (B' n - B) (δ n))

include hcov h hB hB' hδ hbd

omit [IsManifold I ∞ M] in
/-- **Differences in axial gauges** are bounded by the scale with all derivatives. -/
theorem isBoundedFamily_gauged_quotient {u : Patch A → Coord 3 → End3}
    {u' : ℕ → Patch A → Coord 3 → End3} (hu : ∀ a : Patch A, a.IsGauge B (u a))
    (hu' : ∀ n, ∀ a : Patch A, a.IsGauge (B' n) (u' n a)) (k : ℕ) {a : Patch A} (ha : a ∈ s)
    {r : ℝ} (hr : r < 1) (μ : Fin 3) :
    IsBoundedFamily k (fun t x =>
      (δ t)⁻¹ • (a.gaugedForm (B' t) (u' t a) μ x - a.gaugedForm B (u a) μ x)) (cube 3 r) := by
  have hpull := fun (a : Patch A) μ r (hr : r < 1) =>
    isBoundedFamily_pull_quotient hcov hB.1 (fun t => (hB' t).1) hδ hbd a μ hr
  have hgauge := fun (a : Patch A) r (hr : r < 1) =>
    isBoundedFamily_gauge_quotient hcov hB.1 (fun t => (hB' t).1) hδ hbd hu hu' a hr
  have hcr := h.isBoundedFamily_critical (P := fun _ : ℕ => Q) (fun _ => L) (B := fun _ => B)
    (u := fun _ => u) (fun _ => hB) (fun _ a _ => hu a)
  have hcr' := h.isBoundedFamily_critical (P := fun _ : ℕ => Q) (fun _ => L) (B := B')
    (u := u') hB' fun t a _ => hu' t a
  have hlip := h.lipschitz (fun _ => Q) (fun _ => L) (fun _ => B) B' (fun t => (δ t)⁻¹)
    (fun _ => hB.1) (fun t => (hB' t).1) fun a _ μ r hr => hpull a μ r hr
  refine (isBoundedFamily_gaugedForm_sub (ι := ℕ) (B := fun _ => B) (B' := B')
    (ν := fun _ => π.gradient g L B) (ν' := fun t => π.gradient g L (B' t)) (u := fun _ => u)
    (u' := u') g (fun t => (δ t)⁻¹) (P := fun _ => Q) (P' := fun _ => Q) (fun _ => hB.1)
    (fun t => (hB' t).1) (fun _ a _ => hu a) (fun t a _ => hu' t a)
    (fun _ i y hy μ => congrFun (hB.2 i y hy) μ)
    (fun t i y hy μ => congrFun ((hB' t).2 i y hy) μ) (fun a ha l r hr => ?_) (fun k h1 h2 => ?_)
    k a ha r hr μ).1
  · exact a.isBoundedFamily_gaugedValue_sub (B := fun _ => B) (B' := B') (fun _ => hu a)
      (fun t => hu' t a) hr.le _
      (h.bounded (fun _ => Q) (fun _ => L) (fun _ => B) (fun _ => hB.1) a ha l r hr)
      (h.bounded (fun _ => Q) (fun _ => L) B' (fun t => (hB' t).1) a ha l r hr)
      (hlip a ha l r hr) (hgauge a r hr)
  · exact h.gain_sub (fun _ => Q) (fun _ => L) (fun _ => B) B' (fun _ => u) u' _ k (fun _ => hB.1)
      (fun t => (hB' t).1) (fun _ a _ => hu a) (fun t a _ => hu' t a)
      (fun a ha μ r hr => ⟨(hcr k a ha r hr μ).1, (hcr' k a ha r hr μ).1⟩)
      (fun a ha μ d r hr =>
        ⟨a.isBoundedFamily_of_pairs g hr
          (F := fun _ : ℕ => formCurvature (a.gaugedForm B (u a)))
          (fun l => (hcr k a ha r hr l).2) (fun _ μ d => formCurvature_swap _ μ d)
          (fun _ x hx d => a.formCurvature_gaugedForm g hB.1
            (fun y hy μ => congrFun (hB.2 a.index y hy) μ) (hu a)
            (fun ν => (hx ν).trans hr) d) μ d,
        a.isBoundedFamily_of_pairs g hr
          (F := fun t => formCurvature (a.gaugedForm (B' t) (u' t a)))
          (fun l => (hcr' k a ha r hr l).2) (fun _ μ d => formCurvature_swap _ μ d)
          (fun t x hx d => a.formCurvature_gaugedForm g (hB' t).1
            (fun y hy μ => congrFun ((hB' t).2 a.index y hy) μ) (hu' t a)
            (fun ν => (hx ν).trans hr) d) μ d⟩)
      (fun a _ r hr => hgauge a r hr) h1 h2

/-- **Regularity of the differences.**  After automorphisms compatible with the marking, the
differences from the limit are bounded by the scale with all derivatives. -/
theorem exists_gauge_quotient_bounded [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∃ N, ∃ τ : ℕ → FrameZeroForm A,
      (∀ n, Q.IsBundleIso Q (τ n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (τ n)) ∧
      ∀ a ∈ s, ∀ μ k, IsBoundedFamily k (fun n x => (δ (N + n))⁻¹ •
        (a.pullForm (Marking.carriedForm (τ n) (B' (N + n))) μ x - a.pullForm B μ x))
        (cube 3 (3 / 4)) := by
  choose u hu using fun a : Patch A => a.exists_isGauge hB.1
  choose u' hu' using fun n (a : Patch A) => a.exists_isGauge (hB' n).1
  exact exists_quotient_bounded hcov hB.1 (fun n => (hB' n).1) hδ hbd hu hu'
    (fun k a ha r hr μ => (h.isBoundedFamily_critical (P := fun _ : ℕ => Q) (fun _ => L) hB'
      (fun t a _ => hu' t a) k a ha r hr μ).1)
    (fun k a ha r hr μ => isBoundedFamily_gauged_quotient hcov h hB hB' hδ hbd hu hu' k ha hr μ)
    L hδ0

end GaugeAnalysis

end
