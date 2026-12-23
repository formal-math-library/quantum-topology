/-
What the compactness of the critical set uses of the gradient of a perturbation.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeQuotient

/-!
# Tame perturbations

The compactness and isolation of critical connections use only these properties of the gradient
`V` of a perturbation, over sequences of connections read on finitely many patches: it exists, is
bounded, is Lipschitz for uniform norms of the forms, and, read in axial gauges, is bounded of one
order more than the forms and their curvatures, also for quotients of differences by scalars.

## Main definitions

* `GaugeAnalysis.IsTamePerturbation`.

## Main results

* `GaugeAnalysis.IsTamePerturbation.isBoundedFamily_critical`: critical connections in axial gauges
  are bounded of every order.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The properties of the gradient of a perturbation that the compactness of the critical set
uses, on a set of patches. -/
structure IsTamePerturbation (g : BifoldMetric A) (π : Perturbation A U w) (s : Set (Patch A)) :
    Prop where
  /-- The gradient exists at every connection. -/
  isGradient : ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A),
    P.IsConnection B → π.IsGradient g L B (π.gradient g L B)
  /-- It is differentiable along lines. -/
  differentiableAt : ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (S ∪ w))) (B b : FrameOneForm A),
    P.IsConnection B → P.IsOneForm b → ∀ i, ∀ x ∈ A.domain i, ∀ μ,
      DifferentiableAt ℝ (fun t : ℝ => π.gradient g L (B + t • b) i x μ) 0
  /-- It is bounded, uniformly in the connection. -/
  bounded : ∀ (P : ℕ → BifoldBundle A) (L : ∀ t, SpinLift (P t) (U \ (S ∪ w)))
    (B : ℕ → FrameOneForm A), (∀ t, (P t).IsConnection (B t)) → ∀ a ∈ s, ∀ l, ∀ r < 1,
      IsBoundedFamily 0 (fun t x => π.gradient g (L t) (B t) a.index (a.toFun x) l) (cube 3 r)
  /-- It is Lipschitz in the uniform norm of the forms. -/
  lipschitz : ∀ (P : ℕ → BifoldBundle A) (L : ∀ t, SpinLift (P t) (U \ (S ∪ w)))
    (B B' : ℕ → FrameOneForm A) (c : ℕ → ℝ), (∀ t, (P t).IsConnection (B t)) →
    (∀ t, (P t).IsConnection (B' t)) →
    (∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily 0
      (fun t x => c t • (a.pullForm (B' t) μ x - a.pullForm (B t) μ x)) (cube 3 r)) →
    ∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily 0 (fun t x =>
      c t • (π.gradient g (L t) (B' t) a.index (a.toFun x) l -
        π.gradient g (L t) (B t) a.index (a.toFun x) l)) (cube 3 r)
  /-- In axial gauges it is bounded of one order more than the forms and their curvatures. -/
  gain : ∀ (P : ℕ → BifoldBundle A) (L : ∀ t, SpinLift (P t) (U \ (S ∪ w)))
    (B : ℕ → FrameOneForm A) (u : ℕ → Patch A → Coord 3 → End3) (k : ℕ),
    (∀ t, (P t).IsConnection (B t)) → (∀ t, ∀ a ∈ s, a.IsGauge (B t) (u t a)) →
    (∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun t => a.gaugedForm (B t) (u t a) μ) (cube 3 r)) →
    (∀ a ∈ s, ∀ μ d, ∀ r < 1,
      IsBoundedFamily k (fun t => formCurvature (a.gaugedForm (B t) (u t a)) μ d) (cube 3 r)) →
    ∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily (k + 1)
      (fun t => a.gaugedValue (π.gradient g (L t) (B t)) (u t a) l) (cube 3 r)
  /-- The same for the quotients of differences by scalars, given bounds for both connections. -/
  gain_sub : ∀ (P : ℕ → BifoldBundle A) (L : ∀ t, SpinLift (P t) (U \ (S ∪ w)))
    (B B' : ℕ → FrameOneForm A) (u u' : ℕ → Patch A → Coord 3 → End3) (c : ℕ → ℝ) (k : ℕ),
    (∀ t, (P t).IsConnection (B t)) → (∀ t, (P t).IsConnection (B' t)) →
    (∀ t, ∀ a ∈ s, a.IsGauge (B t) (u t a)) → (∀ t, ∀ a ∈ s, a.IsGauge (B' t) (u' t a)) →
    (∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun t => a.gaugedForm (B t) (u t a) μ) (cube 3 r) ∧
        IsBoundedFamily k (fun t => a.gaugedForm (B' t) (u' t a) μ) (cube 3 r)) →
    (∀ a ∈ s, ∀ μ d, ∀ r < 1,
      IsBoundedFamily k (fun t => formCurvature (a.gaugedForm (B t) (u t a)) μ d) (cube 3 r) ∧
        IsBoundedFamily k (fun t => formCurvature (a.gaugedForm (B' t) (u' t a)) μ d)
          (cube 3 r)) →
    (∀ a ∈ s, ∀ r < 1,
      IsBoundedFamily 0 (fun t x => c t • (u' t a x - u t a x)) (cube 3 r)) →
    (∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily k (fun t x =>
      c t • (a.gaugedForm (B' t) (u' t a) μ x - a.gaugedForm (B t) (u t a) μ x)) (cube 3 r)) →
    (∀ a ∈ s, ∀ μ d, ∀ r < 1, IsBoundedFamily k (fun t x =>
      c t • (formCurvature (a.gaugedForm (B' t) (u' t a)) μ d x -
        formCurvature (a.gaugedForm (B t) (u t a)) μ d x)) (cube 3 r)) →
    ∀ a ∈ s, ∀ l, ∀ r < 1, IsBoundedFamily (k + 1) (fun t x =>
      c t • (a.gaugedValue (π.gradient g (L t) (B' t)) (u' t a) l x -
        a.gaugedValue (π.gradient g (L t) (B t)) (u t a) l x)) (cube 3 r)

/-- **Critical connections in axial gauges are bounded of every order.** -/
theorem IsTamePerturbation.isBoundedFamily_critical {g : BifoldMetric A} {π : Perturbation A U w}
    {s : Set (Patch A)} (h : IsTamePerturbation g π s) {P : ℕ → BifoldBundle A}
    (L : ∀ t, SpinLift (P t) (U \ (S ∪ w))) {B : ℕ → FrameOneForm A}
    {u : ℕ → Patch A → Coord 3 → End3} (hB : ∀ t, B t ∈ criticalForms g π (L t))
    (hu : ∀ t, ∀ a ∈ s, a.IsGauge (B t) (u t a)) (k : ℕ) :
    ∀ a ∈ s, ∀ r < 1, ∀ μ,
      IsBoundedFamily k (fun t => a.gaugedForm (B t) (u t a) μ) (cube 3 r) ∧
        IsBoundedFamily k (fun t => a.gaugedValue (π.gradient g (L t) (B t)) (u t a) μ)
          (cube 3 r) := by
  refine isBoundedFamily_gaugedForm g (fun t => (hB t).1) hu
    (fun t i y hy μ => congrFun ((hB t).2 i y hy) μ) (fun a ha l r hr => ?_)
    (fun k h1 h2 => h.gain P L B u k (fun t => (hB t).1) hu h1 h2) k
  exact ((a.isBoundedFamily_star_gauge hr.le fun t => hu t a ha).mul
    (h.bounded P L B (fun t => (hB t).1) a ha l r hr)).mul
      (a.isBoundedFamily_gauge hr.le fun t => hu t a ha)

end GaugeAnalysis
