/-
The linearised equation on the frames of a moduli space.
-/
import Canon.InstantonFloer.Admissible.Operators

/-!
# Tangent vectors of a moduli space

The vectors of a frame that gives the sign of a moduli space solve the linearised equation.

## Main definition

* `InstantonFloer.Admissible.OrientationData.IsTangent`: the tangent vectors.

## Main result

* `InstantonFloer.Admissible.OrientationData.IsFrameSign.isTangent`: the vectors of a frame.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The linearised equation as one of the operators which define orientations. -/
theorem pathOperator_eq_restrictPair {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
    {P : BifoldBundle A} (ξ : UnitField g) {w : Set M} (π : InstantonWeb.Perturbation A univ w)
    (L : SpinLift P (univ \ (∅ ∪ w))) (B : ℝ → FrameOneForm A) (u : FramePairPath A) :
    pathOperator ξ π L B (fun _ => 0) u =
      fun t => restrictPair (linearizedOperator g π L B u t) := by
  have h {V : Type _} [AddCommGroup V] [Module ℝ V] (x y z : V) :
      (1 - (0 : ℝ) / 2) • x - ((0 : ℝ) / 2) • y + (0 : ℝ) • z = x := by module
  refine funext fun t => congrArg restrictPair (congrArg (_ + ·) (Prod.ext ?_ ?_))
  · exact funext fun i => funext fun x => h _ _ _
  · exact funext fun i => funext fun x => funext fun μ => h _ _ _

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}
  {d : OrientationData a} {x y : a.CriticalClass}

variable (d) in
/-- The tangent vectors of the moduli space at the trajectory `B`: the decaying solutions of the
linearised equation with its gauge condition. -/
def OrientationData.IsTangent (x : a.CriticalClass) (B : ℝ → FrameOneForm a.atlas)
    (u : FramePairPath a.atlas) : Prop :=
  u ∈ cylinderSections (d.rep x).bundle ∧
    AgreeOnCharts (linearizedOperator a.metric a.perturbation (d.rep x).spin B u) 0

/-- The vectors of a frame that gives the sign of a moduli space are tangent to it. -/
theorem OrientationData.IsFrameSign.isTangent {k : ℕ} {B : ℝ → FrameOneForm a.atlas}
    {v : Fin k → FramePairPath a.atlas} {σ : ℤ} (h : d.IsFrameSign x y B v σ) (j : Fin k) :
    d.IsTangent x B (v j) := by
  obtain ⟨q, ⟨hv, -⟩, -⟩ := h
  refine ⟨(hv j).1, fun t i r hr => ?_⟩
  have h := congrFun ((pathOperator_eq_restrictPair a.metric d.field a.perturbation (d.rep x).spin B
    (v j)).symm.trans (hv j).2.1) t
  exact ⟨(if_pos hr).symm.trans (congrFun (congrFun (congrArg Prod.fst h) i) r),
    funext fun μ => (if_pos hr).symm.trans
      (congrFun (congrFun (congrFun (congrArg Prod.snd h) i) r) μ)⟩

/-- The pieces of a moduli space. -/
theorem OrientationData.isParametrisation_iff {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas}
    {v : EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas}
    {σ : EuclideanSpace ℝ (Fin k) → ℤ} : d.IsParametrisation x y V φ v σ ↔
      IsOpen V ∧ InjOn φ V ∧ (∀ i μ, ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Coord 3 =>
        φ q.1 q.2.1 i q.2.2 μ) (V ×ˢ univ ×ˢ a.atlas.domain i)) ∧
      ∀ s ∈ V, φ s ∈ d.trajectories x y k ∧ d.IsFrameSign x y (φ s) (v s) (σ s) ∧
        ∀ j, ∃ ξ : ℝ → FrameZeroForm a.atlas, (∀ t, (d.rep x).bundle.IsZeroForm (ξ t)) ∧
          (∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => ξ q.1 i q.2)
            (univ ×ˢ a.atlas.domain i)) ∧
          ∀ t i, ∀ r ∈ a.atlas.domain i, (v s j t).1 i r = deriv (fun t' => ξ t' i r) t ∧
            ∀ μ, (v s j t).2 i r μ = covDeriv (φ s t) (ξ t) i r μ +
              fderiv ℝ (fun s' => φ s' t i r μ) s (EuclideanSpace.single j 1) := .rfl

end InstantonFloer.Admissible
