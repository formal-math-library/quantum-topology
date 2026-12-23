/-
The operators along a path of monopoles which are switched to complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedTerms

/-!
# Operators which are switched along a path

The operators that orient a path of points of the blow-up depend on two times.  In the second one
they run along the path, and in the first one they switch from complex linear operators to the
linearised equations.

## Main definition

* `FurtherProofs.MonopoleKnot.switchedOperator`: the operators.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_isSwitched_switchedOperator`
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

theorem isConverging_switchTime : IsConverging switchTime := by
  have h1 (t : ℝ) (ht : t < -1) : Real.smoothTransition (-t) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h0 (t : ℝ) (ht : 1 < t) : Real.smoothTransition (-t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  exact ⟨isBddSmooth_of_eventually_const (Real.smoothTransition.contDiff.comp contDiff_neg) h1 h0,
    tendsto_const_nhds.congr' ((eventually_lt_atBot (-1)).mono fun t ht => (h1 t ht).symm),
    tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun t ht => (h0 t ht).symm)⟩

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
  (γ : EReal → BlownUp Y)

/-- The operator that runs along `γ` from the time `b` on and is switched from the time `a` on. -/
def switchedOperator (a b : EReal) : ExtendedPath Y → ExtendedPath Y :=
  pathOperator he u q (fun t => γ (t + b)) fun t => switchTime (t + a)

variable {he u q γ}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}

variable (q γ hn) in
/-- The operators of the points `γ a`, deformed by `s`, are `K a - T` with the free operator `T`. -/
def HaveOperators (s : ℝ) (K : EReal → End ℝ (FrameFields he SpinorPair)) : Prop :=
  ∀ a (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q s (γ a)
    (extendedSection.symm ⇑v)) = ⇑(K a v - freeOperator hn v)

/-- The deformed operators are affine in the parameter. -/
theorem HaveOperators.deform {K N : EReal → End ℝ (FrameFields he SpinorPair)}
    (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N) (s : ℝ) (a : EReal)
    (v : FrameFields he SpinorPair) : extendedSection (deformedHessian he u q s (γ a)
      (extendedSection.symm ⇑v)) = ⇑((K a + s • (N a - K a)) v - freeOperator hn v) := by
  have h (x : Extended Y) : deformedHessian he u q s (γ a) x =
      (1 - s) • deformedHessian he u q 0 (γ a) x + s • deformedHessian he u q 1 (γ a) x := by
    simp only [deformedHessian]
    module
  rw [h, map_add, map_smul, map_smul, h₀, h₁]
  simp only [FrameFields.coe_sub, FrameFields.coe_add, FrameFields.coe_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply]
  module

end Paths

namespace SliceDatum

variable {D : SliceDatum}

attribute [local instance] normedSections innerSections

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp D.Slice}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)

include h₀ h₁

/-- **The equation of a switched operator** on slow paths in the sections. -/
theorem switchedOperator_eq_iff {δ : ℝ} (a b : EReal) :
    (IsLinearMap ℝ fun v : slowPaths D.Slice δ =>
      switchedOperator D.isLocalFrameOn D.field q γ a b v) ∧
    ∀ v w : slowPaths D.Slice δ,
      switchedOperator D.isLocalFrameOn D.field q γ a b v = w ↔
        SolvesPath (freeOperator hn)
          (fun t => K (t + b) + switchTime (t + a) • (N (t + b) - K (t + b)))
          (slowSections D.isLocalFrameOn δ w) (slowSections D.isLocalFrameOn δ v) :=
  ⟨isLinearMap_pathOperator D.contMDiff_field D.field_ne_zero fun _ => h₀.deform h₁ _ _,
    pathOperator_eq_iff D.contMDiff_field D.field_ne_zero fun _ => h₀.deform h₁ _ _⟩

/-- **Operators which are switched along a path** of points with converging operators. -/
theorem eventually_isSwitched_switchedOperator
    {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))}
    (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
    (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      IsSwitched (Ψ := D.metric.earlyEnd) (F := D.pairs) (cylinderSymbol slicePairSymbol)
        (weightedTerms D.sectionEquiv B δ) (isSquareSpace_slowSections hδ (hasRates_mul δ))
        (hasRates_mul δ).contDiff D.largestSize
        (switchedOperator D.isLocalFrameOn D.field q γ) := by
  filter_upwards [eventually_isSwitched h h'] with δ h hδ
  exact h hδ _ (fun a b => (switchedOperator_eq_iff h₀ h₁ a b).1)
    fun a b => (switchedOperator_eq_iff h₀ h₁ a b).2

end SliceDatum

end FurtherProofs.MonopoleKnot
