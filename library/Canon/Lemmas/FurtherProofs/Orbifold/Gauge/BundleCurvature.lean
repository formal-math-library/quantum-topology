/-
The curvature of a metric bundle over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion

/-!
# The curvature of a metric bundle over an orbifold

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.curvatureMap`: the curvature.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.curvatureMap_proj`: the curvature on the manifold over the
  orbifold.
* `FurtherProofs.Orbifold.MetricBundle.extDeriv_gradient`: the curvature as the antisymmetric
  part of the second covariant derivative.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V)

/-- The curvature on two vectors of the frame, as an endomorphism of the fibre. -/
def curvatureMap (i j : Fin n) (x : X) : V →L[ℝ] V := F.cover.curvatureMap i j (lift x)

variable [I.Boundaryless] {F} {s : Cover I X → V} {m : Move I X} {u : Cover I X}

/-- Moves carry covariant derivatives to covariant derivatives. -/
theorem gradient_along_eventuallyEq (hs : F.cover.IsSmoothAt s (move m u))
    (hu : u ∈ (move m).source) :
    F.cover.gradient (F.along m s) =ᶠ[𝓝 u] F.forms.along m (F.cover.gradient s) := by
  have h1 := InstantonKnot.MetricBundle.IsSmoothAt.gradient (F.isSmoothAt_along hs hu)
  have h2 := F.forms.isSmoothAt_along (InstantonKnot.MetricBundle.IsSmoothAt.gradient hs) hu
  have h3 : F.forms.cover.read (T.cover.index u) (F.cover.gradient (F.along m s)) =ᶠ[𝓝 u]
      F.forms.cover.read (T.cover.index u) (F.forms.along m (F.cover.gradient s)) := by
    refine eventuallyEq_of_contMDiffAt h1 h2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((move m).open_source.mem_nhds hu), mem_nhdsWithin_of_mem_nhds
      (((move m).continuousAt hu).eventually hs.eventually_isDiffAt)] with z hz hz' hd
    have h4 : IsMatched m z := ⟨hz', .inl hz⟩
    refine congrArg (F.forms.cover.turn (T.cover.index u) z) (PiLp.ext fun i => ?_)
    rw [F.forms.along_eq h4]
    exact F.deriv_along h4 hd i
  exact h3.mono fun z hz => (F.forms.cover.turn (T.cover.index u) z).injective hz

/-- At matched points the curvatures agree. -/
theorem curvatureMap_move (h : IsMatched m u) (i j : Fin n) :
    F.cover.curvatureMap i j (move m u) = F.cover.curvatureMap i j u := by
  refine ContinuousLinearMap.ext fun p => ?_
  set k := T.cover.index (move m u)
  set s := fun z => (F.cover.turn k z).symm (F.cover.turn k (move m u) p)
  have hs : F.cover.IsSmoothAt s (move m u) := (contMDiffAt_const (c := F.cover.turn k (move m u)
    p)).congr_of_eventuallyEq (.of_forall fun z => (F.cover.turn k z).apply_symm_apply _)
  have h1 := InstantonKnot.MetricBundle.extDeriv_gradient hs i j
  have h2 := InstantonKnot.MetricBundle.extDeriv_gradient (F.isSmoothAt_along hs h.1) i j
  have h3 (i : Fin n) : F.forms.cover.deriv i (F.cover.gradient s) (move m u) =
      F.forms.cover.deriv i (F.cover.gradient (F.along m s)) u := by
    rw [← F.forms.deriv_along h (InstantonKnot.MetricBundle.IsSmoothAt.gradient hs).isDiffAt i]
    exact InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq
      (gradient_along_eventuallyEq hs h.1).symm i
  have hp : s (move m u) = p := (F.cover.turn k (move m u)).symm_apply_apply p
  rw [F.along_eq h, hp] at h2
  rw [hp] at h1
  rw [← h1, ← h2]
  exact congrArg₂ (fun a b : PiLp 2 fun _ : Fin n => V => a j - b i) (h3 i) (h3 j)

/-- **The curvature on the manifold over the orbifold.** -/
theorem curvatureMap_proj (i j : Fin n) (y : Cover I X) :
    F.curvatureMap i j (proj y) = F.cover.curvatureMap i j y := by
  have h := F.curvatureMap_move (isMatched_base y) i j
  rw [move_base] at h
  exact h.symm

/-- **The curvature as a commutator.**  The antisymmetric part of the second covariant derivative of
a section is its image under the curvature. -/
theorem extDeriv_gradient {f : X → V} {x : X} (hf : F.IsSmoothAt f x) (i j : Fin n) :
    F.extDeriv (F.gradient f) i j x = F.curvatureMap i j x (f x) := by
  have h1 := InstantonKnot.MetricBundle.extDeriv_gradient hf i j
  have h2 : F.gradient f ∘ proj =ᶠ[𝓝 (lift x)] F.cover.gradient (f ∘ proj) :=
    IsDiffAt.gradient_eventuallyEq (by rw [proj_lift]; exact hf.isDiffAt)
  rw [Function.comp_apply, proj_lift] at h1
  exact (congrArg₂ (fun a b : PiLp 2 fun _ : Fin n => V => a j - b i)
    (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h2 i)
    (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h2 j)).trans h1

end FurtherProofs.Orbifold.MetricBundle
