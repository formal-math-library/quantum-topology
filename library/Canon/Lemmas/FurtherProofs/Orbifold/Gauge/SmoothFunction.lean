/-
Smoothness of functions on orbifolds at a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Smooth functions on orbifolds

A function on an orbifold is smooth at a point if it is so on the manifold at the chosen point over
it.  Then it is smooth at the other points over it, since the moves carry it to itself.

## Main results

* `FurtherProofs.Orbifold.isSmoothFunction_iff`: smooth functions.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.isSmoothFunctionAt_comp_iff`: functions
  carried along an identification.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : X → V} {x : X}

theorem isSmoothFunction_const (c : V) : IsSmoothFunction I fun _ : X => c :=
  contMDiff_const (c := c)

theorem IsSmoothFunctionAt.congr_of_eventuallyEq (hf : IsSmoothFunctionAt I f x)
    (h : g =ᶠ[𝓝 x] f) : IsSmoothFunctionAt I g x :=
  ContMDiffAt.congr_of_eventuallyEq hf (eventually_lift h)

theorem IsSmoothFunctionAt.isDiffFunctionAt (hf : IsSmoothFunctionAt I f x) :
    IsDiffFunctionAt I f x :=
  ContMDiffAt.of_le hf (by simp)

/-- A function is smooth at a point if it is so at any point of the manifold over it. -/
theorem isSmoothFunctionAt_proj {y : Cover I X} :
    IsSmoothFunctionAt I f (proj y) ↔ ContMDiffAt I 𝓘(ℝ, V) ∞ (f ∘ proj) y := by
  set e := move (base y)
  have h1 := lift_mem_source y
  have h2 : e (lift (proj y)) = y := move_base y
  have h3 : e.symm y = lift (proj y) := by rw [← e.left_inv h1, h2]
  have h4 : y ∈ e.target := h2 ▸ e.map_source h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (ContMDiffAt.comp_of_eq h ((contMDiffOn_move_symm _).contMDiffAt
      (e.open_target.mem_nhds h4)) h3).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds h4] with z hz
    have h5 := proj_move (base y) (e.map_target hz)
    exact congrArg f ((congrArg proj (e.right_inv hz)).symm.trans h5)
  · refine (h.comp_of_eq ((contMDiffOn_move _).contMDiffAt (e.open_source.mem_nhds h1))
      h2).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds h1] with z hz
    exact congrArg f (proj_move (base y) hz).symm

/-- A function is smooth if it is so at each point. -/
theorem isSmoothFunction_iff : IsSmoothFunction I f ↔ ∀ x, IsSmoothFunctionAt I f x :=
  ⟨fun h => h.isSmoothFunctionAt, fun h _ => isSmoothFunctionAt_proj.1 (h _)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- **Functions carried along an identification** are smooth at corresponding points. -/
theorem MetricFrame.IsIdentification.isSmoothFunctionAt_comp_iff {x : X'}
    (h : T'.IsIdentification T j) (hx : x ∈ j.source) :
    IsSmoothFunctionAt I' (f ∘ j) x ↔ IsSmoothFunctionAt I f (j x) := by
  obtain ⟨e, he⟩ := h x hx
  have h1 := he.lift_mem_source
  have h2 : e.symm (lift (j x)) = lift x := by rw [← he.apply_lift, e.left_inv h1]
  have h3 : (lift (j x) : Cover I X) ∈ e.target := he.apply_lift ▸ e.map_source h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (ContMDiffAt.comp_of_eq h (he.contMDiffOn_symm.contMDiffAt
      (e.open_target.mem_nhds h3)) h2).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds h3] with z hz
    have h4 := he.proj_apply (e.map_target hz)
    exact congrArg f ((congrArg proj (e.right_inv hz)).symm.trans h4)
  · refine (ContMDiffAt.comp_of_eq h (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds h1))
      he.apply_lift).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds h1] with z hz
    exact congrArg f (he.proj_apply hz).symm

end FurtherProofs.Orbifold
