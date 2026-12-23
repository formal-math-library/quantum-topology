import Canon.Lemmas.Port.Topology.LoopCurve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Geometry.Manifold.Notation

/-!
# Kernels on fundamental groups as maps of the circle

A map fails to be injective on fundamental groups exactly where some closed curve that is not
null-homotopic has a null-homotopic image.

## Main results

* `FurtherProofs.DInvariant.Port.nullhomotopic_of_simplyConnectedSpace`
-/

noncomputable section

open Topology

open scoped Real unitInterval

namespace FurtherProofs.DInvariant.Port

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem surjective_exp_two_pi : Function.Surjective fun t : I => Circle.exp (2 * π * t) := by
  intro z
  obtain ⟨y, rfl⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
  obtain ⟨a, ha, rfl⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).ge (Set.mem_univ y)
  refine ⟨⟨a, ha.1, by linarith [ha.2]⟩, ?_⟩
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp

/-- Loops homotopic relative to their ends trace homotopic closed curves. -/
theorem homotopic_circleCurve {x : X} {p q : Path x x} (h : p.Homotopic q) :
    p.circleCurve'.Homotopic q.circleCurve' := by
  obtain ⟨H⟩ := h
  have hq : IsQuotientMap fun w : I × I => (w.1, Circle.exp (2 * π * w.2)) :=
    IsQuotientMap.of_surjective_continuous
      (Function.surjective_id.prodMap surjective_exp_two_pi) (by fun_prop)
  have hG : ∀ w : I × I, (H.eval w.1).circleCurve' (Circle.exp (2 * π * w.2)) = H w := fun w =>
    Path.circleCurve_exp' _ _
  refine ⟨⟨⟨fun w => (H.eval w.1).circleCurve' w.2, hq.continuous_iff.2 ?_⟩, fun z => ?_,
    fun z => ?_⟩⟩
  · exact H.continuous.congr fun w => (hG w).symm
  · obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    exact (hG (0, t)).trans ((H.apply_zero t).trans (p.circleCurve_exp' t).symm)
  · obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    exact (hG (1, t)).trans ((H.apply_one t).trans (q.circleCurve_exp' t).symm)

/-- The loop that runs once round the circle. -/
def turnLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * π * t)
  source' := by simp
  target' := by simp

/-- In a simply connected space every closed curve is null-homotopic. -/
theorem nullhomotopic_of_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] (f : C(Circle, X)) : f.Nullhomotopic := by
  refine ⟨f 1, ?_⟩
  have h := homotopic_circleCurve
    (SimplyConnectedSpace.paths_homotopic (turnLoop.map f.continuous) (Path.refl (f 1)))
  convert h using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp', turnLoop]

end FurtherProofs.DInvariant.Port

end
