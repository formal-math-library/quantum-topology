/-
Reflections of the circle.
-/
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.Manifold.Orientation.FixedPoint
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Reflections of the circle

## Main definition

* `FurtherProofs.InstantonKnot.circleReflection w`: the reflection in the point `w`.

## Main result

* `FurtherProofs.InstantonKnot.reverses_circleReflection`: it reverses the orientations of the
  products with the circle.
-/

open scoped Manifold ContDiff
open Manifold Manifold.FlatTorus

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The reflection of the circle in the point `w`. -/
def circleReflection (w : FlatTorus 1) : FlatTorus 1 ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ FlatTorus 1 :=
  (involutionDiffeo (-1) (by simp)).trans (addDiffeo (w + w))

theorem circleReflection_apply (w q : FlatTorus 1) :
    circleReflection w q = fun _ => 2 • w 0 - q 0 := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h : involutionDiffeo (-1) (by simp) (proj x) = -(proj x : FlatTorus 1) := by
    rw [involutionDiffeo_proj]
    funext i
    show ((latticeMap (-1) x i : ℝ) : AddCircle (1 : ℝ)) = -((x i : ℝ) : AddCircle (1 : ℝ))
    simp [latticeMap_apply, Subsingleton.elim i 0]
  refine (addDiffeo_apply _ _).trans ((congrArg (w + w + ·) h).trans (funext fun i => ?_))
  rw [Subsingleton.elim i 0, two_nsmul, sub_eq_add_neg]
  rfl

/-- **Reflections of the circle** reverse the orientations of the products with it. -/
theorem reverses_circleReflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [ConnectedSpace B]
    (o : Manifold.Orientation (I.prod (𝓡 1)) (B × FlatTorus 1)) (w : FlatTorus 1) :
    o.Reverses o ((Diffeomorph.refl I B ∞).prodCongr (circleReflection w)) := by
  have : ConnectedSpace (FlatTorus 1) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 1)))
  set r := (Diffeomorph.refl I B ∞).prodCongr (circleReflection w)
  have h1 := o.forall_preservesAt_or_forall_neg o (n := ∞) (by simp) isPreconnected_univ
    fun x _ => r.isLocalDiffeomorph x
  refine fun x => h1.resolve_left (fun h => ?_) x trivial
  let x : B := Classical.arbitrary B
  have h2 : mfderiv (𝓡 1) (𝓡 1) (circleReflection w) w = latticeMap (-1) := by
    refine (mfderiv_comp w ((addDiffeo (w + w)).mdifferentiable (by simp) _)
      ((involutionDiffeo (-1) (by simp)).mdifferentiable (by simp) _)).trans ?_
    rw [mfderiv_addDiffeo, mfderiv_involutionDiffeo]
    rfl
  have h3 : circleReflection w w = w := by
    rw [circleReflection_apply]
    funext i
    rw [Subsingleton.elim i 0, two_nsmul, add_sub_cancel_right]
  have h4 := Orientation.Preserves.det_pos_of_fixed (fun x => h x trivial) (y := (x, w))
    (A := (ContinuousLinearMap.id ℝ E).prodMap (latticeMap (-1))) (Prod.ext rfl h3) fun v => by
      have h5 := mfderiv_prodMap (p := (x, w)) (mdifferentiableAt_id (I := I))
        ((circleReflection w).mdifferentiable (by simp) w)
      rw [mfderiv_id, h2] at h5
      exact (DFunLike.congr_fun h5 v).symm
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, det_latticeMap] at h4
  norm_num at h4

end FurtherProofs.InstantonKnot
