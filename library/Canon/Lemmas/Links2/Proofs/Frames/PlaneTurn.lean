import Canon.Bridge.Proofs.Spin.Frames
import Canon.Published2.OrientedFrames.Principal

/-!
# Feet and turns of positive frames

The space `Canon.PositiveFrames` of the proofs is homeomorphic to the oriented frame bundle
`Manifold.OrientedFrameBundle`, in positive dimension, by the map
`Manifold.OrientedFrameBundle.otherHomeomorph`. This homeomorphism respects the projection to the
manifold. A closed curve of frames is a full turn in a plane, in the sense of the proofs, exactly
when it is an official full rotation of the first two vectors.

## Main results

* `Published2.Links.Frames.foot_comp_otherHomeomorph`: the projections agree.
* `Published2.Links.Frames.isPlaneTurn_iff`: the full turns agree.
-/

open Manifold Module OrientedFrameBundle
open Published2.OrientedFrames

namespace Published2.Links.Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {n : ℕ} [NeZero n]

/-- The foot of a positive frame is its image under the projection of the oriented frame bundle. -/
theorem foot_comp_otherHomeomorph (h : finrank ℝ E = n) :
    ContinuousMap.comp (Canon.PositiveFrames.foot o.toOther n)
      ⟨otherHomeomorph (o := o) h, (otherHomeomorph h).continuous⟩ = projection o :=
  ContinuousMap.ext fun p => congrArg Bundle.TotalSpace.proj (p.totalSpaceMk_vec _).symm

/-- A closed curve of frames is a full turn in a plane in the sense of the proofs exactly when it is
an official full rotation in the plane of the first two vectors. -/
theorem isPlaneTurn_iff (h : finrank ℝ E = n) (hn : 2 ≤ n) (γ : C(Circle, OrientedFrameBundle o)) :
    Canon.IsPlaneTurn (ContinuousMap.comp
      ⟨otherHomeomorph (o := o) h, (otherHomeomorph h).continuous⟩ γ) ↔
      IsFullRotation ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) γ := by
  subst h
  refine (otherHomeomorph (o := o) rfl).surjective.exists.trans (exists_congr fun q => ?_)
  have h0 : (0 : Fin (finrank ℝ E)) = ⟨0, by omega⟩ := Fin.ext (by simp)
  have h1 : (1 : Fin (finrank ℝ E)) = ⟨1, by omega⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hn])
  have hproj (p : OrientedFrameBundle o) (i) : (p.1.2 i).proj = projection o p :=
    congrArg Bundle.TotalSpace.proj (p.totalSpaceMk_vec i).symm
  have key (t : ℝ) (i : Fin (finrank ℝ E)) :
      (rotatedVec q ⟨0, by omega⟩ ⟨1, by omega⟩ (Circle.exp t) i : E) =
        if i = 0 then Real.cos t • (vec q 0 : E) + Real.sin t • (vec q 1 : E)
        else if i = 1 then -Real.sin t • (vec q 0 : E) + Real.cos t • (vec q 1 : E)
        else vec q i := by
    simp only [rotatedVec, h0, h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  refine ⟨fun he => ContinuousMap.ext fun z => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine eq_of_forall_vec_eq _ _ ?_ fun i => (he t i).2.trans (key t i).symm
    exact ((hproj _ 0).symm.trans (he t 0).1).trans (hproj q 0)
  · rintro rfl t i
    exact ⟨(hproj q i).symm, key t i⟩

end Published2.Links.Frames
