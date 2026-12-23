/-
Spin structures and the opposite orientation: the one of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Spin.Frames
import Canon.Lemmas.Links2.SpinStructure.NegatedVectors
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ReversedSlices
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Published2.SpinStructure.Reversal

/-!
# Spin structures and the opposite orientation

A spin structure of an oriented 4-manifold gives one of the opposite orientation, by negating one
vector of each frame.  The proofs do this with the last vector, for the classes modulo 2 on the
first homology group of the space of positive frames (`Canon.ManifoldSpinStructure.flipLast`).  The
official version, `Published2.SpinStructure.opposite`, is for homomorphisms from a fundamental group
and any vector.  The bijection of spin structures turns one into the other.

## Main results

* `Published2.Links.Spin.otherEquiv_opposite`: the two constructions agree.
-/

open scoped Manifold ContDiff
open Module Manifold Published2.SpinStructure

noncomputable section

namespace Published2.Links.Spin

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X] {o : Manifold.Orientation (𝓡 4) X}

omit [ConnectedSpace X] in
/-- Negating the last vector of the frames is the same map of the two spaces of frames. -/
private theorem flipFrames_otherHomeomorph (h : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4)
    (p : OrientedFrameBundle (-o)) :
    Canon.flipFrames o.toOther (OrientedFrameBundle.otherHomeomorph h p) =
      OrientedFrameBundle.otherHomeomorph h (negateVector (Fin.cast h.symm (Fin.last 3)) p) := by
  refine Subtype.ext (funext fun i => ?_)
  show Canon.negLast (fun i => p.1.2 (Fin.cast h.symm i)) i = ite _ _ _
  rw [Canon.negLast]
  by_cases hi : i = Fin.last 3
  · rw [hi, Function.update_self, if_pos rfl]
  · rw [Function.update_of_ne hi, if_neg fun h' => hi (Fin.cast_injective _ h')]

/-- **The spin structure of the opposite orientation.**  On a connected 4-manifold, negating the
last vector of the frames in the proofs gives the same spin structures of the opposite orientation
as negating the `k`-th vector in the official version, for every `k`. -/
theorem otherEquiv_opposite (h : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4)
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) {p₀ : OrientedFrameBundle (-o)}
    (σ : SpinStructureB o (negateVector k p₀)) :
    SpinStructureB.otherEquiv p₀ h (by norm_num) (opposite k σ) =
      (SpinStructureB.otherEquiv (negateVector k p₀) h (by norm_num) σ).flipLast := by
  have := SpinStructureB.pathConnectedSpace_frames p₀
  let e : OrientedFrameBundle (-o) ≃ₜ Canon.PositiveFrames (-o).toOther 4 :=
    OrientedFrameBundle.otherHomeomorph h
  refine Canon.ManifoldSpinStructure.ext (Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_)
  obtain ⟨δ, rfl⟩ : ∃ δ : C(Circle, OrientedFrameBundle (-o)),
      (e : C(OrientedFrameBundle (-o), Canon.PositiveFrames (-o).toOther 4)).comp δ = γ :=
    ⟨(e.symm : C(Canon.PositiveFrames (-o).toOther 4, OrientedFrameBundle (-o))).comp γ,
      ContinuousMap.ext fun z => e.apply_symm_apply (γ z)⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ δ
  refine (SpinStructureB.monodromy_otherEquiv p₀ h (by norm_num) _ hg).trans ?_
  have h1 := (hg.map (negateVector k)).of_homotopic
    (homotopic_negSingle_comp _ k (Fin.cast h.symm (Fin.last 3)) δ)
  refine (SpinStructureB.monodromy_otherEquiv (negateVector k p₀) h (by norm_num) σ h1).symm.trans
    (congrArg (SpinStructureB.otherEquiv (negateVector k p₀) h (by norm_num) σ).monodromy ?_)
  refine Eq.trans ?_ (Canon.singularHomologyMap_closedCurveClass _ _).symm
  exact congrArg Canon.closedCurveClass
    (ContinuousMap.ext fun z => (flipFrames_otherHomeomorph h (δ z)).symm)

end Published2.Links.Spin

end
