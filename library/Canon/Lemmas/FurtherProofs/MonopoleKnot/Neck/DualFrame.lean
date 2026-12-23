/-
The frame dual to a smooth coframe.
-/
import Canon.Lemmas.Manifold.SmoothCoframe
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The frame dual to a coframe

A smooth family of invertible linear maps from the tangent spaces of a manifold to a vector space
with a basis gives a smooth frame of vector fields.  The differential of a smooth map to a vector
space is such a family wherever it is invertible.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothCoframeAt_mfderiv`: a differential is a smooth coframe.
* `FurtherProofs.MonopoleKnot.isLocalFrameOn_inverse`: the frame dual to an invertible coframe.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The differential of a smooth map to a vector space is a smooth coframe. -/
theorem isSmoothCoframeAt_mfderiv {h : M → P} {x : M} (hh : ContMDiffAt I 𝓘(ℝ, P) ∞ h x) :
    IsSmoothCoframeAt I (fun y => (show E →L[ℝ] P from mfderiv I 𝓘(ℝ, P) h y)) x := by
  refine (hh.mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  rw [inTangentCoordinates_mfderiv_eq h hy (mem_extChartAt_source (I := 𝓘(ℝ, P)) (h x) : _)]
  have h0 : tangentCoordChange 𝓘(ℝ, P) (h y) (h x) (h y) = ContinuousLinearMap.id ℝ P :=
    tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, P)) (h y) (h x) (h y)
  rw [h0, ContinuousLinearMap.id_comp]

/-- The fields of a smooth frame are smooth. -/
theorem contMDiffAt_apply_of_isSmoothFrameAt {Ψ : M → P →L[ℝ] E} {x : M}
    (hΨ : IsSmoothFrameAt I Ψ x) (v : P) {s : (y : M) → TangentSpace I y} (hs : ∀ y, s y = Ψ y v) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun y => (⟨y, s y⟩ : TangentBundle I M)) x := by
  rw [Bundle.contMDiffAt_section]
  have h : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => (tangentCoordChange I y x y).comp (Ψ y) v) x :=
    ContMDiffAt.clm_apply hΨ contMDiffAt_const
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  show _ = tangentCoordChange I y x y (Ψ y v)
  rw [← hs]
  rfl

/-- **The frame dual to an invertible smooth coframe.** -/
theorem isLocalFrameOn_inverse [CompleteSpace E] {ι : Type*} {Φ : M → E →L[ℝ] P}
    (hΦ : ∀ x, IsSmoothCoframeAt I Φ x) (h : ∀ x, (Φ x).IsInvertible) (b : Module.Basis ι ℝ P)
    {e : ι → (x : M) → TangentSpace I x} (he : ∀ i x, e i x = (Φ x).inverse (b i)) :
    IsLocalFrameOn I E ∞ e univ := by
  have hb : ∀ x, ∃ B : Module.Basis ι ℝ (TangentSpace I x), ∀ i, B i = e i x := fun x => by
    obtain ⟨A, hA⟩ := h x
    refine ⟨b.map (show P ≃ₗ[ℝ] TangentSpace I x from A.symm.toLinearEquiv), fun i => ?_⟩
    rw [he, ← hA, ContinuousLinearMap.inverse_equiv, Module.Basis.map_apply]
    rfl
  choose B hB using hb
  refine ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i => ?_⟩
  · rw [show (fun i => e i x) = B x from funext fun i => (hB x i).symm]
    exact (B x).linearIndependent
  · rw [show (fun i => e i x) = B x from funext fun i => (hB x i).symm]
    exact (B x).span_eq.ge
  · exact fun x _ => (contMDiffAt_apply_of_isSmoothFrameAt
      ((hΦ x).inverse (Filter.Eventually.of_forall h)) (b i) (he i)).contMDiffWithinAt

end FurtherProofs.MonopoleKnot
