/-
The frame which is dual to smooth linear forms.
-/
import Canon.Lemmas.Manifold.SmoothCoframe
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The frame dual to a coframe

Linear forms on the tangent spaces which are smooth and a basis at each point of an open set have a
smooth dual frame.

## Main result

* `FurtherProofs.InstantonKnot.isLocalFrameOn_inverse`: the dual frame is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The frame which is dual to linear forms on the tangent spaces. -/
def dualFrame (I : ModelWithCorners ℝ E H) (Φ : M → E →L[ℝ] Fin n → ℝ) (i : Fin n) (x : M) :
    TangentSpace I x :=
  (Φ x).inverse (Pi.single i 1)

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem apply_dualFrame {Φ : M → E →L[ℝ] Fin n → ℝ} {x : M} (h : (Φ x).IsInvertible) (i : Fin n) :
    Φ x (dualFrame I Φ i x) = Pi.single i 1 :=
  h.self_apply_inverse _

/-- **The dual frame is smooth.** -/
theorem isLocalFrameOn_dualFrame {U : Set M} (hU : IsOpen U) {Φ : M → E →L[ℝ] Fin n → ℝ}
    (hΦ : ∀ x ∈ U, IsSmoothCoframeAt I Φ x) (hi : ∀ x ∈ U, (Φ x).IsInvertible) :
    IsLocalFrameOn I E ∞ (dualFrame I Φ) U := by
  have h (x : M) (hx : x ∈ U) : ∃ b : Module.Basis (Fin n) ℝ E,
      (fun i => (Φ x).inverse (Pi.single i 1)) = b := by
    obtain ⟨e, he⟩ := hi x hx
    refine ⟨(Pi.basisFun ℝ (Fin n)).map e.symm.toLinearEquiv, funext fun i => ?_⟩
    rw [Module.Basis.map_apply, Pi.basisFun_apply, ← he, ContinuousLinearMap.inverse_equiv]
    rfl
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_, fun i x hx => ?_⟩
  · obtain ⟨b, hb⟩ := h x hx
    have h1 := b.linearIndependent
    rw [← hb] at h1
    exact h1
  · obtain ⟨b, hb⟩ := h x hx
    have h1 := b.span_eq.ge
    rw [← hb] at h1
    exact h1
  · have h1 := (hΦ x hx).inverse (Filter.eventually_of_mem (hU.mem_nhds hx) hi)
    exact ((Bundle.contMDiffAt_section x).2
      (h1.clm_apply contMDiffAt_const)).contMDiffWithinAt

end FurtherProofs.InstantonKnot
