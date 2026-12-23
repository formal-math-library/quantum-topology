/-
The surface of a surgery on the binding in the manifold of the surgery.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.BookFrame
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.FrameTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreMeans

/-!
# The surface in the manifold of the surgery

The surface of a wide tube of the binding with tunnels lies off the given tube, so it lies in the
manifold of the surgery as well, and the fibration there has the values of the open book on it.
The lower circles and the wound family of a frame are a Heegaard diagram of the reversed manifold.

## Main results

* `FurtherProofs.ContactClass.BookFrame.fibration_placed`: the fibration on the surface.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.isComplexHeegaardDiagram`: the diagram.
-/

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

/-- The surface in the manifold of the surgery. -/
abbrev placed : B.Surface → S.result.carrier := B.dual.toBase.symm ∘ B.inclusion

/-- The side of the lower circles there. -/
abbrev lowerBody : Set S.result.carrier :=
  B.dual.toBase ⁻¹' tunnelExterior (backTube B.tube) B.tunnel

/-- The side of the wound family there. -/
abbrev upperBody : Set S.result.carrier :=
  B.dual.toBase ⁻¹' tunnelBody (backTube B.tube) B.tunnel

/-- The reversed tube in terms of the given one. -/
theorem backTube_tube_apply (s : ℝ) (w : ℂ) :
    backTube B.tube 0 (s, w) = S.tube.1 0 (s, (-2) * conj w) := by
  rw [backTube_apply, B.tube_apply]
  ring_nf

/-- The surface lies off the given tube. -/
theorem inclusion_notMem (p : B.Surface) : B.inclusion p ∉ S.tube.1.closedTube := fun h =>
  disjoint_left.1 (disjoint_closedTube_tunnelExterior (v := -2) (by simp) B.backTube_tube_apply) h
    ((B.isCollar.mem_exterior_iff _ _).2 le_rfl)

/-- Off the given tube the fibration has the values of the open book. -/
theorem fibration_symm {x : X.carrier} (hx : x ∉ S.tube.1.closedTube) :
    S.fibration (B.dual.toBase.symm x) = ρ x := by
  have h : B.dual.toBase (B.dual.toBase.symm x) = x := B.dual.toBase.apply_symm_apply _
  refine S.isExtended.2.2 _ hx _ ?_
  rw [B.outEnd_eq _ (h.symm ▸ hx), h]

/-- The fibration on the surface. -/
theorem fibration_placed (p : B.Surface) : S.fibration (B.placed p) = ρ (B.inclusion p) :=
  B.fibration_symm (B.inclusion_notMem p)

variable {B} {F : WindingFrame B.Surface (B.number + 1)}

/-- **The diagram of a frame** in the reversed manifold of the surgery. -/
theorem IsFrame.isComplexHeegaardDiagram (hF : B.IsFrame F) {n : ℕ} {w : B.Surface}
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n))) :
    IsComplexHeegaardDiagram (-S.result.orientation) (B.number + 1) 1 B.lowerBody B.upperBody
      (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift n) i)
      (fun _ => B.placed w) B.placed := by
  obtain ⟨δ, σ, h⟩ := hF.exists_isTubeFrame
  exact isComplexHeegaardDiagram_wound B.dual (v := -2) (by simp) B.backTube_tube_apply h
    B.isCollar ((closedTube_backTube B.tube).symm ▸ B.isPageTunnels.isTunnelCharts)
    B.isSmoothHandlebody B.complexOrientation_eq B.preserves (F.isWoundProfile_bumpShift n)
    (fun _ => bumpShift_eq_zero n) hw

end FurtherProofs.ContactClass.BookFrame

end
