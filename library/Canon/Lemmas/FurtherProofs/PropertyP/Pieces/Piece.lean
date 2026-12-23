/-
Framed four-manifolds with a twisted symmetry as objects, and embeddings of them.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pieces

A piece is a framed four-manifold with a free action of a finite group which preserves the frame
and is represented by unit quaternions up to sign.  The four-manifolds from which a neighbourhood
of a three-manifold, a hole along a surface or a neck is cut are pieces, and so are the parts.

## Main definitions

* `FurtherProofs.PropertyP.Piece G q`: the pieces.
* `FurtherProofs.PropertyP.Piece.IsEmbedding f`: the open embeddings that preserve everything.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- A framed four-manifold with an action of the group `G`, twisted by the quaternions `q`. -/
structure Piece (G : Type) [Group G] (q : G → ℍ[ℝ]) where
  /-- The manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [sigmaCompactSpace : SigmaCompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 4)) carrier]
  [isManifold : IsManifold (𝓡 4) ∞ carrier]
  [mulAction : MulAction G carrier]
  /-- The frame. -/
  frame : Fin 4 → (x : carrier) → TangentSpace (𝓡 4) x
  isLocalFrameOn : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ frame univ
  isTwist : IsTwist frame q

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

instance : CoeSort (Piece G q) Type := ⟨carrier⟩

instance (X : Piece G q) : TopologicalSpace X := X.topologicalSpace

instance (X : Piece G q) : T2Space X := X.t2Space

instance (X : Piece G q) : SigmaCompactSpace X := X.sigmaCompactSpace

instance (X : Piece G q) : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X := X.chartedSpace

instance (X : Piece G q) : IsManifold (𝓡 4) ∞ X := X.isManifold

instance (X : Piece G q) : MulAction G X := X.mulAction

/-- An open embedding of pieces: an injective smooth map which preserves the frame and commutes
with the group. -/
structure IsEmbedding {X Y : Piece G q} (f : X → Y) : Prop where
  injective : Function.Injective f
  contMDiff : ContMDiff (𝓡 4) (𝓡 4) ∞ f
  map_smul (g : G) (x : X) : f (g • x) = g • f x
  mfderiv_frame (i : Fin 4) (x : X) : mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = Y.frame i (f x)

namespace IsEmbedding

variable {X Y Z : Piece G q} {f : X → Y} {g : Y → Z}

theorem id : IsEmbedding (id : X → X) where
  injective := Function.injective_id
  contMDiff := contMDiff_id
  map_smul _ _ := rfl
  mfderiv_frame i x := by rw [mfderiv_id]; rfl

theorem comp (hg : IsEmbedding g) (hf : IsEmbedding f) : IsEmbedding (g ∘ f) where
  injective := hg.injective.comp hf.injective
  contMDiff := hg.contMDiff.comp hf.contMDiff
  map_smul h x := by simp only [Function.comp_apply, hf.map_smul, hg.map_smul]
  mfderiv_frame i x := by
    rw [mfderiv_comp_apply x ((hg.contMDiff _).mdifferentiableAt (by simp))
      ((hf.contMDiff _).mdifferentiableAt (by simp)), hf.mfderiv_frame, hg.mfderiv_frame]
    rfl

variable (hf : IsEmbedding f)

include hf

theorem bijective_mfderiv (x : X) : Function.Bijective (mfderiv (𝓡 4) (𝓡 4) f x) := by
  have key : ∀ c : Fin 4 → ℝ, mfderiv (𝓡 4) (𝓡 4) f x (∑ i, c i • X.frame i x) =
      ∑ i, c i • Y.frame i (f x) := fun c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul, hf.mfderiv_frame]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (X.isLocalFrameOn.generating (mem_univ x) (Submodule.mem_top (x := v)))
    have h := Fintype.linearIndependent_iff.1 (Y.isLocalFrameOn.linearIndependent
      (mem_univ (f x))) c ((key c).symm.trans hv)
    simp [h]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (Y.isLocalFrameOn.generating (mem_univ (f x)) (Submodule.mem_top (x := w)))
    exact ⟨_, (key c).trans hc⟩

theorem isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x =>
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => hf.contMDiff y) (hf.bijective_mfderiv x)

theorem isOpenEmbedding : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.contMDiff.continuous hf.injective
    (IsLocalDiffeomorph.isOpenMap hf.isLocalDiffeomorph)

end IsEmbedding

end Piece

end FurtherProofs.PropertyP
