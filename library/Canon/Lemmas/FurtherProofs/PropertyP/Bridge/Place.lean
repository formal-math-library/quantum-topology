/-
Places for insertions in framed four-manifolds with a twisted symmetry.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Piece

/-!
# Places for insertions

A number of solutions may be taken with insertions at closed surfaces.  A surface is given as the
set of zeros of a complex function on an open subset, so that surfaces are moved, joined and cut by
moving functions.  The surfaces of a piece are also surfaces of every piece which contains it, where
only the orientations are compared and not the frames.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsPart f`: the open embeddings which preserve the orientation.
* `FurtherProofs.PropertyP.Place X`: the places for insertions in the piece `X`.
* `FurtherProofs.PropertyP.Place.map`: their images.
* `FurtherProofs.PropertyP.TwistedSpace.toPiece`: a twisted space as a piece.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q}

namespace Piece

/-- An open embedding of pieces which commutes with the group and preserves the orientation. -/
structure IsPart (f : X → Y) : Prop where
  injective : Function.Injective f
  contMDiff : ContMDiff (𝓡 4) (𝓡 4) ∞ f
  map_smul (g : G) (x : X) : f (g • x) = g • f x
  exists_matrix (x : X) : ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧
    ∀ i, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, A i j • Y.frame j (f x)

/-- Embeddings which preserve the frame preserve the orientation. -/
theorem IsEmbedding.isPart {f : X → Y} (hf : IsEmbedding f) : IsPart f where
  injective := hf.injective
  contMDiff := hf.contMDiff
  map_smul := hf.map_smul
  exists_matrix x := ⟨1, by simp, fun i => by simp [hf.mfderiv_frame, Matrix.one_apply]⟩

namespace IsPart

theorem id : IsPart (id : X → X) := IsEmbedding.id.isPart

variable {g : Y → Z} {f : X → Y}

theorem comp (hg : IsPart g) (hf : IsPart f) : IsPart (g ∘ f) where
  injective := hg.injective.comp hf.injective
  contMDiff := hg.contMDiff.comp hf.contMDiff
  map_smul h x := by simp only [Function.comp_apply, hf.map_smul, hg.map_smul]
  exists_matrix x := by
    obtain ⟨A, hA, hA'⟩ := hf.exists_matrix x
    obtain ⟨B, hB, hB'⟩ := hg.exists_matrix (f x)
    refine ⟨A * B, by rw [Matrix.det_mul]; exact mul_pos hA hB, fun i => ?_⟩
    rw [mfderiv_comp_apply x ((hg.contMDiff _).mdifferentiableAt (by simp))
      ((hf.contMDiff _).mdifferentiableAt (by simp)), hA', map_sum]
    simp only [_root_.map_smul, hB', Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm

variable (hf : IsPart f)

include hf

theorem bijective_mfderiv (x : X) : Function.Bijective (mfderiv (𝓡 4) (𝓡 4) f x) := by
  obtain ⟨A, hA, hA'⟩ := hf.exists_matrix x
  have hY := isLocalFrameOn_matrix_smul Y.isLocalFrameOn (A := A) hA.ne'.isUnit
  have key : ∀ c : Fin 4 → ℝ, mfderiv (𝓡 4) (𝓡 4) f x (∑ i, c i • X.frame i x) =
      ∑ i, c i • ∑ j, A i j • Y.frame j (f x) := fun c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul, hA']
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (X.isLocalFrameOn.generating (mem_univ x) (Submodule.mem_top (x := v)))
    have h := Fintype.linearIndependent_iff.1 (hY.linearIndependent
      (mem_univ (f x))) c ((key c).symm.trans hv)
    simp [h]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (hY.generating (mem_univ (f x)) (Submodule.mem_top (x := w)))
    exact ⟨_, (key c).trans hc⟩

theorem isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x =>
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => hf.contMDiff y) (hf.bijective_mfderiv x)

theorem isOpenEmbedding : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.contMDiff.continuous hf.injective
    (IsLocalDiffeomorph.isOpenMap hf.isLocalDiffeomorph)

end IsPart

end Piece

/-- A place for an insertion in a piece: a closed surface, given as the set of zeros of a complex
function on an open subset. -/
structure Place (X : Piece G q) where
  /-- The open subset. -/
  region : Set X
  /-- The function. -/
  toFun : X → ℂ
  isOpen_region : IsOpen region
  smul_mem (g : G) {x : X} : x ∈ region → g • x ∈ region
  apply_smul (g : G) {x : X} : x ∈ region → toFun (g • x) = toFun x
  contMDiffOn : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ toFun region
  isCompact : IsCompact {x | x ∈ region ∧ toFun x = 0}

/-- The image of a place in a larger piece. -/
def Place.map {f : X → Y} (hf : Piece.IsPart f) (p : Place X) : Place Y where
  region := f '' p.region
  toFun := Function.extend f p.toFun 0
  isOpen_region := hf.isOpenEmbedding.isOpenMap _ p.isOpen_region
  smul_mem g {y} := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨g • x, p.smul_mem g hx, hf.map_smul g x⟩
  apply_smul g {y} := by
    rintro ⟨x, hx, rfl⟩
    rw [← hf.map_smul, hf.injective.extend_apply, hf.injective.extend_apply, p.apply_smul g hx]
  contMDiffOn := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : Function.extend f p.toFun 0 ∘ f = p.toFun := funext fun x =>
      hf.injective.extend_apply _ _ x
    refine ((hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [h1]
    exact (p.contMDiffOn x hx).contMDiffAt (p.isOpen_region.mem_nhds hx)
  isCompact := by
    have h1 : {y | y ∈ f '' p.region ∧ Function.extend f p.toFun 0 y = 0} =
        f '' {x | x ∈ p.region ∧ p.toFun x = 0} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [hf.injective.extend_apply] at hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rw [hf.injective.extend_apply, hx0]⟩
    rw [h1]
    exact p.isCompact.image hf.contMDiff.continuous

/-- A twisted space as a piece. -/
def TwistedSpace.toPiece (X : TwistedSpace) : Piece (Fin 2 → ℤˣ) pairTwist where
  carrier := X
  frame := X.frame
  isLocalFrameOn := X.isLocalFrameOn
  isTwist := X.isTwist

end FurtherProofs.PropertyP
