import Canon.Lemmas.Links2.Proofs.Sutured.Bigon
import Canon.Lemmas.Links2.Proofs.Sutured.Piece
import Canon.Lemmas.Surface.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# Circles that bound a disc in a part of the boundary of a sutured manifold

`Canon.Sutured.Piece.HasTrivialCircle` says that a set contains a circle that bounds a disc in the
positive or in the negative part of the boundary.  The discs are the official ones
`Surface.BoundsDisk` of the subspaces `Published2.SuturedManifold.positivePart` and
`Published2.SuturedManifold.negativePart`.

## Main results

* `Published2.Links.Sutured.hasTrivialCircle_iff`: the circles of a piece.
* `Published2.Links.Sutured.hasTrivialCircle_iff_of_isSideCopy`: the circles of an official sutured
  manifold of which the piece is a copy.
-/

open scoped Manifold ContDiff
open Metric Set Topology

namespace Published2.Links.Sutured

open _root_.Sutured Published2.SuturedManifold

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Canon.Sutured.Piece N} {c : Set N}

/-- A set `c` contains a trivial circle of the piece `P` exactly if a part of `c` bounds an official
disc in `R₊` or in `R₋`. -/
theorem hasTrivialCircle_iff :
    P.HasTrivialCircle c ↔ (∃ C : Set P.rPlus, (↑) '' C ⊆ c ∧ Surface.BoundsDisk C) ∨
      ∃ C : Set P.rMinus, (↑) '' C ⊆ c ∧ Surface.BoundsDisk C := by
  have key (U : Set N) : (∃ C : Set U, (↑) '' C ⊆ c ∧ Surface.BoundsDisk C) ↔
      ∃ g : ℂ → N, Canon.IsDiscMap g ∧ MapsTo g (closedBall 0 1) U ∧ MapsTo g (sphere 0 1) c := by
    simpa [Canon.Sutured.NoTrivialCircle] using (noTrivialCircle_iff (U := U) (A := c)).not.symm
  rw [key, key]
  constructor
  · rintro ⟨f, hc, hi, h | h, hs⟩
    exacts [Or.inl ⟨f, ⟨hc, hi⟩, h, mapsTo_iff_image_subset.2 hs⟩,
      Or.inr ⟨f, ⟨hc, hi⟩, h, mapsTo_iff_image_subset.2 hs⟩]
  · rintro (⟨f, hf, h, hs⟩ | ⟨f, hf, h, hs⟩)
    exacts [⟨f, hf.continuousOn, hf.injOn, Or.inl h, hs.image_subset⟩,
      ⟨f, hf.continuousOn, hf.injOn, Or.inr h, hs.image_subset⟩]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {o₀ : Manifold.Orientation (𝓡 3) N} {e : M → N}

/-- **Trivial circles agree.**  Let the piece `P` be a copy of the official sutured manifold `γ` by
the map `e`.  A set `c` contains a trivial circle of `P` exactly if its preimage in the positive or
in the negative part of the boundary contains a curve that bounds an official disc there. -/
theorem hasTrivialCircle_iff_of_isSideCopy (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    P.HasTrivialCircle c ↔
      (∃ C : Set (positivePart γ), (∀ x ∈ C, e x ∈ c) ∧ Surface.BoundsDisk C) ∨
        ∃ C : Set (negativePart γ), (∀ x ∈ C, e x ∈ c) ∧ Surface.BoundsDisk C := by
  have key (U : Set M) (V : Set N) (h : e '' U = V) :
      (∃ C : Set V, (↑) '' C ⊆ c ∧ Surface.BoundsDisk C) ↔
        ∃ C : Set U, (∀ x ∈ C, e x ∈ c) ∧ Surface.BoundsDisk C := by
    subst h
    let φ : U ≃ₜ e '' U := hc.isEmbedding.homeomorphImage U
    constructor
    · rintro ⟨C, hC, hd⟩
      refine ⟨φ.symm '' C, ?_, hd.image φ.symm.isEmbedding⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hC ⟨y, hy, (congrArg Subtype.val (φ.apply_symm_apply y)).symm⟩
    · rintro ⟨C, hC, hd⟩
      refine ⟨φ '' C, ?_, hd.image φ.isEmbedding⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hC x hx
  exact hasTrivialCircle_iff.trans (or_congr (key _ _ (image_positivePart hc))
    (key _ _ (image_negativePart hc)))

end Published2.Links.Sutured
