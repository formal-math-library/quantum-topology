/-
Separated links have split pictures.
-/
import Canon.Lemmas.Lasagna.GlTwo.Split.TrackUnion
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Pictures
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.SplitPictures
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Union

/-!
# Split pictures exist

Pictures of separated links with tracks outside a strip of planes and diagrams on the two sides
of the axis, drawn side by side, give a picture of the union along the union of the two tracks.

* `FurtherProofs.LasagnaAlgebra.exists_splitPictures_of_tails`: split pictures of given ones.
* `FurtherProofs.LasagnaAlgebra.exists_splitPictures`: **separated links have split pictures**.
-/

open Knot FoamCat Set GlFoam Lasagna.GlTwo
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

open FurtherProofs.SplitProduct (exists_isBeside)

variable {L K : SpaceLink} {a b : ℝ}

/-- **Pictures with tracks outside a strip and diagrams on the two sides of the axis** have a
picture of the union side by side with them. -/
theorem exists_splitPictures_of_tails (h : IsSeparated L K) (hab : a ≤ b) (P : LinkPicture L.2)
    (Q : LinkPicture K.2) (hPc : ∀ p ∈ P.track.carrier, p.1 0 < a)
    (hQc : ∀ p ∈ Q.track.carrier, b < p.1 0) (hPt : ∀ e, (P.target.diagram.tail e).1 < 0)
    (hQt : ∀ e, 0 < (Q.target.diagram.tail e).1) (hP : P.track.IsTrack) (hQ : Q.track.IsTrack) :
    ∃ σ : SplitPictures h a b, σ.left = P ∧ σ.right = Q := by
  have hQa : ∀ p ∈ Q.track.carrier, a < p.1 0 := fun p hp => hab.trans_lt (hQc p hp)
  have hl := (ends_subset (L' := ⟨_, P.target.link⟩) (P := fun x => x 0 < a) hPc).2
  have hr := (ends_subset (L' := ⟨_, Q.target.link⟩) (P := fun x => a < x 0) hQa).2
  have h' : IsSeparated ⟨_, P.target.link⟩ ⟨_, Q.target.link⟩ := ⟨a, hl, hr⟩
  obtain ⟨d, hd⟩ := exists_isBeside ⟨a, .inl ⟨hl, hr⟩⟩ h'.disjoint hPt hQt
  obtain ⟨T, hT⟩ := exists_isUnionOf (L' := ⟨_, P.target.link⟩) (K' := ⟨_, Q.target.link⟩)
    P.track Q.track hPc hQa h h'
  obtain ⟨A, f, hf⟩ := hT.isTrack hP hQ
    (disjoint_left.2 fun p hp hp' => lt_asymm (hPc p hp) (hQa p hp'))
  exact ⟨⟨P, Q, ⟨d.toDrawnLink, T, _, A, f, hf⟩, hd, hT, hPc, hQc⟩, rfl, rfl⟩

/-- **Separated links have split pictures**, for every closed strip of separating planes. -/
theorem exists_splitPictures (h : IsSeparated L K) (hab : a ≤ b)
    (hL : ∀ x ∈ L.2.carrier, x 0 < a) (hK : ∀ x ∈ K.2.carrier, b < x 0) :
    Nonempty (SplitPictures h a b) := by
  obtain ⟨P, hP, hPa⟩ := exists_linkPicture_mem L.2
    (isOpen_lt (f := fun x : R3 => x 0) (by fun_prop) continuous_const) hL
  obtain ⟨Q, hQ, hQb⟩ := exists_linkPicture_mem K.2
    (isOpen_lt (g := fun x : R3 => x 0) continuous_const (by fun_prop)) hK
  obtain ⟨v, hv⟩ := exists_tail_lt P.target
  obtain ⟨w, hw⟩ := exists_tail_gt Q.target
  obtain ⟨σ, -⟩ := exists_splitPictures_of_tails h hab (translatedPicture P v)
    (translatedPicture Q w) hPa hQb hv hw hP hQ
  exact ⟨σ⟩

end FurtherProofs.LasagnaAlgebra

end
