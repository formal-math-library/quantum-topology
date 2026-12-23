/-
Insertions in tubes around odd tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Slide
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SurfaceEnd

/-!
# Insertions in tubes around odd tori

A torus in a twisted space is odd if the bundle is not trivial on it.  Its neighbourhood is the
product of the torus and the plane.  A law for the numbers says that one insertion there gives zero.

## Main definitions

* `FurtherProofs.PropertyP.VanishesOnTori n`: one insertion in a tube around an odd torus gives
  zero.

## Main results

* `FurtherProofs.PropertyP.VanishesOnTori.eq_zero`: only the surface has to be in the tube.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.PropertyP

/-- Insertions in a tube around an odd torus give zero. -/
def VanishesOnTori (n : Counting) : Prop :=
  ∀ ⦃X : TwistedSpace⦄ ⦃j : torusPiece 0 isLocalFrameOn_planeFrame → X.toPiece⦄, X.IsConnected →
    Piece.IsPart j → ∀ (p : Place X.toPiece) (l : List (Place X.toPiece)), IsSeparated (p :: l) →
    p.region ⊆ range j → (∀ p' ∈ l, Disjoint p'.zeros (range j)) → n X (p :: l) = 0

/-- An insertion gives zero if its surface is in a tube around an odd torus. -/
theorem VanishesOnTori.eq_zero {n : Counting} (h : VanishesOnTori n) (hn : IsInvariant n)
    {X : TwistedSpace} (hX : X.IsConnected) {j : torusPiece 0 isLocalFrameOn_planeFrame → X.toPiece}
    (hj : Piece.IsPart j) {p : Place X.toPiece} {l : List (Place X.toPiece)}
    (hl : IsSeparated (p :: l)) (hp : p.zeros ⊆ range j)
    (hlj : ∀ p' ∈ l, Disjoint p'.zeros (range j)) : n X (p :: l) = 0 := by
  have hU : IsOpen (p.region ∩ range j) := p.isOpen_region.inter hj.isOpenEmbedding.isOpen_range
  have hUg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ p.region ∩ range j, g • x ∈ p.region ∩ range j := by
    rintro g _ ⟨hx, x, rfl⟩
    exact ⟨p.smul_mem g hx, g • x, hj.map_smul g x⟩
  have hz : {x | x ∈ p.region ∩ range j ∧ p.toFun x = 0} = p.zeros :=
    Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hp hx⟩, hx.2⟩⟩
  let q := Slab.restrictPlace p hU hUg inter_subset_left (hz ▸ p.isCompact)
  have hq : q.zeros = p.zeros := hz
  have hl' : IsSeparated (q :: l) :=
    List.pairwise_cons.2 ⟨hq ▸ (List.pairwise_cons.1 hl).1, (List.pairwise_cons.1 hl).2⟩
  rw [hn.move hX hl hl' (Place.isMove_of_eqOn hU hUg (subset_inter inter_subset_left subset_rfl)
    (union_subset (fun x hx => ⟨hx.1, hp hx⟩) fun x hx => hx.1) fun _ _ => rfl)]
  exact h hX hj q l hl' inter_subset_right hlj

end FurtherProofs.PropertyP
