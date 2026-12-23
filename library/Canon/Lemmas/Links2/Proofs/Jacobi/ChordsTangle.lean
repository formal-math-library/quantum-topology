/-
The Jacobi diagram of a set of chords and the official one.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.StrandSplit
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse
import Canon.Published2.ChordsAsJacobi

/-!
# The Jacobi diagram of a set of chords

`SkeinStructure.LoopExpansion.chordsTangle` reads a valid set of chords on strands as a Jacobi
diagram, down the strands. The official `Published2.ChordsAsJacobi.diagram` reads the chord diagram
of this set up the strands.

## Main statement

* `Published2.Links.Jacobi.iso_chordsTangle`: the two diagrams agree if the strands are reversed.
-/

noncomputable section

open Jacobi StrandChord SkeinStructure.LoopExpansion

namespace Published2.Links.Jacobi

variable {X : Type} [DecidableEq X]

/-- **The diagrams agree** up to the direction of the strands: for every valid set of chords, the
Jacobi diagram of the proofs is the official one of its chord diagram with all strands reversed. -/
theorem iso_chordsTangle (κ : X → SiteKind) {T : Finset (Sym2 (X × ℕ))} (hT : Raw.IsValid T) :
    TangleDiagram.Iso κ (chordsTangle hT)
      (reverseDiagram (fun _ => true) (ChordsAsJacobi.diagram (StrandChord.Diagram.ofRaw T))) := by
  have hc : (StrandChord.Diagram.ofRaw T).chords = T.image (Sym2.map (Raw.rank (Raw.points T))) :=
    StrandChord.Diagram.chords_ofRaw_of_isValid hT
  have hp : Raw.points (StrandChord.Diagram.ofRaw T).chords =
      (Raw.points T).image (Raw.rank (Raw.points T)) := by
    rw [hc, Raw.points_image]
  let g : {z // z ∈ Raw.points T} ≃ {z // z ∈ Raw.points (StrandChord.Diagram.ofRaw T).chords} :=
    Equiv.ofBijective
      (fun z => ⟨Raw.rank (Raw.points T) z.1,
        (Finset.ext_iff.1 hp _).2 (Finset.mem_image_of_mem _ z.2)⟩)
      ⟨fun a b h => Subtype.ext (Raw.rank_injOn _ a.2 b.2 (congrArg Subtype.val h)), fun z => by
        obtain ⟨y, hy, e⟩ := Finset.mem_image.1 ((Finset.ext_iff.1 hp _).1 z.2)
        exact ⟨⟨y, hy⟩, Subtype.ext e⟩⟩
  refine TangleDiagram.Iso.of_pair (Equiv.refl (Fin 0)) g ?_ fun s => SiteKind.SameLegs.of_eq _ ?_
  · rintro (⟨v, -⟩ | z)
    · exact v.elim0
    · refine congrArg Sum.inr (FiniteTypeFoundations.partner_eq
        (StrandChord.Diagram.ofRaw T).isValid_chords ((Finset.ext_iff.1 hc _).2 ?_))
      exact Finset.mem_image.2 ⟨_, ChordDiagram.mk_partner_mem T z, Sym2.map_mk _ _ _⟩
  · refine IsStrandList.unique (pos := Subtype.val) (i := s) ?_
      ((isStrandList_strandList (Subtype.val : {z // z ∈ Raw.points T} → _)
        Subtype.val_injective s).map g (fun _ => rfl)
          fun a b h hab => Raw.rank_lt_rank b.2 h.symm hab)
    refine ⟨fun a => List.mem_reverse.trans (FiniteTypeFoundations.mem_sortByHeight _),
      List.pairwise_reverse.2 (FiniteTypeFoundations.pairwise_sortByHeight
        Subtype.val_injective s)⟩

end Published2.Links.Jacobi
