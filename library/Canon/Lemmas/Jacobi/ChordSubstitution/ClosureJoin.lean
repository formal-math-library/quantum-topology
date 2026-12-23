/-
The closure of chord diagrams on strands as the joining of intervals to a circle.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.FiniteTypeFoundations.Join.JoinSpace
import Canon.Lemmas.Jacobi.Cabling.ChordBridge
import Canon.Lemmas.StrandChord.RationalPart
import Canon.Lemmas.StrandChord.Substitution.Glue

/-!
# Closing strands is joining intervals

The closure of a chord diagram runs through the strands downwards, while the intervals of the
Jacobi diagram of a chord diagram point upwards.  So, read in Jacobi diagrams, the closure of a
diagram with all strands turned upside down is the diagram with the intervals joined to a circle
in the order of the closure (`Jacobi.ofChordSpace_closure_glue_turn`).
-/

noncomputable section

namespace Jacobi

open StrandChord ChordDiagram TangleDiagram FiniteTypeFoundations

variable {X : Type} [DecidableEq X]

omit [DecidableEq X] in
/-- The pieces of one circle: the intervals in the order of a list. -/
theorem isJoining_circle {o : List X} (ho : ∀ s, s ∈ o) (hnd : o.Nodup) :
    IsJoining (skeletonKinds fun _ : X => false) (fun _ : Unit => SiteKind.circle)
      (fun _ => o) :=
  ⟨⟨fun _ => hnd, fun _ _ h => absurd (Subsingleton.elim _ _) h, fun s => ⟨(), ho s⟩⟩,
    fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩

/-- The end points of a diagram in the order in which the closure meets those of the turned
diagram. -/
theorem pairwise_flatMap_sortByHeight {o : List X} (hnd : o.Nodup) (D : StrandChord.Diagram X) :
    ((o.flatMap (sortByHeight fun z : {z // z ∈ StrandChord.Raw.points D.chords} => z.1)).map
      fun z => walkKey o
        (StrandChord.Diagram.gluePt (selfGlue X) (fun _ => true) (2 * D.degree) z.1)).Pairwise (· < ·) := by
  rw [List.pairwise_map, List.pairwise_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · refine (pairwise_sortByHeight Subtype.val_injective s).imp_of_mem fun {u v} hu hv h => ?_
    rw [mem_sortByHeight] at hu hv
    have hlt := D.snd_lt_two_mul_degree v.2
    rw [walkKey_lt_walkKey]
    exact Or.inr ⟨by show o.idxOf u.1.1 = o.idxOf v.1.1; rw [hu, hv],
      by simp only [StrandChord.Diagram.gluePt, if_true]; omega⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij u hu v hv
    rw [mem_sortByHeight] at hu hv
    rw [walkKey_lt_walkKey]
    refine Or.inl ?_
    show o.idxOf u.1.1 < o.idxOf v.1.1
    rw [hu, hv, hnd.idxOf_getElem, hnd.idxOf_getElem]
    exact hij

/-- Turning all strands of a diagram upside down keeps the sign. -/
theorem glueSign_true (D : StrandChord.Diagram X) :
    StrandChord.Diagram.glueSign (fun _ : X => true) D = 1 := by
  unfold StrandChord.Diagram.glueSign
  rw [Finset.filter_true_of_mem fun _ _ => rfl, D.card_points_eq_two_mul_degree, pow_mul,
    neg_one_sq, one_pow]

/-- **Closing strands is joining intervals.**  In closed Jacobi diagrams, the closure of an
element with all its strands turned upside down is the element read on intervals, with the
intervals joined to a circle in the order of the closure. -/
theorem ofChordSpace_closure_glue_turn (k : Type*) [CommRing k] {o : List X} (ho : ∀ s, s ∈ o)
    (hnd : o.Nodup) (y : ChordAlgebra k X) :
    ofChordSpace k (ChordAlgebra.closure k o
        (ChordAlgebra.glue k (selfGlue X) (fun _ => true) y)) =
      joinSpace k (isJoining_circle ho hnd) (chordsToJacobi k (fun _ => false) y) := by
  induction y using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | smul_of c D =>
    simp only [map_smul]
    congr 1
    have hT := D.isValid_chords
    have hU := D.isChordSet_chords
    set φ := StrandChord.Diagram.gluePt (selfGlue X) (fun _ => true) (2 * D.degree) with hφ
    have hφinj : Set.InjOn φ (StrandChord.Raw.points D.chords : Set (X × ℕ)) :=
      fun x hx y hy h => StrandChord.Diagram.gluePt_injOn (selfGlue_injective X) _
        (D.snd_lt_two_mul_degree hx) (D.snd_lt_two_mul_degree hy) h
    have hvalid := hT.image hφinj
    have hinj : Set.InjOn (walkKey o ∘ φ) (chordPoints D.chords : Set (X × ℕ)) :=
      fun x hx y hy h => hφinj hx hy (walkKey_injective ho h)
    have hnd' : (o.flatMap (sortByHeight fun z :
        {z // z ∈ StrandChord.Raw.points D.chords} => z.1)).Nodup :=
      List.nodup_flatMap.mpr ⟨fun _ _ => nodup_sortByHeight _ _,
        hnd.imp fun h => sortByHeight_disjoint _ h⟩
    have hmem : ∀ z, z ∈ o.flatMap (sortByHeight fun z :
        {z // z ∈ StrandChord.Raw.points D.chords} => z.1) :=
      fun z => List.mem_flatMap.mpr ⟨z.1.1, ho _, (mem_sortByHeight _).mpr rfl⟩
    have himg : (D.chords.image (Sym2.map φ)).image (Sym2.map (walkKey o)) =
        D.chords.image (Sym2.map (walkKey o ∘ φ)) := by rw [Finset.image_image, Sym2.map_comp]
    rw [ChordAlgebra.glue_of k (selfGlue_injective X), glueSign_true, one_smul,
      ChordAlgebra.closure_of_eq_ofWords k ho, StrandChord.Diagram.glue, ← hφ,
      StrandChord.Diagram.closureWord_ofRaw ho hvalid, himg,
      ofChordSpace_ofWords_lineWord k (himg ▸ isChordSet_image_walkKey ho hvalid),
      of_chordTangle_lineWord_image k hU hinj _ hnd' hmem (pairwise_flatMap_sortByHeight hnd D),
      chordsToJacobi_of, joinSpace_of]
    refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl (Fin 0)) (Equiv.refl _) ?_
      fun _ => SiteKind.SameLegs.of_eq _ (List.map_id _).symm)
    rintro (⟨v, _⟩ | (a : {z // z ∈ StrandChord.Raw.points D.chords}))
    · exact v.elim0
    · exact congrArg Sum.inr (FiniteTypeFoundations.partner_eq hT
        (ChordDiagram.mk_partner_mem D.chords a)).symm

end Jacobi

end
