/-
Chord diagrams on a closed strand and on a circle as Jacobi diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Published2.ChordsAsJacobi

/-!
# Chord diagrams on a closed strand and on a circle as Jacobi diagrams

## Main statement

* `Published2.ChordsAsJacobi.of_diagram_eq_of_ofChordDiagram`: a chord diagram on one strand and the
  chord diagram on the circle with the same word have the same class of closed Jacobi diagrams.
-/

open ChordDiagram FiniteTypeFoundations Jacobi StrandChord

namespace Published2.ChordsAsJacobi

/-- **Chord diagrams on a closed strand.**  The end points of the chords of a diagram on one strand
are listed in the order of their heights and named by letters, the two ends of a chord by the same
letter.  If every letter occurs twice in this word, then the closed Jacobi diagram of the chord
diagram has the same class as that of the chord diagram on the circle with this word. -/
theorem of_diagram_eq_of_ofChordDiagram (k : Type*) [CommRing k] (D : StrandChord.Diagram Unit)
    {l : List (Unit × ℕ)} (hl : l.Pairwise fun z w => z.2 < w.2)
    (hmem : ∀ z, z ∈ l ↔ z ∈ Raw.points D.chords) {c : Unit × ℕ → ℕ}
    (hc : ∀ z w, s(z, w) ∈ D.chords → c z = c w) (hw : IsCode fun _ : Fin 1 => l.map c) :
    TangleSpace.of k (fun _ => SiteKind.circle) (diagram D) =
      TangleSpace.of k _ (ofChordDiagram (OnCircles.mk _ hw)) := by
  let ls := sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) ()
  have hs : ls.map Subtype.val = l := by
    refine List.Perm.eq_of_pairwise (le := fun z w : Unit × ℕ => z.2 < w.2)
      (fun z w _ _ h h' => absurd h' h.not_gt) (List.pairwise_map.2
        (pairwise_sortByHeight Subtype.val_injective _)) hl
      ((List.perm_ext_iff_of_nodup ?_ (hl.imp fun h => fun e => h.ne (congrArg _ e))).2 fun z => ?_)
    · exact (nodup_sortByHeight _ _).map Subtype.val_injective
    · rw [hmem, List.mem_map]
      exact ⟨fun ⟨w, _, h⟩ => h ▸ w.2, fun h => ⟨⟨z, h⟩, (mem_sortByHeight _).2 rfl, rfl⟩⟩
  have hw' : ls.map (fun z => c z.1) = l.map c := by
    rw [← hs, List.map_map]
    rfl
  have hv : ∀ a ∈ ls.map (fun z => c z.1), (ls.map fun z => c z.1).count a = 2 := by
    rw [hw']
    exact count_eq_two_of_isCode hw
  rw [ofChordDiagram_eq_of_chordTangle, chordTangle_eq_of_eq hw'.symm _ hv]
  exact (TangleSpace.of_iso (k := k) (pairingTangle_iso_chordTangle
    (partner_involutive D.isValid_chords) (partner_ne D.isValid_chords) ls (nodup_sortByHeight _ ())
    (fun z => (mem_sortByHeight _).2 rfl) (fun z => c z.1)
    (fun z => (hc _ _ (mk_partner_mem z)).symm) hv)).symm

end Published2.ChordsAsJacobi
