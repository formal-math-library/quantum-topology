import Canon.Lemmas.Jacobi.Forest.Deframe
import Canon.Lemmas.Jacobi.Forest.ChordPeel
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.ChordDiagram.Kirchhoff
import Canon.Lemmas.ChordDiagram.Splice

/-!
# The deframing of closed Jacobi diagrams

The deframing of Jacobi diagrams on one strand (`Jacobi.TangleSpace.deframe`), carried to the
circle by cutting and closing, is a linear projector of the space of closed Jacobi diagrams, over
a ring in which `2` is invertible. It fixes the class of every connected closed diagram with a
trivalent vertex, and it kills the closed diagram of every chord diagram with an isolated chord.
So a linear functional composed with it is an unframed weight system that agrees with the
functional on the connected diagrams.

## Main definitions and results

* `Jacobi.closedDeframe k`: the deframing of closed diagrams.
* `Jacobi.closedDeframe_of_connected`, `Jacobi.closedDeframe_eq_self_of_mem_span`: it fixes the
  connected diagrams with a trivalent vertex and their combinations.
* `Jacobi.closedDeframe_of_ofChordDiagram_eq_zero`: it kills the chord diagrams with an isolated
  chord.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram ChordDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- The deframing of closed Jacobi diagrams. -/
def closedDeframe : ClosedSpace k →ₗ[k] ClosedSpace k :=
  lineClosure k ∘ₗ deframe k Set.univ ∘ₗ lineCut k

/-- The deframing of closed diagrams is the deframing of the cut diagram, closed again. -/
theorem closedDeframe_apply (x : ClosedSpace k) :
    closedDeframe k x = lineClosure k (deframe k Set.univ (lineCut k x)) :=
  rfl

/-- The deframing fixes the class of a closed diagram in which no edge joins two legs. -/
theorem closedDeframe_of_eq_self (D : TangleDiagram Unit)
    (hD : ∀ l l' : D.L, D.graph.pair (Sum.inr l) ≠ Sum.inr l') :
    closedDeframe k (of k _ D) = of k _ D := by
  rw [closedDeframe_apply, lineCut_of, deframe_of_eq_self k D fun _ _ l _ l' _ => hD l l',
    lineClosure_of]

omit [Invertible (2 : k)] in
/-- In a connected diagram with a trivalent vertex no edge joins two legs. -/
theorem TangleDiagram.pair_inr_ne_inr_of_connected {S : Type} {D : TangleDiagram S}
    (hc : D.graph.Connected) (v : D.V) (l l' : D.L) :
    D.graph.pair (Sum.inr l) ≠ Sum.inr l' := by
  intro h
  classical
  have hcol : D.IsNodeColoring fun a : D.V ⊕ D.L => decide (a = Sum.inr l ∨ a = Sum.inr l') := by
    intro x
    have hv : ∀ (y : HalfEdge D.V D.L) (m : D.L),
        Diagram.vertexOf y = Sum.inr m ↔ y = Sum.inr m := by
      rintro (⟨w, i⟩ | m') m <;> simp [Diagram.vertexOf]
    have h' : D.graph.pair (Sum.inr l') = Sum.inr l := by rw [← h, D.graph.pair_pair]
    rw [decide_eq_decide, hv, hv, hv, hv]
    constructor
    · rintro (hy | hy)
      · right
        rw [← D.graph.pair_pair x, hy, h]
      · left
        rw [← D.graph.pair_pair x, hy, h']
    · rintro (rfl | rfl)
      · exact Or.inr h
      · exact Or.inl h'
  have := hcol.eq_of_linked (hc.2 (Sum.inl v) (Sum.inr l))
  simp at this

/-- The deframing fixes the class of a connected closed diagram with a trivalent vertex. -/
theorem closedDeframe_of_connected (D : TangleDiagram Unit) (hc : D.graph.Connected)
    (v : D.V) : closedDeframe k (of k _ D) = of k _ D :=
  closedDeframe_of_eq_self k D (TangleDiagram.pair_inr_ne_inr_of_connected hc v)

/-- The deframing fixes every combination of connected closed diagrams with a trivalent
vertex. -/
theorem closedDeframe_eq_self_of_mem_span {y : ClosedSpace k}
    (hy : y ∈ Submodule.span k {x : ClosedSpace k | ∃ D : TangleDiagram Unit,
      D.graph.Connected ∧ Nonempty D.V ∧ x = of k _ D}) :
    closedDeframe k y = y := by
  refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb])
    (fun r a _ ha => by rw [map_smul, ha]) hy
  rintro _ ⟨D, hc, ⟨v⟩, rfl⟩
  exact closedDeframe_of_connected k D hc v

/-- The deframing kills the closed diagram of a word that begins with the same letter twice. -/
theorem closedDeframe_of_chordTangle_cons_cons {a : ℕ} {v : List ℕ}
    (h : ∀ x ∈ a :: a :: v, (a :: a :: v).count x = 2) :
    closedDeframe k (of k _ (chordTangle (a :: a :: v) h)) = 0 := by
  have hab : (chordTangle (a :: a :: v) h).graph.pair
      (Sum.inr (0 : Fin (v.length + 2))) = Sum.inr (1 : Fin (v.length + 2)) := by
    change Sum.inr (chordPartner (a :: a :: v) (0 : Fin (v.length + 2))) = Sum.inr _
    congr 1
    exact (chordPartner_spec h _ _).mpr ⟨Fin.zero_ne_one.symm, rfl⟩
  have hl : (chordTangle (a :: a :: v) h).legs () = (0 : Fin (v.length + 2)) :: 1 ::
      ((List.finRange v.length).map Fin.succ).map Fin.succ := by
    change List.finRange (v.length + 2) = _
    rw [List.finRange_succ, List.finRange_succ]
    rfl
  have hiso := (chordTangle (a :: a :: v) h).iso_stack_strandChord_removeChord_of_legs hab hl
  rw [closedDeframe_apply, lineCut_of, of_iso (k := k) hiso, ← of_mul_of_eq_of_stack,
    deframe_strandChord_mul k (Set.mem_univ ()), map_zero]

/-- The deframing kills the closed diagram of a chord diagram with an isolated chord. -/
theorem closedDeframe_ofChordSpace_of_eq_zero {D : OnCircles 1} (hD : D.HasIsolatedChord) :
    closedDeframe k (ofChordSpace k (ChordDiagram.Space.of k D)) = 0 := by
  obtain ⟨w, hwD, c, a, -, u, -, v, -, hwc, hu⟩ := hD
  obtain ⟨hw, rfl⟩ := OnCircles.exists_mk_of_mem hwD
  obtain rfl : c = 0 := Subsingleton.elim _ _
  -- the code with the second foot of the chord removed
  set w₀ : Fin 1 → List ℕ := Function.update w 0 (a :: (u ++ v)) with hw₀
  have hw₀c : w₀ 0 = [a] ++ u ++ v := by rw [hw₀, Function.update_self]; rfl
  have e : insertAt w₀ 0 (([a] : List ℕ).length + u.length) a = w := by
    unfold insertAt
    rw [hw₀, Function.update_idem, Function.update_self]
    have : (a :: (u ++ v)).insertIdx (([a] : List ℕ).length + u.length) a = a :: (u ++ a :: v) := by
      have := insertIdx_append_length (a :: u) v a
      simpa [Nat.add_comm] using this
    rw [this, ← hwc, Function.update_eq_self]
  have hlen : ([a] : List ℕ).length + u.length ≤ (w₀ 0).length := by
    rw [hw₀c]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hmiss : IsCodeMissing w₀ a := IsCodeMissing.of_isCode_insertAt hlen (e ▸ hw)
  have hw' : IsCode (insertAt w₀ 0 ([a] : List ℕ).length a) :=
    hmiss.isCode_insertAt 0 (by rw [hw₀c]; simp)
  have hst := Space.ofWords_insertAt_stretch (R := k) hmiss 0 [a] u v hw₀c
    (fun x hx _ => hu x hx)
  rw [Space.ofWords_of_isCode k hw', Space.ofWords_of_isCode k (e ▸ hw)] at hst
  have h2 : ChordDiagram.Space.of k (OnCircles.mk w hw)
      = ChordDiagram.Space.of k (OnCircles.mk _ hw') := by
    rw [← hst]
    exact congrArg _ (Subtype.ext (congrArg codes e.symm))
  have hword : insertAt w₀ 0 ([a] : List ℕ).length a 0 = a :: a :: (u ++ v) := by
    unfold insertAt
    rw [Function.update_self, hw₀c]
    rfl
  rw [h2, ofChordSpace_of_mk,
    chordTangle_eq_of_eq hword _ (hword ▸ count_eq_two_of_isCode hw')]
  exact closedDeframe_of_chordTangle_cons_cons k _

/-- The deframing kills the class of the closed diagram of a chord diagram with an isolated
chord. -/
theorem closedDeframe_of_ofChordDiagram_eq_zero {D : OnCircles 1} (hD : D.HasIsolatedChord) :
    closedDeframe k (of k _ (ofChordDiagram D)) = 0 := by
  rw [← ofChordSpace_of]
  exact closedDeframe_ofChordSpace_of_eq_zero k hD

end Jacobi
