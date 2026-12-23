/-
The pieces of the arcs of the slices of the round unknot.
-/
import Canon.Lemmas.Kontsevich.Slice.Round
import Canon.Lemmas.Kontsevich.Slice.Concatenation

/-!
# The pieces of the arcs of the round unknot

The arcs of a slice of the upper half of the round unknot, cut at a level between its two
heights.

* `Kontsevich.pieces_of_pairwise`: the pieces of an arc from the sorted list of their
  starts.
* `Kontsevich.pieces_roundUp`, `Kontsevich.pieces_roundDown`,
  `Kontsevich.pieces_roundUp_top`: the pieces of the arcs of a slice of the upper half of the
  circle.
-/

open scoped Manifold
open Set Filter Topology

noncomputable section

namespace Kontsevich

open SliceSpace (sliceSet IsStart Site kind)
open SliceSpace.stack (pieceStarts piece pieces)

/-- The pieces of a component of a slice of a Morse knot, from the list, in increasing order, of
the parameters at which they start. -/
theorem pieces_of_pairwise {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) {a b c : ℝ} (s : Site K a c)
    {l : List ℝ} (hl : l.Pairwise (· < ·)) (hmem : ∀ u, u ∈ pieceStarts K a b c s.1 ↔ u ∈ l) :
    pieces K a b c s = l.filterMap (piece K a b c) := by
  rw [pieces_eq hK]
  congr 1
  exact (Finset.sortedLT_sort _).eq_of_mem_iff hl.sortedLT fun u =>
    (mem_sort_pieceStarts hK).trans (hmem u)

/-- The arc of a smaller slice named at a parameter of `[0, 2π)`. -/
theorem piece_roundUnknot {a b c : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (t : Site roundUnknot a b ⊕ Site roundUnknot b c) :
    piece roundUnknot a b c (Sum.elim Subtype.val Subtype.val t) = some t := by
  refine piece_eq_some isMorse_roundUnknot (sliceSet_roundUnknot_ne_univ_of_lt hb1)
    (sliceSet_roundUnknot_ne_univ_of_pos hb0) t ((toIcoMod_eq_self _).2 ?_)
  have key : ∀ (p q : ℝ) (x : Site roundUnknot p q), sliceSet roundUnknot p q ≠ univ →
      x.1 ∈ Ico 0 (0 + 2 * Real.pi) := fun p q x hne => by
    rw [zero_add]
    exact (x.2.resolve_right fun h => hne h.2).1
  rcases t with t | t
  · exact key a b t (sliceSet_roundUnknot_ne_univ_of_lt hb1)
  · exact key b c t (sliceSet_roundUnknot_ne_univ_of_pos hb0)

/-- The rising arc of a slice of the upper half of the round unknot, below its top, is made of
the rising arc of the lower slice followed by the rising arc of the upper slice. -/
theorem pieces_roundUp {a b c : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    pieces roundUnknot a b c
        (roundUp (by linarith) (by linarith) (hab.trans hbc)) =
      [Sum.inl (roundUp (by linarith) (by linarith) hab),
        Sum.inr (roundUp (by linarith) (by linarith) hbc)] := by
  have ha1 : a < 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hpi := Real.pi_pos
  have hAB : Real.arcsin a < Real.arcsin b :=
    Real.strictMonoOn_arcsin ⟨by linarith, ha1.le⟩ ⟨by linarith, hb1.le⟩ hab
  have hBC : Real.arcsin b < Real.arcsin c :=
    Real.strictMonoOn_arcsin ⟨by linarith, hb1.le⟩ ⟨by linarith, hc.le⟩ hbc
  have hA0 : 0 ≤ Real.arcsin a := Real.arcsin_nonneg.2 h0
  have hC : Real.arcsin c < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hc
  have hmem : ∀ u, u ∈ pieceStarts roundUnknot a b c (upFoot a) ↔ u ∈ [upFoot a, upFoot b] :=
    mem_starts_roundUp_iff h0 hab hbc hc
  have hl : [upFoot a, upFoot b].Pairwise (· < ·) := by
    rw [upFoot_of_nonneg h0, upFoot_of_nonneg hb0.le]
    simpa using hAB
  rw [pieces_of_pairwise isMorse_roundUnknot _ hl hmem]
  have e1 := piece_roundUnknot (a := a) (c := c) hb0 hb1
    (Sum.inl (roundUp (by linarith) (by linarith) hab))
  have e2 := piece_roundUnknot (a := a) (c := c) hb0 hb1
    (Sum.inr (roundUp (by linarith) (by linarith) hbc))
  change piece roundUnknot a b c (upFoot a) = _ at e1
  change piece roundUnknot a b c (upFoot b) = _ at e2
  rw [List.filterMap_cons_some e1, List.filterMap_cons_some e2, List.filterMap_nil]

/-- The falling arc of a slice of the upper half of the round unknot, below its top, is made of
the falling arc of the upper slice followed by the falling arc of the lower slice. -/
theorem pieces_roundDown {a b c : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < 1) :
    pieces roundUnknot a b c
        (roundDown (by linarith) hc (hab.trans hbc)) =
      [Sum.inr (roundDown (by linarith) hc hbc),
        Sum.inl (roundDown (by linarith) (by linarith) hab)] := by
  have ha1 : a < 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hpi := Real.pi_pos
  have hAB : Real.arcsin a < Real.arcsin b :=
    Real.strictMonoOn_arcsin ⟨by linarith, ha1.le⟩ ⟨by linarith, hb1.le⟩ hab
  have hBC : Real.arcsin b < Real.arcsin c :=
    Real.strictMonoOn_arcsin ⟨by linarith, hb1.le⟩ ⟨by linarith, hc.le⟩ hbc
  have hA0 : 0 ≤ Real.arcsin a := Real.arcsin_nonneg.2 h0
  have hC : Real.arcsin c < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hc
  have hmem : ∀ u, u ∈ pieceStarts roundUnknot a b c (downFoot c) ↔
      u ∈ [downFoot c, downFoot b] :=
    mem_starts_roundDown_iff h0 hab hbc hc
  have hl : [downFoot c, downFoot b].Pairwise (· < ·) := by
    unfold downFoot
    simpa using hBC
  rw [pieces_of_pairwise isMorse_roundUnknot _ hl hmem]
  have e1 := piece_roundUnknot (a := a) (c := c) hb0 hb1
    (Sum.inr (roundDown (by linarith) hc hbc))
  have e2 := piece_roundUnknot (a := a) (c := c) hb0 hb1
    (Sum.inl (roundDown (by linarith) (by linarith) hab))
  change piece roundUnknot a b c (downFoot c) = _ at e1
  change piece roundUnknot a b c (downFoot b) = _ at e2
  rw [List.filterMap_cons_some e1, List.filterMap_cons_some e2, List.filterMap_nil]

/-- The arc of a slice of the upper half of the round unknot that runs over the top of the
circle is made of the rising arc of the lower slice, the arc of the upper slice over the top,
and the falling arc of the lower slice. -/
theorem pieces_roundUp_top {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    pieces roundUnknot a b 1
        (roundUp (by linarith) (by linarith) (hab.trans hb)) =
      [Sum.inl (roundUp (by linarith) (by linarith) hab),
        Sum.inr (roundUp (by linarith) hb hb),
        Sum.inl (roundDown (by linarith) hb hab)] := by
  have ha1 : a < 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hpi := Real.pi_pos
  have hAB : Real.arcsin a < Real.arcsin b :=
    Real.strictMonoOn_arcsin ⟨by linarith, ha1.le⟩ ⟨by linarith, hb.le⟩ hab
  have hA0 : 0 ≤ Real.arcsin a := Real.arcsin_nonneg.2 h0
  have hB : Real.arcsin b < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hb
  have hmem : ∀ u, u ∈ pieceStarts roundUnknot a b 1 (upFoot a) ↔
      u ∈ [upFoot a, upFoot b, downFoot b] :=
    mem_starts_roundUp_top_iff h0 hab hb
  have hl : [upFoot a, upFoot b, downFoot b].Pairwise (· < ·) := by
    rw [upFoot_of_nonneg h0, upFoot_of_nonneg hb0.le]
    unfold downFoot
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨hAB, by linarith⟩, by linarith⟩
  rw [pieces_of_pairwise isMorse_roundUnknot _ hl hmem]
  have e1 := piece_roundUnknot (a := a) (c := 1) hb0 hb
    (Sum.inl (roundUp (by linarith) (by linarith) hab))
  have e2 := piece_roundUnknot (a := a) (c := 1) hb0 hb
    (Sum.inr (roundUp (by linarith) hb hb))
  have e3 := piece_roundUnknot (a := a) (c := 1) hb0 hb
    (Sum.inl (roundDown (by linarith) hb hab))
  change piece roundUnknot a b 1 (upFoot a) = _ at e1
  change piece roundUnknot a b 1 (upFoot b) = _ at e2
  change piece roundUnknot a b 1 (downFoot b) = _ at e3
  rw [List.filterMap_cons_some e1, List.filterMap_cons_some e2, List.filterMap_cons_some e3,
    List.filterMap_nil]

end Kontsevich

end
