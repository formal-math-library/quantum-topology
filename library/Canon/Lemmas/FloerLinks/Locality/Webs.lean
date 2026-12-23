/-
Resolutions of diagrams without crossings in a disc end in arcs there.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.ResolutionWalls
import Canon.Lemmas.FloerLinks.OneLine.Seams
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle

/-!
# Resolutions outside a disc end in arcs

Where all crossings lie outside a strictly convex disc, the inner nodes of the ladders are off it,
and at any other point of a resolution one segment arrives and one leaves.

## Main results

* `FloerLinks.Locality.isArcEnd_resolution`: the resolutions end in arcs.
-/

open GlFoam FoamCat Set

namespace FloerLinks.Locality

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- **No resolution has a vertex at a point of the plane off the inner nodes of the ladders.** -/
theorem not_isVertex_resolution_of_node_ne (r : D.State) {p : ℝ × ℝ}
    (hnode : ∀ c (k : Fin 8), 4 ≤ k → D.node c k ≠ p) : ¬ (D.resolution r).IsVertex p := by
  classical
  intro hv
  let Γ := D.resolution r
  have src : ∀ (x : D.Piece), D.pieceThickness r x ≠ 0 → D.pieceTail x = p →
      ∃ g, D.tail g = p ∧ ((x = .inl g ∧ D.IsPlain g) ∨
        ∃ c, (x = .inr (c, 0) ∧ g = D.leftStrand c) ∨ (x = .inr (c, 1) ∧ g = D.rightStrand c)) := by
    rintro (g | ⟨c, k⟩) hx hxp
    · refine ⟨g, hxp, .inl ⟨rfl, ?_⟩⟩
      exact D.isPlain_of_present r hx
    · have hk : ¬ 4 ≤ ladderSource k := fun hk =>
        hnode c _ hk hxp
      fin_cases k <;> simp [ladderSource] at hk
      · exact ⟨_, hxp, .inr ⟨c, .inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨_, hxp, .inr ⟨c, .inr ⟨rfl, rfl⟩⟩⟩
  have tgt : ∀ (x : D.Piece), D.pieceThickness r x ≠ 0 → D.pieceHead x = p →
      ∃ g, D.head g = p ∧ ((x = .inl g ∧ D.IsPlain g) ∨
        ∃ c, (x = .inr (c, 6) ∧ g = D.leftStrand c) ∨ (x = .inr (c, 7) ∧ g = D.rightStrand c)) := by
    rintro (g | ⟨c, k⟩) hx hxp
    · refine ⟨g, hxp, .inl ⟨rfl, ?_⟩⟩
      exact D.isPlain_of_present r hx
    · have hk : ¬ 4 ≤ ladderTarget k := fun hk =>
        hnode c _ hk hxp
      fin_cases k <;> simp [ladderTarget] at hk
      · exact ⟨_, hxp, .inr ⟨c, .inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨_, hxp, .inr ⟨c, .inr ⟨rfl, rfl⟩⟩⟩
  have nonplain : ∀ (g : Fin D.numEdges) c, (g = D.leftStrand c ∨ g = D.rightStrand c) →
      ¬ D.IsPlain g := fun g c h hpl => by
    rcases D.strands c with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ <;> rcases h with rfl | rfl
    exacts [(hpl c).1 h₁.symm, (hpl c).2 h₂.symm, (hpl c).2 h₁.symm, (hpl c).1 h₂.symm]
  have agree : ∀ (g : Fin D.numEdges) (k l : Fin 8) (x y : D.Piece),
      ((x = .inl g ∧ D.IsPlain g) ∨
        ∃ c, (x = .inr (c, k) ∧ g = D.leftStrand c) ∨ (x = .inr (c, l) ∧ g = D.rightStrand c)) →
      ((y = .inl g ∧ D.IsPlain g) ∨
        ∃ c, (y = .inr (c, k) ∧ g = D.leftStrand c) ∨ (y = .inr (c, l) ∧ g = D.rightStrand c)) →
      x = y := by
    intro g k l x y hx hy
    rcases hx with ⟨rfl, hpl⟩ | ⟨c, hc⟩ <;> rcases hy with ⟨rfl, hpl'⟩ | ⟨c', hc'⟩
    · rfl
    · exact absurd hpl (nonplain g c' (hc'.imp And.right And.right))
    · exact absurd hpl' (nonplain g c (hc.imp And.right And.right))
    · rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases hc' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
        have := @DrawnDiagram.strands_injective D
      · obtain rfl : c = c' := Sum.inl_injective (this (a₁ := .inl c) (a₂ := .inl c') (h.symm.trans h'))
        rfl
      · exact absurd (this (a₁ := .inl c) (a₂ := .inr c') (h.symm.trans h')) (by simp)
      · exact absurd (this (a₁ := .inr c) (a₂ := .inl c') (h.symm.trans h')) (by simp)
      · obtain rfl : c = c' := Sum.inr_injective (this (a₁ := .inr c) (a₂ := .inr c') (h.symm.trans h'))
        rfl
  have ht : ∀ i j, Γ.tail i = p → Γ.tail j = p → i = j := fun i j hi hj => by
    obtain ⟨g, hg, hx⟩ := src _ (D.pieceThickness_pieceAt r i) hi
    obtain ⟨g', hg', hy⟩ := src _ (D.pieceThickness_pieceAt r j) hj
    obtain rfl : g = g' := D.tail_injective (hg.trans hg'.symm)
    exact D.pieceAt_injective r (agree g 0 1 _ _ hx hy)
  have hh : ∀ i j, Γ.head i = p → Γ.head j = p → i = j := fun i j hi hj => by
    obtain ⟨g, hg, hx⟩ := tgt _ (D.pieceThickness_pieceAt r i) hi
    obtain ⟨g', hg', hy⟩ := tgt _ (D.pieceThickness_pieceAt r j) hj
    obtain rfl : g = g' := by
      obtain ⟨g₀, -, hu⟩ := D.existsUnique_prev (D.existsUnique_next g).choose
      have e := (D.existsUnique_next g).choose_spec.1
      exact (hu g e.symm).trans (hu g' (hg'.trans (hg.symm.trans e.symm))).symm
    exact D.pieceAt_injective r (agree g 6 7 _ _ hx hy)
  change (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card = 3 at hv
  rw [Finset.filter_or] at hv
  have := Finset.card_union_le (Finset.univ.filter fun e => Γ.tail e = p)
    (Finset.univ.filter fun e => Γ.head e = p)
  have : (Finset.univ.filter fun e => Γ.tail e = p).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj => ht i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  have : (Finset.univ.filter fun e => Γ.head e = p).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj => hh i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  omega

/-- **No resolution has a vertex in a disc without crossings.** -/
theorem not_isVertex_resolution (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    (hD : FitsDisc D U m) (hm : D.numCrossings = m) (r : D.State) :
    ∀ p ∈ U, ¬ (D.resolution r).IsVertex p := fun _ hp =>
  not_isVertex_resolution_of_node_ne r fun c _ hk e =>
    node_notMem hU hne (fun c => hD.2.2.1 c (lt_of_lt_of_eq c.2 hm)) c hk (e ▸ hp)

/-- **Every resolution ends in arcs in a disc without crossings.** -/
theorem isArcEnd_resolution (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    (hD : FitsDisc D U m) (hm : D.numCrossings = m) (r : D.State) :
    OneLine.IsArcEnd U (D.resolution r) :=
  ⟨fun e => (isClearOutside_resolution hU.convex hne hD
    (hasClearSegments_of_strictConvex hU hD) r e).imp id And.left,
    fun p hp _ => not_isVertex_resolution hU hne hD hm r p hp⟩

end FloerLinks.Locality
