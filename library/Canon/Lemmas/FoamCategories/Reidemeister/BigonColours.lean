/-
Colourings of the resolutions of a bigon are known off it from outside the disc.
-/
import Canon.Lemmas.FloerLinks.Locality.InnerCopies
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelColours

/-!
# The pigments round a bigon

The diagram has a standard bigon in the disc.  Colourings of two of its resolutions that agree on
the segments which leave the disc have the same pigments on all pieces of the diagram but those of
the bigon: the other pieces leave the disc, or end on its rim where the next piece does.

* `FoamCat.pigments_end_eq`: the four ends of the bigon take their pigments from outside.
* `FoamCat.eqOn_pigments`: **the colourings agree off the bigon.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness
open FloerLinks FloerLinks.Sweep FloerLinks.Locality

namespace FoamCat

open StandardBigon

variable {N : ℕ} {E : DrawnDiagram} {m : ℕ} {U : Set (ℝ × ℝ)}

/-- Colourings that agree outside give a piece that leaves the disc the same pigments. -/
theorem pigments_eq_of_leaves {x y : Coloured N E} (ho : SameOuterColours U x.2.1 y.2.1)
    {z : E.Piece} (hx : E.pieceThickness x.1 z ≠ 0) (hy : E.pieceThickness y.1 z ≠ 0)
    (hz : E.pieceTail z ∉ U ∨ E.pieceHead z ∉ U) : pigments x z = pigments y z := by
  obtain ⟨g, rfl⟩ := E.exists_pieceAt hx
  obtain ⟨g', hg'⟩ := E.exists_pieceAt hy
  refine (E.pieceColour_pieceAt x.2.1 g).trans (Eq.trans (ho g g' hz ?_ ?_) ?_)
  · exact congrArg E.pieceTail hg'
  · exact congrArg E.pieceHead hg'
  · rw [← hg']
    exact (E.pieceColour_pieceAt y.2.1 g').symm

/-- Pieces that meet at an end of a segment have the same pigments. -/
theorem pigments_eq_of_meet {x : Coloured N E} {p : ℝ × ℝ} {e : Fin E.numEdges} {z z' : E.Piece}
    (he : E.head e = p) (hz : E.pieceThickness x.1 z ≠ 0) (hz' : E.pieceThickness x.1 z' ≠ 0)
    (hp : E.pieceTail z = p ∨ E.pieceHead z = p) (hp' : E.pieceTail z' = p ∨ E.pieceHead z' = p) :
    pigments x z = pigments x z' := by
  subst he
  have hκ := isPieceColouring_pigments x
  have hg := E.isThinning_pieceThickness x.1
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · rw [E.eq_of_pieceTail_eq x.1 hz hz' hp hp']
  · exact (hκ.eq_of_meet hg hz' hz hp' hp).symm
  · exact hκ.eq_of_meet hg hz hz' hp hp'
  · rw [E.eq_of_pieceHead_eq x.1 hz hz' hp hp']

/-- Where a segment leaves the disc a piece of every resolution does. -/
theorem exists_piece_of_leaves (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hf : FitsDisc E U m) (hu : ∀ e, E.colour e = 1) {f : Fin E.numEdges} (hfd : ¬ InDisc E U f)
    {p : ℝ × ℝ} (hp : E.tail f = p ∨ E.head f = p) :
    ∃ z, (∀ r, E.pieceThickness r z ≠ 0) ∧ (E.pieceTail z ∉ U ∨ E.pieceHead z ∉ U) ∧
      (E.pieceTail z = p ∨ E.pieceHead z = p) := by
  by_cases hpl : E.IsPlain f
  · exact ⟨.inl f, fun r => by simp [pieceThickness, hpl, hu f], not_and_or.1 hfd, hp⟩
  have hout : ∀ c, E.leftStrand c = f ∨ E.rightStrand c = f → (c : ℕ) < m := fun c hc => by
    by_contra hge
    obtain ⟨h₁, h₂⟩ := hf.2.2.2 c (not_lt.1 hge)
    rcases E.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr] at hc <;>
      rcases hc with rfl | rfl <;> exact hfd (by assumption)
  have found : ∀ c : Fin E.numCrossings, (c : ℕ) < m → ∀ k, (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) →
      (E.node c (ladderSource k) = p ∨ E.node c (ladderTarget k) = p) →
      ∃ z, (∀ r, E.pieceThickness r z ≠ 0) ∧ (E.pieceTail z ∉ U ∨ E.pieceHead z ∉ U) ∧
        (E.pieceTail z = p ∨ E.pieceHead z = p) := fun c hc k hk h =>
    ⟨.inr (c, k), fun r => by
      have hs := choice_le_one hu r c
      rw [FoamCat.pieceThickness_ladder hu]
      rcases hk with rfl | rfl | rfl | rfl <;> simp [ladderLabel],
      (piece_leaves_iff hU hint hf c k).2 hc, h⟩
  rw [E.isPlain_iff] at hpl
  push Not at hpl
  obtain ⟨c | c, hc⟩ := hpl
  · have hlt := hout c (.inl hc)
    rw [← show E.leftStrand c = f from hc] at hp
    exact hp.elim (fun h => found c hlt 0 (by decide) (.inl h))
      fun h => found c hlt 6 (by decide) (.inr h)
  · have hlt := hout c (.inr hc)
    rw [← show E.rightStrand c = f from hc] at hp
    exact hp.elim (fun h => found c hlt 1 (by decide) (.inl h))
      fun h => found c hlt 7 (by decide) (.inr h)

variable {pos : Bool} (hs : SameInside (bigon pos) E disc 0 m) (hf : FitsDisc E disc m)
  (hu : ∀ e, E.colour e = 1)

include hs hf hu in
/-- **The four ends of a bigon take their pigments from outside.** -/
theorem pigments_end_eq {x y : Coloured N E} (ho : SameOuterColours disc x.2.1 y.2.1) (c : Fin 2)
    {k : Fin 8} (hk : c = 0 ∧ (k = 0 ∨ k = 1) ∨ c = 1 ∧ (k = 6 ∨ k = 7)) :
    pigments x (.inr (crossingIndex hs c, k)) = pigments y (.inr (crossingIndex hs c, k)) := by
  have hn := (exists_crossing hs c).1
  -- the end on the rim
  obtain ⟨p, hp, e, he, f, hfd, hfp⟩ : ∃ p, (E.pieceTail (.inr (crossingIndex hs c, k)) = p ∨
      E.pieceHead (.inr (crossingIndex hs c, k)) = p) ∧ ∃ e, E.head e = p ∧
        ∃ f, ¬ InDisc E disc f ∧ (E.tail f = p ∨ E.head f = p) := by
    have inside : ∀ {f : Fin E.numEdges}, InDisc E disc f → ∃ i : Fin 10,
        i ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧ E.tail f = intPoint (bigonPoints i) ∧
          E.head f = intPoint (bigonPoints (bigonNext i)) := fun {f} h => by
      obtain ⟨i, hi, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) h
      exact ⟨i, (inDisc_bigon pos i).1 hi, ht, hh⟩
    rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · obtain ⟨g, hg⟩ : ∃ g, E.tail g = E.node (crossingIndex hs 0) k := by
        rcases hk with rfl | rfl
        exacts [⟨E.leftStrand _, rfl⟩, ⟨E.rightStrand _, rfl⟩]
      obtain ⟨f, hf, -⟩ := E.existsUnique_prev g
      refine ⟨_, .inl (by rcases hk with rfl | rfl <;> rfl), f, hf.trans hg, f, fun hd => ?_,
        .inr (hf.trans hg)⟩
      obtain ⟨i, hi, -, hh⟩ := inside hd
      rw [hf.trans hg, hn] at hh
      exact (by decide : ∀ k : Fin 8, (k = 0 ∨ k = 1) → ∀ i ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)),
        bigonNodes 0 k ≠ bigonPoints (bigonNext i)) k hk i hi (intPoint_injective hh)
    · obtain ⟨g, j, hg, hj, hjk⟩ : ∃ g j, E.head g = E.node (crossingIndex hs 1) j ∧
          ladderTarget k = j ∧ (j = 2 ∨ j = 3) := by
        rcases hk with rfl | rfl
        exacts [⟨E.leftStrand _, 2, rfl, rfl, .inl rfl⟩, ⟨E.rightStrand _, 3, rfl, rfl, .inr rfl⟩]
      obtain ⟨f, hf, -⟩ := E.existsUnique_next g
      refine ⟨_, .inr (congrArg (E.node _) hj), g, hg, f, fun hd => ?_, .inl (hf.trans hg)⟩
      obtain ⟨i, hi, ht, -⟩ := inside hd
      rw [hf.trans hg, hn] at ht
      exact (by decide : ∀ j : Fin 8, (j = 2 ∨ j = 3) → ∀ i ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)),
        bigonNodes 1 j ≠ bigonPoints i) j hjk i hi (intPoint_injective ht)
  have thick : ∀ r, E.pieceThickness r (.inr (crossingIndex hs c, k)) ≠ 0 := fun r => by
    have h := choice_le_one hu r (crossingIndex hs c)
    rw [FoamCat.pieceThickness_ladder hu]
    rcases hk with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> simp [ladderLabel]
  obtain ⟨z, hz, hleave, hzp⟩ :=
    exists_piece_of_leaves convex_disc interior_disc_nonempty hf hu hfd hfp
  rw [pigments_eq_of_meet he (thick _) (hz _) hp hzp,
    pigments_eq_of_meet he (thick _) (hz _) hp hzp]
  exact pigments_eq_of_leaves ho (hz _) (hz _) hleave

include hs hf hu in
/-- **Colourings of resolutions that agree outside the disc agree off the bigon.** -/
theorem eqOn_pigments {x y : Coloured N E}
    (h : ∀ c : Fin E.numCrossings, (c : ℕ) < m → x.1 c = y.1 c)
    (ho : SameOuterColours disc x.2.1 y.2.1) : Set.EqOn (pigments x) (pigments y)
      (E.bigonLocal (crossingIndex hs 0) (crossingIndex hs 1))ᶜ := by
  have hκ := isPieceColouring_pigments x
  have hκ' := isPieceColouring_pigments y
  have len := fun l => (arc_eq hs convex_disc interior_disc_nonempty hf l).2.1
  have size := bigonSize_eq hs convex_disc interior_disc_nonempty hf
  have cycle : ∀ j < 8, E.bigonPiece (crossingIndex hs 0) (crossingIndex hs 1) j ∈
      E.bigonLocal (crossingIndex hs 0) (crossingIndex hs 1) := fun j hj =>
    .inl ⟨⟨j, size ▸ hj⟩, rfl⟩
  have empty : ∀ {z}, E.pieceThickness x.1 z = 0 → E.pieceThickness y.1 z = 0 →
      pigments x z = pigments y z := fun h₁ h₂ => by
    rw [Finset.card_eq_zero.1 ((hκ.card _).trans h₁), Finset.card_eq_zero.1 ((hκ'.card _).trans h₂)]
  rintro (f | ⟨c, k⟩) hz
  · by_cases hpl : E.IsPlain f
    swap
    · exact empty (by simp [pieceThickness, hpl]) (by simp [pieceThickness, hpl])
    have hne : ∀ r, E.pieceThickness r (.inl f) ≠ 0 := fun r => by simp [pieceThickness, hpl, hu f]
    refine pigments_eq_of_leaves ho (hne _) (hne _) (not_and_or.1 fun hd => hz ?_)
    obtain ⟨i, hi, ht⟩ : ∃ i : Fin 10, i ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
        E.tail f = intPoint (bigonPoints i) := by
      obtain ⟨i, hi, ht, -⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) hd
      exact ⟨i, (inDisc_bigon pos i).1 hi, ht⟩
    have hn₀ := (exists_crossing hs 0).1
    have hn₁ := (exists_crossing hs 1).1
    have strand : ∀ b, E.tail f ≠ E.tail (E.strand b) := fun b hb =>
      E.not_isPlain_strand b (E.tail_injective hb ▸ hpl)
    have next : ∀ {g}, E.head g = E.tail f → E.succEdge g = f := fun h =>
      E.tail_injective ((E.tail_succEdge _).trans h)
    have e1 := cycle 1 (by decide)
    have e5 := cycle 5 (by decide)
    simp only [bigonPiece, len] at e1 e5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (ht.trans (hn₀ 0).symm) (strand (crossingIndex hs 0, true))
    · rw [← next (g := E.strand (crossingIndex hs 0, true)) ((hn₀ 2).trans ht.symm)]
      simpa using e5
    · exact absurd (ht.trans (hn₁ 1).symm) (strand (crossingIndex hs 1, false))
    · exact absurd (ht.trans (hn₀ 1).symm) (strand (crossingIndex hs 0, false))
    · rw [← next (g := E.strand (crossingIndex hs 0, false)) ((hn₀ 3).trans ht.symm)]
      simpa using e1
    · exact absurd (ht.trans (hn₁ 0).symm) (strand (crossingIndex hs 1, true))
  · by_cases hc : (c : ℕ) < m
    · by_cases h0 : E.pieceThickness x.1 (.inr (c, k)) = 0
      · refine empty h0 ?_
        rw [FoamCat.pieceThickness_ladder hu] at h0 ⊢
        rwa [← h c hc]
      · refine pigments_eq_of_leaves ho h0 ?_
          ((piece_leaves_iff convex_disc interior_disc_nonempty hf c k).2 hc)
        rw [FoamCat.pieceThickness_ladder hu] at h0 ⊢
        rwa [← h c hc]
    · have hnum := numCrossings_bigon hs
      obtain ⟨i, rfl⟩ : ∃ i, c = crossingIndex hs i :=
        ⟨⟨(c : ℕ) - m, by omega⟩, Fin.ext (by simp only [crossingIndex]; omega)⟩
      refine pigments_end_eq hs hf hu ho i (by_contra fun hk => hz ?_)
      by_cases hl : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5
      · exact .inr ⟨_, by fin_cases i; exacts [.inl rfl, .inr rfl], k, hl, rfl⟩
      have c0 := cycle 0 (by decide)
      have c2 := cycle 2 (by decide)
      have c4 := cycle 4 (by decide)
      have c6 := cycle 6 (by decide)
      simp only [bigonPiece, len] at c0 c2 c4 c6
      obtain ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ :
          i = 0 ∧ (k = 6 ∨ k = 7) ∨ i = 1 ∧ (k = 0 ∨ k = 1) := by
        exact (by decide : ∀ (i : Fin 2) (k : Fin 8), ¬(i = 0 ∧ (k = 0 ∨ k = 1) ∨
          i = 1 ∧ (k = 6 ∨ k = 7)) → ¬(k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) →
            i = 0 ∧ (k = 6 ∨ k = 7) ∨ i = 1 ∧ (k = 0 ∨ k = 1)) i k hk hl
      exacts [by simpa using c6, by simpa using c0, by simpa using c2, by simpa using c4]

end FoamCat
