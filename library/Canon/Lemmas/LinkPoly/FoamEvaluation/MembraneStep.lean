/-
Resolutions that differ by one step at one crossing.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.LinkPoly.FoamEvaluation.MembraneData

/-!
# Square steps between resolutions

If two choices of resolutions differ only at one crossing, by one step, the two webs differ by a
unit of flow around the quadrilateral of the four inner points of the ladder there.

* `GlFoam.IsSquareStep.symm`: a step may be read backwards, with the quadrilateral reversed.
* `GlFoam.DrawnDiagram.isSquareStep_resolution`: the step from a resolution to the next.
* `GlFoam.DrawnDiagram.isSquareStep_resolution_symm`: the step from a resolution to the one before.
-/

namespace GlFoam

open LadderGeometry

/-- A square step read backwards is a square step around the reversed quadrilateral. -/
theorem IsSquareStep.symm {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P) :
    IsSquareStep Γ' Γ (P ∘ Fin.rev) := by
  have hT : ∀ x, unionTail Γ' Γ x = unionTail Γ Γ' x.swap := by rintro (i | i) <;> rfl
  have hH : ∀ x, unionHead Γ' Γ x = unionHead Γ Γ' x.swap := by rintro (i | i) <;> rfl
  have hr : Set.range (P ∘ Fin.rev) = Set.range P := Fin.rev_surjective.range_comp P
  refine ⟨?_, fun p q => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, fun p => ?_⟩
  · have e : ∀ j : Fin 4, det2 ((P ∘ Fin.rev) (j + 1) - (P ∘ Fin.rev) j)
        ((P ∘ Fin.rev) (j + 2) - (P ∘ Fin.rev) (j + 1)) =
          -det2 (P ((j + 2).rev + 1) - P (j + 2).rev)
            (P ((j + 2).rev + 2) - P ((j + 2).rev + 1)) := by
      intro j
      have h1 : (j + 2).rev + 1 = (j + 1).rev := by revert j; decide
      have h2 : (j + 2).rev + 2 = j.rev := by revert j; decide
      rw [h1, h2]
      simp only [Function.comp_apply, det2, Prod.fst_sub, Prod.snd_sub]
      ring
    exact h.convex.symm.imp (fun h j => by rw [e]; exact neg_pos.2 (h (j + 2).rev))
      fun h j => by rw [e]; exact neg_lt_zero.2 (h (j + 2).rev)
  · classical
    have e : ∀ a b, (Finset.univ.filter fun j =>
        (P ∘ Fin.rev) j = a ∧ (P ∘ Fin.rev) (j + 1) = b).card =
          (Finset.univ.filter fun j => P j = b ∧ P (j + 1) = a).card := by
      intro a b
      have h1 : ∀ j : Fin 4, (j + 1).rev + 1 = j.rev := by decide
      have h2 : ∀ j : Fin 4, (j + 1).rev.rev = j + 1 ∧ (j + 1).rev = j.rev - 1 := by decide
      refine Finset.card_equiv ((Equiv.addRight (1 : Fin 4)).trans Fin.revPerm) fun j => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.trans_apply, Equiv.coe_addRight, Fin.revPerm_apply, h1 j]
      exact and_comm
    rw [e p q, e q p, h.step p q]
    ring
  · rw [hT, hT, hH, hH]
    exact h.meet x.swap y.swap
  · rw [hT, hT, hH, hH]
    exact h.not_against x.swap y.swap
  · rw [hT, hH, hr]
    refine (h.quad x.swap).imp_left fun ⟨j, hj⟩ => ⟨(j + 1).rev, ?_⟩
    have h1 : ∀ j : Fin 4, ((j + 1).rev + 1).rev = j := by decide
    rw [hj, Function.comp_apply, Function.comp_apply, h1, Fin.rev_rev, Set.pair_comm]
  · refine le_trans (le_of_eq (congrArg Set.ncard ?_)) (h.valence p)
    ext q
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.swap, by rwa [hT, hH] at hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.swap, by rwa [hT, hH, Sum.swap_swap]⟩

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- Two pieces meet only at common ends, as soon as those of them that are segments of the diagram
take part in no crossing. -/
theorem piece_meet_of_isPlain {x y : D.Piece} (hxy : x ≠ y)
    (hx : ∀ e, x = .inl e → D.IsPlain e) (hy : ∀ e, y = .inl e → D.IsPlain e) :
    segment ℝ (D.pieceTail x) (D.pieceHead x) ∩ segment ℝ (D.pieceTail y) (D.pieceHead y) ⊆
      ({D.pieceTail x, D.pieceHead x} : Set (ℝ × ℝ)) ∩ {D.pieceTail y, D.pieceHead y} := by
  classical
  by_cases hs : ∃ c i j, x = .inr (c, i) ∧ y = .inr (c, j)
  · obtain ⟨c, i, j, rfl, rfl⟩ := hs
    exact ladder_meet (D.strands_cross c).1 (D.strands_cross c).2 (by simpa using hxy)
  · set r : D.State := fun c =>
      if x = .inr (c, 3) ∨ y = .inr (c, 3) then 0 else Fin.last _ with hr
    have key : ∀ z : D.Piece, z = x ∨ z = y → D.pieceThickness r z ≠ 0 := by
      rintro (e | ⟨c, i⟩) hz
      · have he : D.IsPlain e := hz.elim (fun h => hx e h.symm) fun h => hy e h.symm
        simp [pieceThickness, he, (D.colour_pos e).ne']
      · have h0 : i ≠ 3 → (r c : ℕ) = min (D.leftColour c) (D.rightColour c) := by
          intro hi
          have : ¬(x = .inr (c, 3) ∨ y = .inr (c, 3)) := by
            rintro (h | h) <;> rcases hz with h' | h' <;>
              first
                | exact hs ⟨c, _, _, h'.symm, h⟩
                | exact hs ⟨c, _, _, h, h'.symm⟩
                | (subst h; simp [hi] at h')
          simp [hr, this]
        have h3 : i = 3 → (r c : ℕ) = 0 := by
          rintro rfl
          have : x = .inr (c, 3) ∨ y = .inr (c, 3) := hz.imp Eq.symm Eq.symm
          simp [hr, this]
        have ha := D.leftColour_pos c
        have hb := D.rightColour_pos c
        fin_cases i <;> (first | have h := h0 (by decide) | have h := h3 rfl) <;>
          clear h0 h3 <;> simp [pieceThickness, ladderLabel, rung, -Fin.val_eq_zero_iff] <;> omega
    exact D.piece_meet r hxy (key x (.inl rfl)) (key y (.inr rfl))

/-- A linear form takes at each corner of a crossing a value below those at the other corners. -/
theorem exists_form_lt_corner (c : Fin D.numCrossings) {k : Fin 8} (hk : k < 4) :
    ∃ α β : ℝ, ∀ j : Fin 8, j < 4 → j ≠ k →
      α * (D.node c k).1 + β * (D.node c k).2 < α * (D.node c j).1 + β * (D.node c j).2 := by
  obtain ⟨hd, X, hX, hX'⟩ := D.strands_cross c
  obtain ⟨a, p, ha, hp, hap, rfl⟩ := hX
  obtain ⟨a', q, ha', hq, haq, he⟩ := hX'
  obtain rfl : a = 1 - p := eq_sub_iff_add_eq.2 hap
  obtain rfl : a' = 1 - q := by linarith
  simp only [node, ladderNode]
  generalize D.tail (D.leftStrand c) = BL at hd he ⊢
  generalize D.head (D.leftStrand c) = TR at hd he ⊢
  generalize D.tail (D.rightStrand c) = BR at hd he ⊢
  generalize D.head (D.rightStrand c) = TL at hd he ⊢
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  set d : ℝ := (TR.1 - BL.1) * (TL.2 - BR.2) - (TR.2 - BL.2) * (TL.1 - BR.1) with hdd
  have hd2 : 0 < d * d := mul_self_pos.2 hd
  have hp' := mul_pos hp hd2
  have hp'' := mul_pos (show 0 < 1 - p from ha) hd2
  have hq' := mul_pos hq hd2
  have hq'' := mul_pos (show 0 < 1 - q by linarith) hd2
  have f1 : d * (TL.2 - BR.2) * (BR.1 - BL.1) - d * (TL.1 - BR.1) * (BR.2 - BL.2) = p * (d * d) := by
    linear_combination d * (TL.2 - BR.2) * h1 - d * (TL.1 - BR.1) * h2 - p * d * hdd
  have f2 : d * (TL.2 - BR.2) * (TR.1 - BL.1) - d * (TL.1 - BR.1) * (TR.2 - BL.2) = d * d := by
    linear_combination -d * hdd
  have g1 : -(d * (TR.2 - BL.2)) * (BL.1 - BR.1) + d * (TR.1 - BL.1) * (BL.2 - BR.2) =
      q * (d * d) := by
    linear_combination d * (TR.2 - BL.2) * h1 - d * (TR.1 - BL.1) * h2 - q * d * hdd
  have g2 : -(d * (TR.2 - BL.2)) * (TL.1 - BR.1) + d * (TR.1 - BL.1) * (TL.2 - BR.2) = d * d := by
    linear_combination -d * hdd
  clear h1 h2 he hdd
  fin_cases k
  · refine ⟨d * (TL.2 - BR.2), -(d * (TL.1 - BR.1)), fun j hj hne => ?_⟩
    fin_cases j <;> first
      | exact absurd hj (by decide)
      | exact absurd rfl hne
      | (simp; linarith)
  · refine ⟨-(d * (TR.2 - BL.2)), d * (TR.1 - BL.1), fun j hj hne => ?_⟩
    fin_cases j <;> first
      | exact absurd hj (by decide)
      | exact absurd rfl hne
      | (simp; linarith)
  · refine ⟨-(d * (TL.2 - BR.2)), d * (TL.1 - BR.1), fun j hj hne => ?_⟩
    fin_cases j <;> first
      | exact absurd hj (by decide)
      | exact absurd rfl hne
      | (simp; linarith)
  · refine ⟨d * (TR.2 - BL.2), -(d * (TR.1 - BL.1)), fun j hj hne => ?_⟩
    fin_cases j <;> first
      | exact absurd hj (by decide)
      | exact absurd rfl hne
      | (simp; linarith)
  all_goals exact absurd hk (by decide)

/-- A linear form separates a corner of a crossing from the quadrilateral of the inner points,
and is least there at the inner point next to the corner. -/
theorem exists_form_inner (c : Fin D.numCrossings) {k : Fin 8} (hk : k < 4) :
    ∃ α β : ℝ, α * (D.node c k).1 + β * (D.node c k).2 <
        α * (D.node c (k + 4)).1 + β * (D.node c (k + 4)).2 ∧
      ∀ z ∈ convexHull ℝ (Set.range
        ![D.node c 5, D.node c 4, D.node c 7, D.node c 6]),
        α * (D.node c (k + 4)).1 + β * (D.node c (k + 4)).2 ≤ α * z.1 + β * z.2 := by
  obtain ⟨α, β, h⟩ := D.exists_form_lt_corner c hk
  refine ⟨α, β, ?_, fun z hz => ?_⟩
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    clear h
    fin_cases k <;> first
      | exact absurd hk (by decide)
      | (simp [node, ladderNode, ladderCentre, halfway] at h0 h1 h2 h3 ⊢; linarith)
  · refine convexHull_min ?_ (fun x hx y hy s t hs ht hst => ?_) hz
      (s := Set.range ![D.node c 5, D.node c 4, D.node c 7, D.node c 6])
      (t := {z | α * (D.node c (k + 4)).1 + β * (D.node c (k + 4)).2 ≤ α * z.1 + β * z.2})
    · rintro _ ⟨j, rfl⟩
      simp only [Set.mem_ofPred_eq]
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h3 := h 3 (by decide)
      clear h
      fin_cases k <;> fin_cases j <;> first
        | exact absurd hk (by decide)
        | (simp [node, ladderNode, halfway] at h0 h1 h2 h3 ⊢ <;> linarith)
    · simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hx hy ⊢
      obtain rfl : t = 1 - s := eq_sub_iff_add_eq'.2 hst
      have := mul_le_mul_of_nonneg_left hx hs
      have := mul_le_mul_of_nonneg_left hy ht
      linarith

/-- No corner of a crossing lies in the quadrilateral of its inner points. -/
theorem corner_notMem_inner_hull (c : Fin D.numCrossings) {k : Fin 8} (hk : k < 4) :
    D.node c k ∉ convexHull ℝ (Set.range ![D.node c 5, D.node c 4, D.node c 7, D.node c 6]) := by
  intro hz
  obtain ⟨α, β, h, hmin⟩ := D.exists_form_inner c hk
  exact absurd h (not_lt.2 (hmin _ hz))

/-- A segment of the diagram that takes part in no crossing, or a segment of a ladder, is a side
of the quadrilateral of the inner points of a crossing or meets it only in a common corner. -/
theorem inner_quad (c : Fin D.numCrossings) {x : D.Piece} (hx : ∀ e, x = .inl e → D.IsPlain e) :
    (∃ j, ({D.pieceTail x, D.pieceHead x} : Set (ℝ × ℝ)) =
        {![D.node c 5, D.node c 4, D.node c 7, D.node c 6] j,
          ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 1)}) ∨
      convexHull ℝ (Set.range ![D.node c 5, D.node c 4, D.node c 7, D.node c 6]) ∩
          segment ℝ (D.pieceTail x) (D.pieceHead x) ⊆
        Set.range ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∩
          {D.pieceTail x, D.pieceHead x} := by
  have hsub : convexHull ℝ (Set.range ![D.node c 5, D.node c 4, D.node c 7, D.node c 6]) ⊆
      convexHull ℝ {D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
        D.head (D.underEdge c)} := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    fin_cases j
    exacts [D.node_mem_hull c 5, D.node_mem_hull c 4, D.node_mem_hull c 7, D.node_mem_hull c 6]
  have hfar : ∀ z ∈ convexHull ℝ (Set.range ![D.node c 5, D.node c 4, D.node c 7, D.node c 6]),
      z ∉ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
        D.head (D.underEdge c)} : Set (ℝ × ℝ)) := by
    intro z hz hc
    obtain ⟨k, hk, rfl⟩ := D.exists_corner c hc
    exact D.corner_notMem_inner_hull c hk hz
  rcases x with e | ⟨c', i⟩
  · refine Or.inr fun z hz => absurd ?_ (hfar z hz.1)
    exact (D.quad_edge c e (Ne.symm (hx e rfl c).1) (Ne.symm (hx e rfl c).2)
      ⟨hsub hz.1, hz.2⟩).1
  · by_cases hc : c' = c
    · subst hc
      have meet : ∀ k : Fin 8, k < 4 → ∀ z ∈ convexHull ℝ (Set.range
          ![D.node c' 5, D.node c' 4, D.node c' 7, D.node c' 6]),
          z ∈ segment ℝ (D.node c' k) (D.node c' (k + 4)) → z = D.node c' (k + 4) := by
        intro k hk z hz hs
        obtain ⟨α, β, h, hmin⟩ := D.exists_form_inner c' hk
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
        have hm := hmin _ hz
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hm
        obtain rfl : b = 1 - a := by linarith
        obtain rfl : a = 0 := by nlinarith
        simp
      fin_cases i
      · refine Or.inr fun z hz => ?_
        obtain rfl := meet 0 (by decide) z hz.1 hz.2
        exact ⟨⟨1, rfl⟩, .inr rfl⟩
      · refine Or.inr fun z hz => ?_
        obtain rfl := meet 1 (by decide) z hz.1 hz.2
        exact ⟨⟨0, rfl⟩, .inr rfl⟩
      · exact .inl ⟨1, rfl⟩
      · exact .inl ⟨3, Set.pair_comm _ _⟩
      · exact .inl ⟨0, rfl⟩
      · exact .inl ⟨2, rfl⟩
      · refine Or.inr fun z hz => ?_
        obtain rfl := meet 2 (by decide) z hz.1 (by
          rw [segment_symm]; exact hz.2)
        exact ⟨⟨3, rfl⟩, .inl rfl⟩
      · refine Or.inr fun z hz => ?_
        obtain rfl := meet 3 (by decide) z hz.1 (by
          rw [segment_symm]; exact hz.2)
        exact ⟨⟨2, rfl⟩, .inl rfl⟩
    · refine Or.inr fun z hz => absurd ?_ (hfar z hz.1)
      exact (D.quad_quad c c' (Ne.symm hc) ⟨hsub hz.1,
        (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c' _) (D.node_mem_hull c' _)
          hz.2⟩).1

/-- The inner points of a crossing form a convex quadrilateral. -/
theorem inner_convex (c : Fin D.numCrossings) :
    (∀ j : Fin 4, 0 < det2
        (![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 1) -
          ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] j)
        (![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 2) -
          ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 1))) ∨
      ∀ j : Fin 4, det2
        (![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 1) -
          ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] j)
        (![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 2) -
          ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 1)) < 0 := by
  obtain ⟨hd, X, hX, hX'⟩ := D.strands_cross c
  obtain ⟨a, p, ha, hp, hap, rfl⟩ := hX
  obtain ⟨a', q, ha', hq, haq, he⟩ := hX'
  obtain rfl : a = 1 - p := eq_sub_iff_add_eq.2 hap
  obtain rfl : a' = 1 - q := eq_sub_iff_add_eq.2 haq
  simp only [node, ladderNode]
  generalize D.tail (D.leftStrand c) = BL at hd he ⊢
  generalize D.head (D.leftStrand c) = TR at hd he ⊢
  generalize D.tail (D.rightStrand c) = BR at hd he ⊢
  generalize D.head (D.rightStrand c) = TL at hd he ⊢
  obtain ⟨u, rfl⟩ : ∃ u, TR = BL + u := ⟨TR - BL, by simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, TL = BR + v := ⟨TL - BR, by simp⟩
  obtain rfl : BR = BL + p • u - q • v := by
    linear_combination (norm := module) he
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left] at hd
  rcases hd.lt_or_gt with h | h
  · have := mul_neg_of_pos_of_neg hp h
    have := mul_neg_of_pos_of_neg hq h
    have := mul_neg_of_pos_of_neg (show 0 < 1 - p from ha) h
    have := mul_neg_of_pos_of_neg (show 0 < 1 - q from ha') h
    refine Or.inl fun j => ?_
    fin_cases j <;> simp [det2, halfway, ladderCentre] <;> ring_nf at * <;> linarith
  · have := mul_pos hp h
    have := mul_pos hq h
    have := mul_pos (show 0 < 1 - p from ha) h
    have := mul_pos (show 0 < 1 - q from ha') h
    refine Or.inr fun j => ?_
    fin_cases j <;> simp [det2, halfway, ladderCentre] <;> ring_nf at * <;> linarith

/-- At most three pieces meet at a point. -/
theorem ncard_neighbours_le (p : ℝ × ℝ) :
    Set.ncard {q | ∃ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) ∧
      (D.pieceTail x = p ∧ D.pieceHead x = q ∨ D.pieceTail x = q ∧ D.pieceHead x = p)} ≤ 3 := by
  by_cases h : ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ D.node c k = p
  · obtain ⟨c, k, hk, rfl⟩ := h
    obtain ⟨s, hs, hmem⟩ : ∃ s : Finset (Fin 8), s.card ≤ 3 ∧
        ∀ i, (ladderSource i = k → ladderTarget i ∈ s) ∧ (ladderTarget i = k → ladderSource i ∈ s) :=
      by
        fin_cases k <;> first
          | exact absurd hk (by decide)
          | exact ⟨{0, 5, 7}, by decide, by decide⟩
          | exact ⟨{1, 4, 6}, by decide, by decide⟩
          | exact ⟨{2, 5, 7}, by decide, by decide⟩
          | exact ⟨{3, 4, 6}, by decide, by decide⟩
    refine le_trans (Set.ncard_le_ncard (t := (s.image (D.node c) : Set (ℝ × ℝ))) ?_
      (Finset.finite_toSet _)) ?_
    · rintro q ⟨x, hx, hxq⟩
      rcases x with e | ⟨c', i⟩
      · rcases hxq with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h.symm (D.inner_ne_end c hk e).1
        · exact absurd h.symm (D.inner_ne_end c hk e).2
      · rcases hxq with ⟨h, rfl⟩ | ⟨rfl, h⟩ <;>
          obtain ⟨rfl, hi⟩ := D.inner_inj hk h.symm <;>
          refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, ?_, rfl⟩)
        · exact (hmem i).1 hi.symm
        · exact (hmem i).2 hi.symm
    · rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans hs
  · simp only [not_exists, not_and] at h
    have hin : ∀ {x : D.Piece}, (∀ e, x = .inl e → D.IsPlain e) → D.pieceTail x = p →
        ∃ e, D.tail e = p ∧ (x = .inl e ∧ D.IsPlain e ∨
          ∃ c, x = .inr (c, 0) ∧ D.leftStrand c = e ∨ x = .inr (c, 1) ∧ D.rightStrand c = e) := by
      rintro (e | ⟨c, i⟩) hx hp
      · exact ⟨e, hp, .inl ⟨rfl, hx e rfl⟩⟩
      · fin_cases i <;> first
          | exact absurd hp (h c 4 (by decide))
          | exact absurd hp (h c 5 (by decide))
          | exact absurd hp (h c 6 (by decide))
          | exact absurd hp (h c 7 (by decide))
          | exact ⟨_, hp, .inr ⟨c, .inl ⟨rfl, rfl⟩⟩⟩
          | exact ⟨_, hp, .inr ⟨c, .inr ⟨rfl, rfl⟩⟩⟩
    have hout : ∀ {x : D.Piece}, (∀ e, x = .inl e → D.IsPlain e) → D.pieceHead x = p →
        ∃ e, D.head e = p ∧ (x = .inl e ∧ D.IsPlain e ∨
          ∃ c, x = .inr (c, 6) ∧ D.leftStrand c = e ∨ x = .inr (c, 7) ∧ D.rightStrand c = e) := by
      rintro (e | ⟨c, i⟩) hx hp
      · exact ⟨e, hp, .inl ⟨rfl, hx e rfl⟩⟩
      · fin_cases i <;> first
          | exact absurd hp (h c 4 (by decide))
          | exact absurd hp (h c 5 (by decide))
          | exact absurd hp (h c 6 (by decide))
          | exact absurd hp (h c 7 (by decide))
          | exact ⟨_, hp, .inr ⟨c, .inl ⟨rfl, rfl⟩⟩⟩
          | exact ⟨_, hp, .inr ⟨c, .inr ⟨rfl, rfl⟩⟩⟩
    have unique : ∀ (i j : Fin 8) {x y : D.Piece} {e : Fin D.numEdges},
        (x = .inl e ∧ D.IsPlain e ∨
          ∃ c, x = .inr (c, i) ∧ D.leftStrand c = e ∨ x = .inr (c, j) ∧ D.rightStrand c = e) →
        (y = .inl e ∧ D.IsPlain e ∨
          ∃ c, y = .inr (c, i) ∧ D.leftStrand c = e ∨ y = .inr (c, j) ∧ D.rightStrand c = e) →
        x = y := by
      intro i j x y e hx hy
      rcases hx with ⟨rfl, hp⟩ | ⟨c, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ <;>
        rcases hy with ⟨rfl, hp'⟩ | ⟨c', ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩⟩
      all_goals first
        | rfl
        | exact absurd hc ((D.isPlain_iff e).1 hp' (.inl c))
        | exact absurd hc ((D.isPlain_iff e).1 hp' (.inr c))
        | exact absurd hc' ((D.isPlain_iff e).1 hp (.inl c'))
        | exact absurd hc' ((D.isPlain_iff e).1 hp (.inr c'))
        | exact congrArg (fun c => Sum.inr (c, i))
            (Sum.inl_injective (D.strands_injective (a₁ := .inl c) (a₂ := .inl c')
              (hc.trans hc'.symm)))
        | exact congrArg (fun c => Sum.inr (c, j))
            (Sum.inr_injective (D.strands_injective (a₁ := .inr c) (a₂ := .inr c')
              (hc.trans hc'.symm)))
        | exact absurd (D.strands_injective (a₁ := .inl c) (a₂ := .inr c') (hc.trans hc'.symm))
            Sum.inl_ne_inr
        | exact absurd (D.strands_injective (a₁ := .inr c) (a₂ := .inl c') (hc.trans hc'.symm))
            Sum.inr_ne_inl
    have tails : ∀ e e', D.tail e = p → D.tail e' = p → e = e' := by
      intro e e' he he'
      obtain ⟨f, hf, -⟩ := D.existsUnique_prev e
      exact (D.existsUnique_next f).unique hf.symm (he'.trans (he.symm.trans hf.symm))
    have heads : ∀ e e', D.head e = p → D.head e' = p → e = e' := by
      intro e e' he he'
      obtain ⟨f, hf, -⟩ := D.existsUnique_next e
      exact (D.existsUnique_prev f).unique hf.symm (he'.trans (he.symm.trans hf.symm))
    have hT : {q | ∃ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) ∧
        D.pieceTail x = p ∧ D.pieceHead x = q}.Subsingleton := by
      rintro _ ⟨x, hx, hxp, rfl⟩ _ ⟨y, hy, hyp, rfl⟩
      obtain ⟨e, he, hxe⟩ := hin hx hxp
      obtain ⟨e', he', hye⟩ := hin hy hyp
      rw [tails e e' he he'] at hxe
      rw [unique 0 1 hxe hye]
    have hH : {q | ∃ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) ∧
        D.pieceTail x = q ∧ D.pieceHead x = p}.Subsingleton := by
      rintro _ ⟨x, hx, rfl, hxp⟩ _ ⟨y, hy, rfl, hyp⟩
      obtain ⟨e, he, hxe⟩ := hout hx hxp
      obtain ⟨e', he', hye⟩ := hout hy hyp
      rw [heads e e' he he'] at hxe
      rw [unique 6 7 hxe hye]
    refine le_trans (Set.ncard_le_ncard (t := _ ∪ _) ?_ (hT.finite.union hH.finite))
      (le_trans (Set.ncard_union_le _ _) ?_)
    · rintro q ⟨x, hx, hxq | hxq⟩
      · exact .inl ⟨x, hx, hxq⟩
      · exact .inr ⟨x, hx, hxq⟩
    · have h1 := (haveI := hT.finite.to_subtype; Set.ncard_le_one_iff_subsingleton.2 hT)
      have h2 := (haveI := hH.finite.to_subtype; Set.ncard_le_one_iff_subsingleton.2 hH)
      omega

/-- The flow of a resolution is that of its pieces. -/
theorem netFlow_resolution (r : D.State) (p q : ℝ × ℝ) :
    (D.resolution r).netFlow p q = ∑ x, (D.pieceThickness r x : ℤ) *
      ((if D.pieceTail x = p ∧ D.pieceHead x = q then 1 else 0) -
        (if D.pieceTail x = q ∧ D.pieceHead x = p then 1 else 0)) := by
  classical
  have e : ∀ (C : D.Piece → Prop) [DecidablePred C],
      ∑ i, (if C (D.pieceAt r i) then (D.pieceThickness r (D.pieceAt r i) : ℤ) else 0) =
        ∑ x, (D.pieceThickness r x : ℤ) * if C x then 1 else 0 := by
    intro C _
    have := congrArg (Nat.cast (R := ℤ))
      (D.sum_pieceAt r fun x => if C x then D.pieceThickness r x else 0)
    push_cast at this
    refine this.trans (Finset.sum_congr rfl fun x _ => ?_)
    split_ifs <;> simp_all
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← e fun x => D.pieceTail x = p ∧ D.pieceHead x = q,
    ← e fun x => D.pieceTail x = q ∧ D.pieceHead x = p]
  simp only [PlaneWeb.netFlow, Finset.sum_filter]
  congr 1

/-- Every segment of a resolution is a piece that avoids the crossings or lies in a ladder. -/
theorem exists_piece_of_union (r r' : D.State)
    (x : Fin (D.resolution r).numEdges ⊕ Fin (D.resolution r').numEdges) :
    ∃ y : D.Piece, (∀ e, y = .inl e → D.IsPlain e) ∧
      unionTail (D.resolution r) (D.resolution r') x = D.pieceTail y ∧
      unionHead (D.resolution r) (D.resolution r') x = D.pieceHead y := by
  rcases x with i | i
  · exact ⟨D.pieceAt r i, fun e h => D.isPlain_of_present r (h ▸ D.pieceThickness_pieceAt r i),
      rfl, rfl⟩
  · exact ⟨D.pieceAt r' i, fun e h => D.isPlain_of_present r' (h ▸ D.pieceThickness_pieceAt r' i),
      rfl, rfl⟩

/-- Two resolutions that differ only at one crossing, where the second has one step more, differ
by a square step around the inner points of that ladder. -/
theorem isSquareStep_resolution {r r' : D.State} {c : Fin D.numCrossings}
    (hne : ∀ c', c' ≠ c → r' c' = r c') (hc : (r' c : ℕ) = r c + 1) :
    IsSquareStep (D.resolution r) (D.resolution r')
      ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] := by
  refine ⟨D.inner_convex c, fun p q => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, fun p => ?_⟩
  · classical
    rw [D.netFlow_resolution, D.netFlow_resolution, add_sub_assoc, ← sub_eq_iff_eq_add',
      ← Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
    obtain ⟨ind, hind⟩ : ∃ ind : Prop → ℤ, ∀ P [Decidable P], ind P = if P then 1 else 0 :=
      ⟨fun P => if P then 1 else 0, by intro P _; by_cases h : P <;> simp [h]⟩
    have hand : ∀ (A B : Prop) [Decidable (A ∧ B)],
        (if A ∧ B then (1 : ℤ) else 0) = ind A * ind B := by
      intro A B _
      rw [hind A, hind B]
      split_ifs <;> simp_all
    push_cast
    simp only [← sub_mul, hand]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_zero, zero_add,
      Finset.sum_eq_single c]
    · have h1 := D.rung_le r c
      have h2 := D.rung_le r' c
      have h3 := D.le_rung r c
      have hs : D.rung r' c = D.rung r c + 1 := by simp only [rung]; omega
      simp only [Fin.sum_univ_eight, Fin.sum_univ_four, pieceThickness, pieceTail, pieceHead,
        Sum.elim_inr, ladderSource, ladderTarget, ladderLabel, hs]
      simp only [Matrix.cons_val, show (0 : Fin 4) + 1 = 1 from rfl,
        show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
        show (3 : Fin 4) + 1 = 0 from rfl, sub_self, zero_mul, add_zero, zero_add]
      have e3 : ((D.rightColour c - (D.rung r c + 1) : ℕ) : ℤ) -
          ((D.rightColour c - D.rung r c : ℕ) : ℤ) = -1 := by omega
      have e5 : ((D.leftColour c + (D.rung r c + 1) - D.rightColour c : ℕ) : ℤ) -
          ((D.leftColour c + D.rung r c - D.rightColour c : ℕ) : ℤ) = 1 := by omega
      rw [e3, e5]
      push_cast
      ring
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun i _ => by simp [pieceThickness, rung, hne c' hc']
    · simp
    · intro e _
      simp [pieceThickness]
  · obtain ⟨a, ha, hat, hah⟩ := D.exists_piece_of_union r r' x
    obtain ⟨b, hb, hbt, hbh⟩ := D.exists_piece_of_union r r' y
    rw [hat, hah, hbt, hbh]
    by_cases hab : a = b
    · exact .inl (by subst hab; exact ⟨rfl, rfl⟩)
    · exact .inr (D.piece_meet_of_isPlain hab ha hb)
  · obtain ⟨a, ha, hat, hah⟩ := D.exists_piece_of_union r r' x
    obtain ⟨b, hb, hbt, hbh⟩ := D.exists_piece_of_union r r' y
    rw [hat, hah, hbt, hbh]
    rintro ⟨h1, h2⟩
    have hab : a ≠ b := by
      rintro rfl
      exact D.pieceTail_ne_pieceHead a h1
    obtain ⟨m, hm, hm1, hm2⟩ : ∃ m, m ∈ segment ℝ (D.pieceTail a) (D.pieceHead a) ∧
        m ≠ D.pieceTail a ∧ m ≠ D.pieceHead a := by
      have hne := D.pieceTail_ne_pieceHead a
      refine ⟨(1 / 2 : ℝ) • D.pieceTail a + (1 / 2 : ℝ) • D.pieceHead a,
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, fun e => hne ?_,
          fun e => hne ?_⟩ <;> refine smul_right_injective _ (show (1 / 2 : ℝ) ≠ 0 by norm_num) ?_
      · linear_combination (norm := module) -e
      · linear_combination (norm := module) e
    have hb' : m ∈ segment ℝ (D.pieceTail b) (D.pieceHead b) := by
      rw [← h1, ← h2, segment_symm]
      exact hm
    rcases (D.piece_meet_of_isPlain hab ha hb ⟨hm, hb'⟩).1 with h | h
    exacts [hm1 h, hm2 h]
  · obtain ⟨a, ha, hat, hah⟩ := D.exists_piece_of_union r r' x
    rw [hat, hah]
    exact D.inner_quad c ha
  · refine le_trans (Set.ncard_le_ncard ?_ ?_) (D.ncard_neighbours_le p)
    · rintro q ⟨x, hx⟩
      obtain ⟨a, ha, hat, hah⟩ := D.exists_piece_of_union r r' x
      rw [hat, hah] at hx
      exact ⟨a, ha, hx⟩
    · refine ((Set.finite_range D.pieceHead).union (Set.finite_range D.pieceTail)).subset ?_
      rintro q ⟨a, -, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
      · exact .inl ⟨a, rfl⟩
      · exact .inr ⟨a, rfl⟩

/-- Two resolutions that differ only at one crossing, where the first has one step more, differ by
a square step around the inner points of that ladder, taken the other way round. -/
theorem isSquareStep_resolution_symm {r r' : D.State} {c : Fin D.numCrossings}
    (hne : ∀ c', c' ≠ c → r' c' = r c') (hc : (r' c : ℕ) = r c + 1) :
    IsSquareStep (D.resolution r') (D.resolution r)
      ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] := by
  have e : ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] =
      ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∘ Fin.rev := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact (D.isSquareStep_resolution hne hc).symm

end DrawnDiagram

end GlFoam
