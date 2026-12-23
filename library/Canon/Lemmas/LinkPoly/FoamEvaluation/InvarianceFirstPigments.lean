/-
The colourings at a curl pulled straight.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.FarColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps

/-!
# Colourings at a curl

The circle of a smoothed curl carries one pigment, and off it a colouring is one of the diagram
with the curl pulled straight, so this adds a pigment to the colourings.  At the thick curl the
loop carries one pigment as well, so the strand goes straight on and the crossing can be smoothed;
the smoothed colourings that come from there are those whose circle and strand differ.

* `GlFoam.DrawnDiagram.colouringsEquiv`: colourings of a resolution as pigments on pieces.
* `GlFoam.DrawnDiagram.CurlStraightening.exists_join`: a colouring and a pigment for the circle.
* `GlFoam.DrawnDiagram.exists_thick`: the colourings of a thick crossing passed straight on.
-/

namespace GlFoam

namespace DrawnDiagram

open PlaneWeb

variable {D : DrawnDiagram} {N : ℕ} {c : Fin D.numCrossings} {l : Bool} {r r' : D.State}
  {g : D.Piece → ℕ} {κ κ' κ'' : D.Piece → Finset (Fin N)}

open Classical in
/-- The colourings of a resolution are the colourings on its pieces. -/
noncomputable def colouringsEquiv (D : DrawnDiagram) (N : ℕ) (r : D.State) :
    {γ // γ ∈ (D.resolution r).colourings N} ≃
      {κ : D.Piece → Finset (Fin N) // D.IsPieceColouring (D.pieceThickness r) κ} where
  toFun γ := ⟨D.pieceColour r γ.1, by
    have h : (D.resolution r).IsColouring γ.1 := (Finset.mem_filter.1 γ.2).2
    refine ⟨D.card_pieceColour h.1, (D.isColouring_pieces_iff (D.card_pieceColour h.1)).1 ?_⟩
    simpa only [D.pieceColour_pieceAt] using h⟩
  invFun κ := ⟨fun e => κ.1 (D.pieceAt r e),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (D.isColouring_pieces_iff κ.2.card).2 κ.2.flow⟩⟩
  left_inv γ := Subtype.ext (funext fun e => D.pieceColour_pieceAt γ.1 e)
  right_inv κ := Subtype.ext (D.pieceColour_comp κ.2.card)

/-- The entry and the exit of a side are present in every resolution. -/
theorem pieceThickness_exit_entry (hD : ∀ e, D.colour e = 1) (r : D.State)
    (c : Fin D.numCrossings) (l : Bool) :
    D.pieceThickness r (.inr (c, bigonExit l)) = 1 ∧
      D.pieceThickness r (.inr (c, bigonEntry l)) = 1 := by
  cases l <;>
    simp [pieceThickness, ladderLabel, bigonExit, bigonEntry, leftColour, rightColour, hD]

/-- The piece by which the strand passes a smoothed curl is not on the circle. -/
theorem through_notMem (c : Fin D.numCrossings) (l : Bool) :
    .inr (c, bigonEntry !l) ∉ D.bigonSide l false c c := by
  intro h
  rcases IsAntiBigon.mem_side h with ⟨e, he, -⟩ | ⟨d, i, he, -, hi⟩
  · exact Sum.inr_ne_inl he
  · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective he)
    cases l <;> simp [bigonEntry, bigonExit, bigonInner] at hi

/-- **The pigments of a loop.**  Along the loop of a curl the pigments stay. -/
theorem IsPieceColouring.loop (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g)
    (hD : ∀ e, D.colour e = 1) (hc : D.arcEnd (c, !l) = (c, l)) :
    κ (.inr (c, bigonEntry l)) = κ (.inr (c, bigonExit l)) ∧
      ∀ k < D.arcLength (c, !l),
        κ (.inl (D.succEdge^[k + 1] (D.strand (c, !l)))) = κ (.inr (c, bigonExit l)) := by
  obtain ⟨hx, hy⟩ := pieceThickness_exit_entry hD r c l
  have key : ∀ n ≤ D.arcLength (c, !l), ∀ z, D.pieceThickness r z ≠ 0 →
      D.pieceTail z = D.head (D.succEdge^[n] (D.strand (c, !l))) →
        κ z = κ (.inr (c, bigonExit l)) := by
    intro n
    induction n with
    | zero =>
      exact fun _ z hz ht => (hκ.eq_of_meet hg (x := .inr (c, bigonExit l)) (by omega) hz
        (IsAntiBigon.head_exit c) ht).symm
    | succ n ih =>
      intro hn z hz ht
      have hp : D.pieceThickness r (.inl (D.succEdge^[n + 1] (D.strand (c, !l)))) ≠ 0 := by
        have h := D.isPlain_iterate (x := (c, !l)) (k := n) (by omega)
        simp only [pieceThickness, Sum.elim_inl, if_pos h, hD]
        omega
      rw [← ih (by omega) _ hp (by
        show D.tail _ = _
        rw [Function.iterate_succ_apply', D.tail_succEdge])]
      exact (hκ.eq_of_meet hg hp hz rfl ht).symm
  refine ⟨key _ le_rfl _ (by omega) ?_, fun k hk => key k (by omega) _ ?_ ?_⟩
  · show D.node c (ladderSource (bigonEntry l)) = _
    rw [IsAntiBigon.tail_entry, ← hc, D.strand_arcEnd, Function.iterate_succ_apply',
      D.tail_succEdge]
  · have h := D.isPlain_iterate (x := (c, !l)) hk
    simp only [pieceThickness, Sum.elim_inl, if_pos h, hD]
    omega
  · show D.tail _ = _
    rw [Function.iterate_succ_apply', D.tail_succEdge]

/-- The circle of a smoothed curl carries one set of pigments. -/
theorem IsPieceColouring.circle (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hD : ∀ e, D.colour e = 1) (hc : D.arcEnd (c, !l) = (c, l)) (hr : (r c : ℕ) = 0) {x : D.Piece}
    (hx : x ∈ D.bigonSide l false c c) : κ x = κ (.inr (c, bigonExit l)) := by
  obtain ⟨he, hp⟩ := hκ.loop (D.isThinning_pieceThickness r) hD hc
  obtain ⟨-, -, h2, h3⟩ := hκ.straight (c := c) (by simp [pieceThickness_smooth hD hr])
    (by simp [pieceThickness_smooth hD hr])
  simp only [bigonSide, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hx
  rcases hx with rfl | ⟨k, rfl⟩ | rfl | ⟨i, hi, rfl⟩
  · rfl
  · exact hp k k.2
  · exact he
  · rw [← he]
    cases l <;> simp [bigonInner] at hi <;> subst hi <;> simp [bigonEntry, h2, h3]

/-- At a thick curl the strand goes straight on. -/
theorem IsPieceColouring.isStraightAt_curl (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hD : ∀ e, D.colour e = 1) (hc : D.arcEnd (c, !l) = (c, l)) (hr : (r c : ℕ) = 1) :
    D.IsStraightAt c κ := by
  have he := (hκ.loop (D.isThinning_pieceThickness r) hD hc).1
  obtain ⟨d₀, d₆, -, -, h2, h2'⟩ := hκ.disjoint (c := c) (by simp [pieceThickness_crossing hD hr])
  cases l
  · exact he
  · simp only [bigonEntry, bigonExit, cond_true] at he
    show κ (.inr (c, 1)) = κ (.inr (c, 6))
    rw [← Finset.union_sdiff_cancel_left d₀, ← h2, h2', ← he,
      Finset.union_sdiff_cancel_right (he ▸ d₆)]

/-- A change from the smoothed to the thick crossing moves the pigment of the right strand. -/
theorem IsPigmentChange.eq_of_thicken {a : Fin N}
    (h : D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ')
    (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
    (hκ' : D.IsPieceColouring (D.pieceThickness r') κ') (hD : ∀ e, D.colour e = 1)
    (hr : (r c : ℕ) = 0) (hr' : (r' c : ℕ) = 1) : κ (.inr (c, 1)) = {a} := by
  have e4 := (h.of_succ (x := .inr (c, 4))
    (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr'])).2
  rw [hκ.eq_empty (by simp [pieceThickness_smooth hD hr]),
    (hκ'.disjoint (c := c) (by simp [pieceThickness_crossing hD hr'])).2.2.1,
    h.eq_of_eq (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr'])] at e4
  simpa using e4

open Classical in
/-- **The colourings of a thick crossing whose strands go straight on there** are those of the
smoothed one whose strands differ, each related to one by a change of pigment. -/
theorem exists_thick_straight (hD : ∀ e, D.colour e = 1) (hne : ∀ d, d ≠ c → r' d = r d)
    (hr : (r c : ℕ) = 0) (hr' : (r' c : ℕ) = 1) :
    ∃ e : {κ : {κ // D.IsPieceColouring (N := N) (D.pieceThickness r) κ} //
          κ.1 (.inr (c, 0)) ≠ κ.1 (.inr (c, 1))} ≃
        {κ : {κ // D.IsPieceColouring (N := N) (D.pieceThickness r') κ} // D.IsStraightAt c κ.1},
      ∀ κ κ', (∃ a, D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ.1 κ'.1.1) ↔
        ∃ h, e ⟨κ, h⟩ = κ' := by
  have parted : ∀ κ κ' : D.Piece → Finset (Fin N), D.IsPieceColouring (D.pieceThickness r) κ →
      D.IsPieceColouring (D.pieceThickness r') κ' → ∀ a,
      D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ κ' →
        κ (.inr (c, 0)) ≠ κ (.inr (c, 1)) := by
    intro κ κ' h h' a ha e
    have hd := (h'.disjoint (c := c) (by simp [pieceThickness_crossing hD hr'])).1
    rw [ha.eq_of_eq (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr']),
      ha.eq_of_eq (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr']), e,
      disjoint_self, Finset.bot_eq_empty, ha.eq_of_thicken h h' hD hr hr'] at hd
    exact Finset.singleton_ne_empty a hd
  have up : ∀ κ : {κ : {κ // D.IsPieceColouring (N := N) (D.pieceThickness r) κ} //
      κ.1 (.inr (c, 0)) ≠ κ.1 (.inr (c, 1))}, ∃ κ' :
        {κ : {κ // D.IsPieceColouring (N := N) (D.pieceThickness r') κ} // D.IsStraightAt c κ.1},
      ∃ a, D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ.1.1 κ'.1.1 := by
    rintro ⟨⟨κ, h⟩, hne'⟩
    obtain ⟨a, κ', h', ha⟩ := exists_thicken hD hne hr hr' h (by
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((h.card (.inr (c, 0))).trans
        (pieceThickness_smooth hD hr 0))
      obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((h.card (.inr (c, 1))).trans
        (pieceThickness_smooth hD hr 1))
      simp only [hp, hq] at hne' ⊢
      simpa using fun e => hne' (by rw [e]))
    have hs : D.IsStraightAt c κ' := by
      have e := (h.straight (c := c) (by simp [pieceThickness_smooth hD hr])
        (by simp [pieceThickness_smooth hD hr])).1
      unfold IsStraightAt at e ⊢
      rwa [← ha.eq_of_eq (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr']),
        ← ha.eq_of_eq (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr'])] at e
    exact ⟨⟨⟨κ', h'⟩, hs⟩, a, ha⟩
  choose f hf using up
  have uniq : ∀ κ κ', (∃ a, D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r')
      κ.1.1 κ'.1.1) → f κ = κ' := by
    rintro κ κ' ⟨a, ha⟩
    obtain ⟨b, hb⟩ := hf κ
    have e := (hb.eq_of_thicken κ.1.2 (f κ).1.2 hD hr hr').symm.trans
      (ha.eq_of_thicken κ.1.2 κ'.1.2 hD hr hr')
    rw [Finset.singleton_inj.1 e] at hb
    exact Subtype.ext (Subtype.ext (hb.unique ha))
  have inj : Function.Injective f := by
    intro κ₁ κ₂ e
    obtain ⟨a, ha⟩ := hf κ₁
    obtain ⟨b, hb⟩ := hf κ₂
    rw [← e] at hb
    have e₁ := ha.eq_of_thicken κ₁.1.2 (f κ₁).1.2 hD hr hr'
    have e₂ := hb.eq_of_thicken κ₂.1.2 (f κ₁).1.2 hD hr hr'
    rw [← ha.eq_of_eq (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr'])]
      at e₁
    rw [← hb.eq_of_eq (by simp [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr']),
      e₁, Finset.singleton_inj] at e₂
    subst e₂
    exact Subtype.ext (Subtype.ext (ha.symm.unique hb.symm))
  have surj : Function.Surjective f := by
    rintro ⟨⟨κ', h'⟩, hs⟩
    obtain ⟨a, κ, h, ha⟩ := exists_smoothen hD (fun d hd => (hne d hd).symm) hr' hr h' hs
    exact ⟨⟨⟨κ, h⟩, parted κ κ' h h' a ha.symm⟩, uniq _ _ ⟨a, ha.symm⟩⟩
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun κ κ' => ⟨fun ⟨a, ha⟩ =>
    ⟨parted _ _ κ.2 κ'.1.2 a ha, uniq _ _ ⟨a, ha⟩⟩, ?_⟩⟩
  rintro ⟨h, rfl⟩
  exact hf ⟨κ, h⟩

open Classical in
/-- **The colourings of a thick crossing passed straight on**, as at a curl: if all their strands
go straight on there, all of them come from the smoothed one. -/
theorem exists_thick (hD : ∀ e, D.colour e = 1) (hne : ∀ d, d ≠ c → r' d = r d)
    (hr : (r c : ℕ) = 0) (hr' : (r' c : ℕ) = 1)
    (hstr : ∀ κ : D.Piece → Finset (Fin N), D.IsPieceColouring (D.pieceThickness r') κ →
      D.IsStraightAt c κ) :
    ∃ e : {κ : {κ // D.IsPieceColouring (N := N) (D.pieceThickness r) κ} //
          κ.1 (.inr (c, 0)) ≠ κ.1 (.inr (c, 1))} ≃
        {κ // D.IsPieceColouring (N := N) (D.pieceThickness r') κ},
      ∀ κ κ', (∃ a, D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r') κ.1 κ'.1) ↔
        ∃ h, e ⟨κ, h⟩ = κ' := by
  obtain ⟨e, he⟩ := exists_thick_straight (N := N) hD hne hr hr'
  refine ⟨e.trans (Equiv.subtypeUnivEquiv fun κ => hstr κ.1 κ.2), fun κ κ' =>
    (he κ ⟨κ', hstr κ'.1 κ'.2⟩).trans (exists_congr fun h => ?_)⟩
  exact Subtype.ext_iff

namespace CurlStraightening

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l : Bool}
  (S : CurlStraightening E D' c l)

open Classical in
/-- A colouring of the straightened diagram with a pigment for the circle. -/
noncomputable def curlColour (κ : E.Piece → Finset (Fin N)) (a : Fin N) :
    D'.Piece → Finset (Fin N) :=
  Function.extend S.piece κ fun y => if y ∈ D'.bigonSide l false c c then {a} else ∅

/-- Its pigments off the circle. -/
theorem curlColour_piece (κ : E.Piece → Finset (Fin N)) (a : Fin N) (x : E.Piece) :
    S.curlColour κ a (S.piece x) = κ x :=
  S.piece_injective.extend_apply _ _ _

/-- Its pigment on the circle. -/
theorem curlColour_mem (κ : E.Piece → Finset (Fin N)) (a : Fin N) {y : D'.Piece}
    (hy : y ∈ D'.bigonSide l false c c) : S.curlColour κ a y = {a} :=
  (Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => S.piece_notMem x (hx ▸ hy)).trans (if_pos hy)

/-- It is empty at the other pieces. -/
theorem curlColour_other (κ : E.Piece → Finset (Fin N)) (a : Fin N) {y : D'.Piece}
    (hy : y ∉ Set.range S.piece) (hy' : y ∉ D'.bigonSide l false c c) :
    S.curlColour κ a y = ∅ :=
  (Function.extend_apply' _ _ _ hy).trans (if_neg hy')

open Classical in
/-- What comes in round the circle goes out. -/
theorem sum_loop_ends (hc : D'.arcEnd (c, !l) = (c, l)) (p : ℝ × ℝ) :
    ∑ j, ((if D'.pieceHead ((D'.bigonSide l false c c).get j) = p then (1 : ℤ) else 0) -
      if D'.pieceTail ((D'.bigonSide l false c c).get j) = p then 1 else 0) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp (Equiv.addRight 1)
    fun j => if D'.pieceTail ((D'.bigonSide l false c c).get j) = p then (1 : ℤ) else 0]
  simp only [(IsAntiBigon.isPath_side hc false).head_get, Equiv.coe_addRight]
  rfl

variable {r : E.State} {R : D'.State} (hR : S.Agrees r R 0)
  (hD : ∀ e, D'.colour e = 1)
  (hc : D'.arcEnd (c, !l) = (c, l))

/-- A sum over pieces of what lives on the straightened diagram and on the circle. -/
theorem sum_piece {M : Type*} [AddCommMonoid M] (f : D'.Piece → M)
    (hf : ∀ y, y ∉ Set.range S.piece → y ∉ D'.bigonSide l false c c → f y = 0) :
    ∑ y, f y = ∑ x, f (S.piece x) + ∑ j, f ((D'.bigonSide l false c c).get j) := by
  have hget : Function.Injective (D'.bigonSide l false c c).get :=
    List.nodup_iff_injective_get.1 nodup_loop
  rw [← Fintype.sum_sumElim]
  exact (Fintype.sum_of_injective (Sum.elim S.piece (D'.bigonSide l false c c).get)
    (S.piece_injective.sumElim hget fun x j e => S.piece_notMem x (e ▸ List.get_mem _ _)) _ f
    (fun y hy => hf y (fun ⟨x, hx⟩ => hy ⟨.inl x, hx⟩) fun hm => hy (by
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 hm
      exact ⟨.inr j, hj⟩)) fun x => by cases x <;> rfl).symm

include hR hD hc in
open Classical in
/-- With a pigment for the circle a colouring is one of the smoothed curl. -/
theorem isPieceColouring_curlColour {κ : E.Piece → Finset (Fin N)}
    (hκ : E.IsPieceColouring (E.pieceThickness r) κ) (a : Fin N) :
    D'.IsPieceColouring (D'.pieceThickness R) (S.curlColour κ a) := by
  refine ⟨fun y => ?_, fun p i => ?_⟩
  · by_cases hy : y ∈ D'.bigonSide l false c c
    · rw [S.curlColour_mem κ a hy, pieceThickness_loopCycle hD hR.2 hy, Finset.card_singleton]
    by_cases hy' : y ∈ Set.range S.piece
    · obtain ⟨x, rfl⟩ := hy'
      rw [S.curlColour_piece, hκ.card, S.thickness_piece hD r R hR.1 hR.2]
    · rw [S.curlColour_other κ a hy' hy, Finset.card_empty]
      by_contra h0
      exact hy' (S.exists_piece R hR.2 y (Ne.symm h0) hy)
  rw [S.sum_piece _ fun y h h' => by simp [S.curlColour_other κ a h h']]
  simp only [S.curlColour_piece, S.head_piece, S.tail_piece,
    S.curlColour_mem κ a (List.get_mem _ _), hκ.flow p i, zero_add, ← Finset.mul_sum]
  rw [sum_loop_ends hc p, mul_zero]

include hR hD hc in
open Classical in
/-- Round the circle there is one pigment. -/
theorem exists_eq_curlColour {κ' : D'.Piece → Finset (Fin N)}
    (hκ' : D'.IsPieceColouring (D'.pieceThickness R) κ') :
    ∃ κ a, E.IsPieceColouring (E.pieceThickness r) κ ∧ κ' = S.curlColour κ a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hκ'.card (.inr (c, bigonExit l))).trans
    (pieceThickness_exit_entry hD R c l).1)
  have e : κ' = S.curlColour (fun x => κ' (S.piece x)) a := by
    funext y
    by_cases hy : y ∈ D'.bigonSide l false c c
    · rw [S.curlColour_mem _ a hy, hκ'.circle hD hc hR.2 hy, ha]
    by_cases hy' : y ∈ Set.range S.piece
    · obtain ⟨x, rfl⟩ := hy'
      rw [S.curlColour_piece]
    · rw [S.curlColour_other _ a hy' hy]
      refine hκ'.eq_empty (by_contra fun h0 => hy' (S.exists_piece R hR.2 y h0 hy))
  refine ⟨fun x => κ' (S.piece x), a, ⟨fun x => ?_, fun p i => ?_⟩, e⟩
  · rw [hκ'.card, S.thickness_piece hD r R hR.1 hR.2]
  have h := hκ'.flow p i
  rw [e, S.sum_piece _ fun y h h' => by simp [S.curlColour_other _ a h h']] at h
  simp only [S.curlColour_piece, S.head_piece, S.tail_piece,
    S.curlColour_mem _ a (List.get_mem _ _), ← Finset.mul_sum] at h
  rwa [sum_loop_ends hc p, mul_zero, add_zero] at h

include hR hD hc in
open Classical in
/-- **A colouring and a pigment for the circle** make a colouring of the smoothed curl. -/
theorem exists_join :
    ∃ e : {κ : E.Piece → Finset (Fin N) // E.IsPieceColouring (E.pieceThickness r) κ} × Fin N ≃
        {κ : D'.Piece → Finset (Fin N) // D'.IsPieceColouring (D'.pieceThickness R) κ},
      ∀ p, (e p).1 = S.curlColour p.1.1 p.2 := by
  refine ⟨Equiv.ofBijective (fun p => ⟨S.curlColour p.1.1 p.2,
    S.isPieceColouring_curlColour hR hD hc p.1.2 p.2⟩) ⟨?_, ?_⟩, fun p => rfl⟩
  · rintro ⟨⟨κ, h⟩, a⟩ ⟨⟨κ₁, h₁⟩, a₁⟩ e
    have e' : S.curlColour κ a = S.curlColour κ₁ a₁ := congrArg Subtype.val e
    have ha := congrFun e' (.inr (c, bigonExit l))
    rw [S.curlColour_mem _ _ (List.mem_cons_self ..), S.curlColour_mem _ _ (List.mem_cons_self ..),
      Finset.singleton_inj] at ha
    obtain rfl : κ = κ₁ := funext fun x => by
      rw [← S.curlColour_piece κ a x, e', S.curlColour_piece]
    rw [ha]
  · rintro ⟨κ', h'⟩
    obtain ⟨κ, a, h, rfl⟩ := S.exists_eq_curlColour hR hD hc h'
    exact ⟨(⟨κ, h⟩, a), rfl⟩

include hR hD hc in
open Classical in
/-- **The step round the circle** on colourings. -/
theorem isPigmentStep_loop_iff (γ : {γ // γ ∈ (E.resolution r).colourings N})
    (γ' : {γ // γ ∈ (D'.resolution R).colourings N}) (a : Fin N) :
    IsPigmentStep γ.1 γ'.1 {a} (D'.loopCycle c l) ↔
      D'.pieceColour R γ'.1 = S.curlColour (E.pieceColour r γ.1) a := by
  have step : ∀ γ'' : Fin (D'.resolution R).numEdges → Finset (Fin N),
      D'.pieceColour R γ'' = S.curlColour (E.pieceColour r γ.1) a →
        IsPigmentStep γ.1 γ'' {a} (D'.loopCycle c l) := by
    intro γ'' e i p q
    rw [pigmentFlow_pieces, pigmentFlow_pieces, e,
      S.sum_piece _ fun y h h' => by simp [S.curlColour_other _ a h h']]
    simp only [S.curlColour_piece, S.curlColour_mem _ a (List.get_mem _ _)]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by simp only [pieceSign, S.head_piece, S.tail_piece]
    · simp only [Finset.mem_singleton, polygonTurns, pieceSign, loopCycle,
        (IsAntiBigon.isPath_side hc false).head_get]
      split_ifs <;> simp only [one_mul, zero_mul, Finset.sum_const_zero]; rfl
  refine ⟨fun h => ?_, step _⟩
  have h' := S.isPieceColouring_curlColour hR hD hc (colouringsEquiv E N r γ).2 a
  have e := congrArg Subtype.val ((colouringsEquiv D' N R).apply_symm_apply ⟨_, h'⟩)
  rw [exchanged_colouring_unique h (step _ e)]
  exact e

end CurlStraightening

end DrawnDiagram

end GlFoam
