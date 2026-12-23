/-
Numbers of colourings near an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiColours

/-!
# Counting colourings near an antiparallel bigon

The pieces outside the bigon keep their pigments under the steps round it, and each side carries
one set of pigments in every state.  So with both crossings smoothed the circle takes any pigment
over any colouring of the web without it, and with one of them thick any pigment but that of the
strand outside there.

* `GlFoam.DrawnDiagram.IsPieceColouring.arc_colour`: a side carries one set.
* `GlFoam.DrawnDiagram.IsAntiBigon.pigmentFlow_outside`: outside pieces keep their pigments.
* `GlFoam.DrawnDiagram.IsAntiBigon.exists_circle_equiv`: colourings with both crossings smoothed.
* `GlFoam.DrawnDiagram.IsAntiBigon.exists_circle_numbering`: the pigments of the circle and of
  the strands outside.
* `GlFoam.DrawnDiagram.IsAntiBigon.card_colourings_digon`: their number with one of them thick.
-/

namespace GlFoam

/-- The colourings of a web as a set. -/
theorem isColouring_of_mem {Γ : PlaneWeb} {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}
    (h : γ ∈ Γ.colourings N) : Γ.IsColouring γ := by
  classical
  exact (Finset.mem_filter.1 h).2

/-- A colouring is in that set. -/
theorem mem_of_isColouring {Γ : PlaneWeb} {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}
    (h : Γ.IsColouring γ) : γ ∈ Γ.colourings N := by
  classical
  exact Finset.mem_filter.2 ⟨Finset.mem_univ γ, h⟩

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {r r' : D.State}

/-- **A side carries one set of pigments**, from the exit at one crossing to the entry at the
other. -/
theorem IsPieceColouring.arc_colour {g : D.Piece → ℕ} {κ : D.Piece → Finset (Fin N)}
    (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning r g) (hD : ∀ e, D.colour e = 1)
    {c c' : Fin D.numCrossings} {l : Bool} (h : D.arcEnd (c, !l) = (c', l)) :
    κ (.inr (c', bigonEntry l)) = κ (.inr (c, bigonExit l)) := by
  have key : ∀ k ≤ D.arcLength (c, !l), ∀ y, D.pieceThickness r y ≠ 0 →
      D.pieceTail y = D.head (D.succEdge^[k] (D.strand (c, !l))) →
        κ y = κ (.inr (c, bigonExit l)) := by
    intro k
    induction k with
    | zero =>
      intro _ y hy hye
      exact (hκ.eq_of_meet (x := .inr (c, bigonExit l)) hg
        (by simp [(pieceThickness_exit_entry hD r c l).1]) hy (IsAntiBigon.head_exit c) hye).symm
    | succ k ih =>
      intro hk y hy hye
      have hp := D.isPlain_iterate (x := (c, !l)) (k := k) (by omega)
      have h0 : D.pieceThickness r (.inl (D.succEdge^[k + 1] (D.strand (c, !l)))) ≠ 0 := by
        simp only [pieceThickness, Sum.elim_inl, if_pos hp, hD]
        exact one_ne_zero
      rw [← ih (by omega) _ h0 (by rw [Function.iterate_succ_apply']; exact D.tail_succEdge _)]
      exact (hκ.eq_of_meet hg h0 hy rfl hye).symm
  refine key _ le_rfl _ (by simp [(pieceThickness_exit_entry hD r c' l).2]) ?_
  show D.node c' (ladderSource (bigonEntry l)) = _
  rw [IsAntiBigon.tail_entry, ← h, D.strand_arcEnd, Function.iterate_succ_apply', D.tail_succEdge]

section Digon

variable {x y : Fin D.numCrossings} {l : Bool} (hD : ∀ e, D.colour e = 1)
  (hne : ∀ d, d ≠ x → r' d = r d) (hrx : (r x : ℕ) = 0) (hx : (r' x : ℕ) = 1)
include hD hne hrx hx

omit hne hrx in
/-- At a digon the strand outside goes straight on at the thick crossing. -/
theorem straight_of_digon {κ : D.Piece → Finset (Fin N)}
    (hκ : D.IsPieceColouring (D.pieceThickness r') κ) (hry : (r' y : ℕ) = 0)
    (hto : D.arcEnd (x, !l) = (y, l)) (hfro : D.arcEnd (y, !l) = (x, l)) :
    D.IsStraightAt x κ := by
  have hT := D.isThinning_pieceThickness r'
  obtain ⟨hsy, hy0, -, -⟩ := hκ.straight (c := y) (by simp [pieceThickness_smooth hD hry])
    (by simp [pieceThickness_smooth hD hry])
  obtain ⟨d₁, d₂, -, -, s₁, s₂⟩ := hκ.disjoint (c := x) (by simp [pieceThickness_crossing hD hx])
  have hpass : κ (.inr (x, bigonEntry l)) = κ (.inr (x, bigonExit l)) := by
    rw [hκ.arc_colour hT hD hfro, ← hκ.arc_colour hT hD hto]
    cases l
    exacts [hsy.symm, hy0.symm]
  cases l
  · exact hpass
  · simp only [bigonEntry, bigonExit, cond_true] at hpass
    show κ (.inr (x, 1)) = κ (.inr (x, 6))
    rw [← Finset.union_sdiff_cancel_left d₁, ← s₁, s₂, hpass,
      Finset.union_sdiff_cancel_right d₂]

open Classical in
/-- The colourings with a digon are those with the crossing smoothed and parted ends there. -/
theorem card_thick_eq (hry : (r' y : ℕ) = 0) (hto : D.arcEnd (x, !l) = (y, l))
    (hfro : D.arcEnd (y, !l) = (x, l)) :
    ((D.resolution r').colourings N).card = (((D.resolution r).colourings N).filter fun γ =>
      Disjoint (D.pieceColour r γ (.inr (x, bigonEntry l)))
        (D.pieceColour r γ (.inr (x, bigonEntry !l)))).card := by
  obtain ⟨T, -⟩ := exists_thick (N := N) hD hne hrx hx fun κ hκ =>
    straight_of_digon hD hx hκ hry hto hfro
  have parted : ∀ γ : {γ // γ ∈ (D.resolution r).colourings N},
      Disjoint (D.pieceColour r γ.1 (.inr (x, bigonEntry l)))
        (D.pieceColour r γ.1 (.inr (x, bigonEntry !l))) ↔
      (colouringsEquiv D N r γ).1 (.inr (x, 0)) ≠ (colouringsEquiv D N r γ).1 (.inr (x, 1)) := by
    intro γ
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (((colouringsEquiv D N r γ).2.card (.inr (x, 0))).trans
      (pieceThickness_smooth hD hrx 0))
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (((colouringsEquiv D N r γ).2.card (.inr (x, 1))).trans
      (pieceThickness_smooth hD hrx 1))
    change D.pieceColour r γ.1 _ = _ at hp hq
    show _ ↔ D.pieceColour r γ.1 _ ≠ D.pieceColour r γ.1 _
    cases l <;> simp [bigonEntry, hp, hq, eq_comm]
  refine (Fintype.card_coe _).symm.trans (((Fintype.card_congr ((colouringsEquiv D N r').trans
    T.symm)).trans (Fintype.card_congr ?_)).trans (Fintype.card_coe _))
  exact ((Equiv.subtypeEquiv (colouringsEquiv D N r) parted).symm).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun γ : Fin _ → Finset (Fin N) =>
      Disjoint (D.pieceColour r γ (.inr (x, bigonEntry l)))
        (D.pieceColour r γ (.inr (x, bigonEntry !l)))).trans
      (Equiv.subtypeEquivRight fun γ => by simp))

end Digon

namespace IsAntiBigon

variable {A B : Fin D.numCrossings} {l thick : Bool} (h : D.IsAntiBigon A B l)
include h

/-- **Outside pieces keep their pigments.**  Along a piece that is not round the bigon the first
web of a step round it has the pigments of the resolution. -/
theorem pigmentFlow_outside (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = bif thick then 1 else 0)
    (hB : D.rung r B = bif thick then 1 else 0) {Γ : PlaneWeb} {m : ℕ} {left : Bool}
    (hs : IsCycleStep Γ (D.resolution r) m (D.bigonLoop l thick A B) left)
    (Q : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (c : Colouring N hs.foam) {x : D.Piece}
    (hx : D.pieceThickness r x ≠ 0) (hx' : x ∉ D.bigonPieces l thick A B) (i : Fin N) :
    Γ.pigmentFlow ((hs.slab Q).bottomPigments c) i (D.pieceTail x) (D.pieceHead x) =
      if i ∈ D.pieceColour r ((hs.slab Q).topPigments c) x then 1 else 0 := by
  classical
  obtain ⟨e, rfl⟩ := D.exists_pieceAt hx
  have hne : ∀ k, s(D.bigonLoop l thick A B k, D.bigonLoop l thick A B (k + 1)) ≠
      s(D.pieceTail (D.pieceAt r e), D.pieceHead (D.pieceAt r e)) := by
    intro k hk
    obtain ⟨e', he'⟩ := D.exists_pieceAt (h.thickness_get hD hA hB k)
    rw [h.bigonLoop_succ k, bigonLoop, ← he'] at hk
    obtain rfl : e' = e := (D.resolution r).eq_of_ends hk
    exact hx' (he' ▸ List.get_mem _ k)
  have h0 : polygonTurns (D.bigonLoop l thick A B) (D.pieceTail (D.pieceAt r e))
      (D.pieceHead (D.pieceAt r e)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (fun ⟨a, b⟩ => hne k (by rw [a, b])),
      if_neg (fun ⟨a, b⟩ => hne k (by rw [a, b, Sym2.eq_swap])), sub_zero]
  have e₁ := hs.isPigmentStep Q c i (D.pieceTail (D.pieceAt r e)) (D.pieceHead (D.pieceAt r e))
  rw [h0, ite_self, add_zero] at e₁
  refine e₁.symm.trans ((PlaneWeb.pigmentFlow_eq (D.resolution r) _ i e).trans ?_)
  exact if_congr (Eq.to_iff (congrArg (i ∈ ·) (D.pieceColour_pieceAt _ e).symm)) rfl rfl

/-- The strand outside passes by the bigon. -/
theorem outer_not_mem (c : Fin D.numCrossings) :
    (.inr (c, bigonEntry !l) : D.Piece) ∉ D.bigonPieces l false A B := by
  intro hm
  rcases mem_pieces hm with ⟨e, he, -⟩ | ⟨d, i, he, -, hi⟩
  · exact Sum.inr_ne_inl he
  · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective he)
    revert hi
    cases l <;> simp [bigonEntry, bigonExit, bigonInner]

section Circle

variable (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 0) (hB : D.rung r B = 0)
  {Γ : PlaneWeb} {left : Bool}
  (hs : IsCycleStep Γ (D.resolution r) 1 (D.bigonLoop l false A B) left)
  (Q : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
include hD hA hB hs Q

/-- **Colourings with the circle.**  They are the colourings of the web without it with a pigment
for the circle. -/
theorem exists_circle_equiv :
    ∃ E : {γ // γ ∈ Γ.colourings N} × Fin N ≃ {γ // γ ∈ (D.resolution r).colourings N},
      ∀ y, ∃ c : Colouring N hs.foam, (hs.slab Q).bottomPigments c = y.1.1 ∧
        c.1 hs.membraneFacet = {y.2} ∧ (hs.slab Q).topPigments c = (E y).1 := by
  classical
  have col : ∀ y : {γ // γ ∈ Γ.colourings N} × Fin N, ∃ c : Colouring N hs.foam,
      (hs.slab Q).bottomPigments c = y.1.1 ∧ c.1 hs.membraneFacet = {y.2} := fun y =>
    h.exists_smoothed_of_bottom hD hA hB hs Q (isColouring_of_mem y.1.2) y.2
  choose C hCb hCa using col
  let F : {γ // γ ∈ Γ.colourings N} × Fin N → {γ // γ ∈ (D.resolution r).colourings N} := fun y =>
    ⟨(hs.slab Q).topPigments (C y),
      mem_of_isColouring ((hs.slab Q).isColouring_topPigments _)⟩
  have hinv : ∀ y : {γ // γ ∈ Γ.colourings N} × Fin N, ∀ c : Colouring N hs.foam,
      (hs.slab Q).topPigments c = (F y).1 → (hs.slab Q).bottomPigments c = y.1.1 ∧
        c.1 hs.membraneFacet = {y.2} := by
    intro y c hc
    obtain ⟨a, ha, hxa, -⟩ := h.smoothed_colouring hD hA hB hs Q c
    obtain ⟨b, hb, hxb, -⟩ := h.smoothed_colouring hD hA hB hs Q (C y)
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (l := D.bigonPieces l false A B)
      (Nat.pos_of_ne_zero (NeZero.ne _))
    have e := (hxa x hx).symm.trans
      ((congrArg (fun g => D.pieceColour r g x) hc).trans (hxb x hx))
    have hS : c.1 hs.membraneFacet = (C y).1 hs.membraneFacet := by rw [ha, hb, e]
    have hbot : (hs.slab Q).bottomPigments c = (hs.slab Q).bottomPigments (C y) :=
      exchanged_colouring_unique ((hs.isPigmentStep Q c).rev)
        (hc ▸ hS ▸ (hs.isPigmentStep Q (C y)).rev)
    exact ⟨hbot.trans (hCb y), hS.trans (hCa y)⟩
  have hbij : Function.Bijective F := by
    refine ⟨fun y y' e => ?_, fun γ' => ?_⟩
    · obtain ⟨e₁, e₂⟩ := hinv y' (C y) (congrArg Subtype.val e)
      exact Prod.ext (Subtype.ext ((hCb y).symm.trans e₁))
        (Finset.singleton_injective ((hCa y).symm.trans e₂))
    · obtain ⟨c, hc⟩ := h.exists_smoothed_of_top hD hA hB hs Q
        (isColouring_of_mem γ'.2)
      obtain ⟨a, ha, -, -⟩ := h.smoothed_colouring hD hA hB hs Q c
      let y : {γ // γ ∈ Γ.colourings N} × Fin N := (⟨(hs.slab Q).bottomPigments c,
        mem_of_isColouring ((hs.slab Q).isColouring_bottomPigments c)⟩, a)
      refine ⟨y, Subtype.ext ?_⟩
      show (hs.slab Q).topPigments (C y) = γ'.1
      rw [← hc, hs.colouring_eq_of_bottom Q (hCb y) ((hCa y).trans ha.symm)]
  exact ⟨Equiv.ofBijective F hbij, fun y => ⟨C y, hCb y, hCa y, rfl⟩⟩

/-- The number of colourings with both crossings smoothed. -/
theorem card_colourings_circle :
    ((D.resolution r).colourings N).card = (Γ.colourings N).card * N := by
  obtain ⟨E, -⟩ := h.exists_circle_equiv (N := N) hD hA hB hs Q
  simpa using (Fintype.card_congr E).symm

/-- The strand outside at a crossing does not see the pigment of the circle. -/
theorem pieceColour_outer_eq
    (E : {γ // γ ∈ Γ.colourings N} × Fin N ≃ {γ // γ ∈ (D.resolution r).colourings N})
    (hE : ∀ y, ∃ c : Colouring N hs.foam, (hs.slab Q).bottomPigments c = y.1.1 ∧
      c.1 hs.membraneFacet = {y.2} ∧ (hs.slab Q).topPigments c = (E y).1)
    (x : Fin D.numCrossings) (γ : {γ // γ ∈ Γ.colourings N}) (a a' : Fin N) :
    D.pieceColour r (E (γ, a)).1 (.inr (x, bigonEntry !l)) =
      D.pieceColour r (E (γ, a')).1 (.inr (x, bigonEntry !l)) := by
  ext i
  have flow : ∀ b, Γ.pigmentFlow γ.1 i (D.pieceTail (.inr (x, bigonEntry !l)))
      (D.pieceHead (.inr (x, bigonEntry !l))) =
        if i ∈ D.pieceColour r (E (γ, b)).1 (.inr (x, bigonEntry !l)) then 1 else 0 := fun b => by
    obtain ⟨c, hb, -, ht⟩ := hE (γ, b)
    have := h.pigmentFlow_outside (thick := false) hD hA hB hs Q c
      (by simp [(pieceThickness_exit_entry hD r x (!l)).2]) (h.outer_not_mem x) i
    rwa [hb, ht] at this
  have e := (flow a).symm.trans (flow a')
  split_ifs at e with h1 h2 <;> simp_all

/-- **A numbering by the pigment of the circle.**  The colourings with both crossings smoothed are
numbered by those without the circle and a pigment, which is that of the circle; the strand outside
at a crossing does not depend on it. -/
theorem exists_circle_numbering (hN : 0 < N) :
    ∃ E : {γ // γ ∈ Γ.colourings N} × Fin N ≃ {γ // γ ∈ (D.resolution r).colourings N},
      (∀ y, ∃ c : Colouring N hs.foam, (hs.slab Q).bottomPigments c = y.1.1 ∧
        c.1 hs.membraneFacet = {y.2} ∧ (hs.slab Q).topPigments c = (E y).1) ∧
      (∀ y, ∀ z ∈ D.bigonPieces l false A B, D.pieceColour r (E y).1 z = {y.2}) ∧
      ∃ strand : Fin D.numCrossings → {γ // γ ∈ Γ.colourings N} → Fin N, ∀ x y,
        D.pieceColour r (E y).1 (.inr (x, bigonEntry !l)) = {strand x y.1} := by
  classical
  obtain ⟨E, hE⟩ := h.exists_circle_equiv (N := N) hD hA hB hs Q
  refine ⟨E, hE, fun y z hz => ?_, ?_⟩
  · obtain ⟨c, -, hS, ht⟩ := hE y
    obtain ⟨a, ha, hall, -⟩ := h.smoothed_colouring hD hA hB hs Q c
    rw [show (E y).1 = (hs.slab Q).topPigments c from ht.symm, hall z hz,
      Finset.singleton_injective (hS.symm.trans ha)]
  · have hout : ∀ x g, ∃ a,
        D.pieceColour r (E (g, ⟨0, hN⟩)).1 (.inr (x, bigonEntry !l)) = {a} := fun x g =>
      Finset.card_eq_one.1 (((isPieceColouring_of_isColouring
        (isColouring_of_mem (E (g, ⟨0, hN⟩)).2)).card _).trans
        (pieceThickness_exit_entry hD r x (!l)).2)
    choose strand hstrand using hout
    exact ⟨strand, fun x y =>
      (h.pieceColour_outer_eq hD hA hB hs Q E hE x y.1 y.2 _).trans (hstrand x y.1)⟩

open Classical in
/-- **The pigments free for the circle.**  Over a colouring of the web without it the circle can
take every pigment but one if it is to differ from the strand outside at a crossing. -/
theorem card_free_pigments {x : Fin D.numCrossings} (hx : x = A ∨ x = B)
    (E : {γ // γ ∈ Γ.colourings N} × Fin N ≃ {γ // γ ∈ (D.resolution r).colourings N})
    (hE : ∀ y, ∃ c : Colouring N hs.foam, (hs.slab Q).bottomPigments c = y.1.1 ∧
      c.1 hs.membraneFacet = {y.2} ∧ (hs.slab Q).topPigments c = (E y).1)
    (γ : {γ // γ ∈ Γ.colourings N}) :
    (Finset.univ.filter fun a =>
      Disjoint (D.pieceColour r (E (γ, a)).1 (.inr (x, bigonEntry l)))
        (D.pieceColour r (E (γ, a)).1 (.inr (x, bigonEntry !l)))).card = N - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.le_zero.1 ((Finset.card_le_univ _).trans (by simp))
  let a₀ : Fin N := ⟨0, hN⟩
  have hthin : D.pieceThickness r (.inr (x, bigonEntry !l)) = 1 :=
    (pieceThickness_exit_entry hD r x (!l)).2
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((D.card_pieceColour
    (isColouring_of_mem (E (γ, a₀)).2).1 (.inr (x, bigonEntry !l))).trans hthin)
  have hfree : ∀ a, Disjoint (D.pieceColour r (E (γ, a)).1 (.inr (x, bigonEntry l)))
      (D.pieceColour r (E (γ, a)).1 (.inr (x, bigonEntry !l))) ↔ a ≠ p := by
    intro a
    have hout : D.pieceColour r (E (γ, a)).1 (.inr (x, bigonEntry !l)) = {p} :=
      (h.pieceColour_outer_eq hD hA hB hs Q E hE x γ a a₀).trans hp
    obtain ⟨c, -, ha, ht⟩ := hE (γ, a)
    obtain ⟨b, hb, hall, -⟩ := h.smoothed_colouring hD hA hB hs Q c
    obtain rfl : a = b := Finset.singleton_injective (ha.symm.trans hb)
    have hin := hall (.inr (x, bigonEntry l)) (by
      rcases hx with rfl | rfl <;> simp [bigonPieces, bigonSide])
    rw [hout, show (E (γ, a)).1 = (hs.slab Q).topPigments c from ht.symm, hin,
      Finset.disjoint_singleton]
  rw [Finset.filter_congr fun a _ => hfree a, Finset.filter_ne', Finset.card_erase_of_mem (by simp),
    Finset.card_univ, Fintype.card_fin]

open Classical in
/-- **The number of colourings with one crossing thick.**  The digon takes every pigment but
that of the strand outside at the thick crossing. -/
theorem card_colourings_digon {x y : Fin D.numCrossings} (hxy : x = A ∧ y = B ∨ x = B ∧ y = A)
    (hne : ∀ d, d ≠ x → r' d = r d) (hx : (r' x : ℕ) = 1) :
    ((D.resolution r').colourings N).card = (Γ.colourings N).card * (N - 1) := by
  have hrx : (r x : ℕ) = 0 := by
    rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all [rung, leftColour, rightColour]
  have hry : (r' y : ℕ) = 0 := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hne y h.ne.symm]
      simp_all [rung, leftColour, rightColour]
    · rw [hne y h.ne]
      simp_all [rung, leftColour, rightColour]
  obtain ⟨E, hE⟩ := h.exists_circle_equiv (N := N) hD hA hB hs Q
  obtain ⟨hto, hfro⟩ : D.arcEnd (x, !l) = (y, l) ∧ D.arcEnd (y, !l) = (x, l) := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h.arc_negative, h.arc_positive⟩, ⟨h.arc_positive, h.arc_negative⟩]
  have hxAB : x = A ∨ x = B := by tauto
  refine Eq.trans (card_thick_eq hD hne hrx hx hry hto hfro) ?_
  rw [← Finset.card_bij (s := Finset.univ.filter fun z => Disjoint
      (D.pieceColour r (E z).1 (.inr (x, bigonEntry l)))
      (D.pieceColour r (E z).1 (.inr (x, bigonEntry !l)))) (fun z _ => (E z).1)
    (fun z hz => Finset.mem_filter.2 ⟨(E z).2, (Finset.mem_filter.1 hz).2⟩)
    (fun z _ z' _ e => E.injective (Subtype.ext e))
    (fun γ hγ => ⟨E.symm ⟨γ, (Finset.mem_filter.1 hγ).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.1 hγ).2⟩, by simp⟩)]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, h.card_free_pigments hD hA hB hs Q hxAB E hE, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul]

end Circle

end IsAntiBigon

end DrawnDiagram

end GlFoam
