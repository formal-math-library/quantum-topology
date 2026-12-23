/-
Every oriented code is the code of an uncoloured drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodedRealisationDiagram
import Canon.Lemmas.Diagram.Realization.Planar
import Canon.LinkPoly.FoamEvaluation.Coded

/-!
# Realisation of codes by drawn diagrams

* `GlFoam.Realisation.drawnDiagram_isCodedBy`: the diagram of a drawing is coded by the code.
* `GlFoam.exists_drawnDiagram_isCodedBy`: every oriented code is realised.
-/

open Diagram Diagram.PD

namespace GlFoam

namespace Realisation

variable {P : PD} {path : P.Dart → List (ℝ × ℝ)} {h : P.IsDrawing path} {o : P.Orientation}
  {ε R : ℝ} (hc : IsClose h o ε) (hR : IsRightBound (path := path) o R)

open Classical in
/-- The number of a segment in the drawn diagram. -/
noncomputable def edgeOf (x : Segment (path := path) o) :
    Fin (drawnDiagram h o hc hR).numEdges :=
  Fintype.equivFin _ x

open Classical in
/-- Every segment of the diagram is the number of a segment. -/
theorem exists_edgeOf (e : Fin (drawnDiagram h o hc hR).numEdges) : ∃ x, edgeOf hc hR x = e :=
  ⟨(Fintype.equivFin _).symm e, Equiv.apply_symm_apply _ e⟩

open Classical in
/-- Different segments have different numbers. -/
theorem edgeOf_injective : Function.Injective (edgeOf hc hR) :=
  (Fintype.equivFin _).injective

open Classical in
/-- A segment of the diagram is followed by its successor alone. -/
theorem follows_iff (x y : Segment (path := path) o) :
    (drawnDiagram h o hc hR).Follows (edgeOf hc hR x) (edgeOf hc hR y) ↔
      y = segmentSucc h o x := by
  show segmentStart h o ε R ((Fintype.equivFin _).symm (edgeOf hc hR y)) =
    segmentEnd h o ε R ((Fintype.equivFin _).symm (edgeOf hc hR x)) ↔ _
  rw [edgeOf, edgeOf, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← segmentStart_succ,
    (segmentStart_injective h o hc.1 hc.2.1 hR).eq_iff]

/-- The segments of crossings are the middle pieces. -/
theorem isPlain_iff (x : Segment (path := path) o) :
    (drawnDiagram h o hc hR).IsPlain (edgeOf hc hR x) ↔
      ∀ y, x = .inl y → y.1.2 ≠ 1 := by
  constructor
  · rintro hp y rfl hy
    rcases eq_middle_of_middle h o hy with e | e
    · exact (hp _).1 (congrArg (fun z => edgeOf hc hR (.inl z)) e).symm
    · exact (hp _).2 (congrArg (fun z => edgeOf hc hR (.inl z)) e).symm
  · exact fun hp c => ⟨fun e => hp _ (edgeOf_injective hc hR e).symm rfl,
      fun e => hp _ (edgeOf_injective hc hR e).symm rfl⟩

/-- The middle pieces of a crossing by the label of one of its darts. -/
theorem middle_over_eq {c : P.Crossing} {i : ZMod 4} (hi : P.isOver (c, i) = true) :
    middle h o (overDart c) = middle h o (c, i) ∧
      middle h o (underDart c) = middle h o (c, i + 1) := by
  have key : ∀ (odd : Bool) (i : ZMod 4), (decide (i = 1 ∨ i = 3) == odd) = true →
      (if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == odd) = true then (0 : ZMod 4) else 1) =
        i ∨
      (if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == odd) = true then (0 : ZMod 4) else 1) =
        i + 2 := by decide
  rw [P.isOver_eq] at hi
  have hb : (overDart c).2 = i ∨ (overDart c).2 = i + 2 := by
    have := key (P.oddOver c) i hi
    simpa only [overDart, ← P.isOver_eq c 0] using this
  rcases hb with hb | hb
  · exact ⟨congrArg (fun j => middle h o (c, j)) hb,
      congrArg (fun j => middle h o (c, j + 1)) hb⟩
  · refine ⟨(congrArg (fun j => middle h o (c, j)) hb).trans (middle_opp h o (c, i)),
      (congrArg (fun j => middle h o (c, j + 1)) hb).trans ?_⟩
    show middle h o (c, i + 2 + 1) = _
    rw [add_right_comm]
    exact middle_opp h o (c, i + 1)

open Classical in
/-- At a crossing with lower left dart `k` the sign is that of this dart, and the strands from the
lower left and right are the middle pieces of the darts `k` and `k + 1`. -/
theorem strands_eq (c : P.Crossing) {k : ZMod 4} (hk : o.out (c, k) = false)
    (hk' : o.out (c, k + 1) = false) :
    ((drawnDiagram h o hc hR).IsPositive c ↔ P.isOver (c, k) = true) ∧
      (drawnDiagram h o hc hR).leftStrand c = edgeOf hc hR (.inl (middle h o (c, k))) ∧
      (drawnDiagram h o hc hR).rightStrand c =
        edgeOf hc hR (.inl (middle h o (c, k + 1))) := by
  have hpos := det2_vec_pos h o c k hk hk'
  have h2 : (0 : ℝ) < 2 * ε := mul_pos zero_lt_two hc.1
  have hvec : ∀ d : P.Dart, (drawnDiagram h o hc hR).head (edgeOf hc hR (.inl (middle h o d))) -
      (drawnDiagram h o hc hR).tail (edgeOf hc hR (.inl (middle h o d))) =
        (2 * ε) • vec h o (passage h o d) := by
    intro d
    show segmentEnd h o ε R ((Fintype.equivFin _).symm (Fintype.equivFin _ _)) -
      segmentStart h o ε R ((Fintype.equivFin _).symm (Fintype.equivFin _ _)) = _
    rw [Equiv.symm_apply_apply]
    exact middle_vector h o ε d
  have hover : (drawnDiagram h o hc hR).overEdge c =
      edgeOf hc hR (.inl (middle h o (overDart c))) := rfl
  have hunder : (drawnDiagram h o hc hR).underEdge c =
      edgeOf hc hR (.inl (middle h o (underDart c))) := rfl
  have hiff : (drawnDiagram h o hc hR).IsPositive c ↔ P.isOver (c, k) = true := by
    unfold DrawnDiagram.IsPositive
    rw [hover, hunder, hvec, hvec]
    by_cases hov : P.isOver (c, k) = true
    · obtain ⟨e1, e2⟩ := middle_over_eq (h := h) (o := o) hov
      have f1 : passage h o (overDart c) = passage h o (c, k) := congrArg (fun x => x.1.1) e1
      have f2 : passage h o (underDart c) = passage h o (c, k + 1) :=
        congrArg (fun x => x.1.1) e2
      simp only [hov, iff_true, f1, f2]
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpos ⊢
      nlinarith [mul_pos (mul_pos h2 h2) hpos]
    · have hov' : P.isOver (c, k + 1) = true := by rw [P.isOver_rot]; simpa using hov
      obtain ⟨e1, e2⟩ := middle_over_eq (h := h) (o := o) hov'
      have f1 : passage h o (overDart c) = passage h o (c, k + 1) :=
        congrArg (fun x => x.1.1) e1
      have f2 : passage h o (underDart c) = passage h o (c, k) := by
        refine (congrArg (fun x => x.1.1) e2).trans ?_
        rw [add_assoc]
        exact congrArg (fun x => x.1.1) (middle_opp h o (c, k))
      refine iff_of_false ?_ hov
      rw [f1, f2]
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpos ⊢
      intro h'
      nlinarith [mul_pos (mul_pos h2 h2) hpos]
  refine ⟨hiff, ?_⟩
  by_cases hov : P.isOver (c, k) = true
  · obtain ⟨e1, e2⟩ := middle_over_eq (h := h) (o := o) hov
    simp only [DrawnDiagram.leftStrand, DrawnDiagram.rightStrand, if_pos (hiff.2 hov)]
    exact ⟨by rw [hover, e1], by rw [hunder, e2]⟩
  · have hov' : P.isOver (c, k + 1) = true := by rw [P.isOver_rot]; simpa using hov
    obtain ⟨e1, e2⟩ := middle_over_eq (h := h) (o := o) hov'
    simp only [DrawnDiagram.leftStrand, DrawnDiagram.rightStrand,
      if_neg (fun hp => hov (hiff.1 hp))]
    refine ⟨?_, by rw [hover, e1]⟩
    rw [hunder, e2, add_assoc]
    exact congrArg (fun z => edgeOf hc hR (.inl z)) (middle_opp h o (c, k))

/-- The first segment in a crossing after the passage of an arriving dart `d` is the middle piece
at the other end of the arc that leaves opposite to `d`. -/
theorem eq_of_arcTo {d : P.Dart} (hd : o.out d = false) {y : Segment (path := path) o}
    (ha : (drawnDiagram h o hc hR).ArcTo (edgeOf hc hR (.inl (middle h o d))) (edgeOf hc hR y)) :
    y = .inl (middle h o (P.edge (P.opp d))) := by
  obtain ⟨hnp, e₁, he₁, hchain⟩ := ha
  have inv : ∀ x, Relation.ReflTransGen (fun a b => (drawnDiagram h o hc hR).IsPlain a ∧
      (drawnDiagram h o hc hR).Follows a b) e₁ (edgeOf hc hR x) →
      x = .inl ⟨(passage h o d, 2), .inr (isPassage_passage h o d)⟩ ∨
      (∃ w : Piece (path := path) o, x = .inl w ∧ w.1.2 = 0 ∧
        (vertexCode w.1.1).1 = P.opp d) ∨
      x = .inl (middle h o (P.edge (P.opp d))) := by
    intro x hx
    generalize hy : edgeOf hc hR x = z at hx
    induction hx generalizing x with
    | refl =>
      obtain ⟨x₁, rfl⟩ := exists_edgeOf hc hR e₁
      obtain rfl := edgeOf_injective hc hR hy
      left
      rw [(follows_iff hc hR _ _).1 he₁]
      show Sum.inl (pieceSucc h o (middle h o d)) = _
      have hp : IsPassage o (middle h o d).1.1 ∧ (middle h o d).1.2 ≠ 2 :=
        ⟨isPassage_passage h o d, show (1 : Fin 3) ≠ 2 by decide⟩
      rw [pieceSucc, dif_pos hp]
      rfl
    | @tail a b _ hab ih =>
      obtain ⟨xa, rfl⟩ := exists_edgeOf hc hR a
      obtain rfl := hy
      obtain rfl := (follows_iff hc hR _ _).1 hab.2
      rcases ih xa rfl with rfl | ⟨w, rfl, hw0, hw⟩ | rfl
      · refine .inr (.inl ⟨⟨(next h o (passage h o d), 0), .inl rfl⟩, ?_, rfl, ?_⟩)
        · show Sum.inl (pieceSucc h o _) = _
          rw [pieceSucc, dif_neg (fun hh => hh.2 rfl)]
        · show (vertexCode (vertexNext h o.out_edge o.out_opp
            (passageVertex h o.out_edge o.out_opp d))).1 = _
          rw [vertexCode_vertexNext_passageVertex, inDart_of_out_eq_false hd]
      · by_cases hp : IsPassage o w.1.1
        · refine .inr (.inr (congrArg Sum.inl ?_))
          rw [pieceSucc, dif_pos ⟨hp, by rw [hw0]; decide⟩]
          refine Subtype.ext (Prod.ext ?_ (by show w.1.2 + 1 = 1; rw [hw0]; rfl))
          show w.1.1 = passage h o (P.edge (P.opp d))
          rw [← hw]
          exact eq_passageVertex_of_not_lt h o.out_edge o.out_opp _ hp
        · refine .inr (.inl ⟨⟨(next h o w.1.1, 0), .inl rfl⟩, ?_, rfl, ?_⟩)
          · show Sum.inl (pieceSucc h o w) = _
            rw [pieceSucc, dif_neg (fun hh => hp hh.1)]
          · rw [← hw]
            exact (congrArg Prod.fst
              (vertexCode_vertexNext_of_lt h o.out_edge o.out_opp _ (not_not.1 hp)) :)
      · exact absurd hab.1 fun hh => (isPlain_iff hc hR _).1 hh _ rfl rfl
  rcases inv y hchain with rfl | ⟨w, rfl, hw0, -⟩ | rfl
  · exact absurd ((isPlain_iff hc hR _).2 fun z hz => by
      obtain rfl := Sum.inl.inj hz
      show (2 : Fin 3) ≠ 1
      decide) hnp
  · exact absurd ((isPlain_iff hc hR _).2 fun z hz => by
      obtain rfl := Sum.inl.inj hz
      rw [hw0]
      decide) hnp
  · rfl

/-- A piece leads to a crossing. -/
theorem exists_reaches_middle (x : Piece (path := path) o) :
    ∃ y : Piece (path := path) o, y.1.2 = 1 ∧
      Relation.ReflTransGen (drawnDiagram h o hc hR).Follows (edgeOf hc hR (.inl x))
        (edgeOf hc hR (.inl y)) := by
  have step : ∀ z : Piece (path := path) o, (drawnDiagram h o hc hR).Follows
      (edgeOf hc hR (.inl z)) (edgeOf hc hR (.inl (pieceSucc h o z))) :=
    fun z => (follows_iff hc hR _ _).2 rfl
  have hzero : ∀ (n : ℕ) (w : DrawingVertex path o.out),
      (path (vertexCode w).1).length ≤ (vertexCode w).2 + 1 + n →
      ∃ y : Piece (path := path) o, y.1.2 = 1 ∧
        Relation.ReflTransGen (drawnDiagram h o hc hR).Follows
          (edgeOf hc hR (.inl ⟨(w, 0), .inl rfl⟩)) (edgeOf hc hR (.inl y)) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hp : IsPassage o w := not_lt.2 hw
      refine ⟨_, ?_, .single (step _)⟩
      rw [pieceSucc, dif_pos ⟨hp, show (0 : Fin 3) ≠ 2 by decide⟩]
      rfl
    | succ n ih =>
      intro w hw
      by_cases hp : IsPassage o w
      · refine ⟨_, ?_, .single (step _)⟩
        rw [pieceSucc, dif_pos ⟨hp, show (0 : Fin 3) ≠ 2 by decide⟩]
        rfl
      · have hcode : vertexCode (next h o w) = ((vertexCode w).1, (vertexCode w).2 + 1) :=
          vertexCode_vertexNext_of_lt h o.out_edge o.out_opp w (not_not.1 hp)
        obtain ⟨y, hy, hr⟩ := ih (next h o w) (by rw [hcode]; dsimp only; omega)
        refine ⟨y, hy, .trans (.single ?_) hr⟩
        have := step ⟨(w, 0), .inl rfl⟩
        rwa [pieceSucc, dif_neg (fun hh => hp hh.1)] at this
  obtain ⟨⟨w, i⟩, hi⟩ := x
  by_cases h0 : i = 0
  · subst h0
    exact hzero _ w (Nat.le_add_left _ _)
  by_cases h1 : i = 1
  · exact ⟨_, h1, .refl⟩
  have key : ∀ j : Fin 3, ¬j = 0 → ¬j = 1 → j = 2 := by decide
  obtain rfl := key i h0 h1
  obtain ⟨y, hy, hr⟩ := hzero _ (next h o w) (Nat.le_add_left _ _)
  refine ⟨y, hy, .trans (.single ?_) hr⟩
  have := step ⟨(w, 2), hi⟩
  rwa [pieceSucc, dif_neg (fun hh => hh.2 rfl)] at this

/-- The segments of the triangle of a loop. -/
def loopSet (i : Fin P.loops) : Set (Fin (drawnDiagram h o hc hR).numEdges) :=
  {e | ∃ r, e = edgeOf hc hR (.inr (i, r))}

/-- What follows a side of a triangle is its sides. -/
theorem reaches_loop (i : Fin P.loops) (r : Fin 3) :
    {e | Relation.ReflTransGen (drawnDiagram h o hc hR).Follows (edgeOf hc hR (.inr (i, r))) e} =
      loopSet hc hR i := by
  ext e
  constructor
  · intro he
    induction he with
    | refl => exact ⟨r, rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨r', rfl⟩ := ih
      obtain ⟨x, rfl⟩ := exists_edgeOf hc hR b
      obtain rfl := (follows_iff hc hR _ _).1 hab
      exact ⟨r' + 1, rfl⟩
  · rintro ⟨r', rfl⟩
    have step : ∀ r, (drawnDiagram h o hc hR).Follows (edgeOf hc hR (.inr (i, r)))
        (edgeOf hc hR (.inr (i, r + 1))) := fun r => (follows_iff hc hR _ _).2 rfl
    have h3 : r' = r ∨ r' = r + 1 ∨ r' = r + 1 + 1 := by
      revert r r'
      decide
    rcases h3 with rfl | rfl | rfl
    · exact .refl
    · exact .single (step r)
    · exact .trans (.single (step r)) (.single (step (r + 1)))

/-- The components without crossings are the loops. -/
theorem ncard_plainComponents :
    (drawnDiagram h o hc hR).plainComponents.ncard = P.loops := by
  have heq : (drawnDiagram h o hc hR).plainComponents = Set.range (loopSet hc hR) := by
    ext S
    constructor
    · rintro ⟨e, rfl, hplain⟩
      obtain ⟨x, rfl⟩ := exists_edgeOf hc hR e
      rcases x with x | ⟨i, r⟩
      · obtain ⟨y, hy, hr⟩ := exists_reaches_middle hc hR x
        exact absurd hy ((isPlain_iff hc hR _).1 (hplain _ hr) y rfl)
      · exact ⟨i, (reaches_loop hc hR i r).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨edgeOf hc hR (.inr (i, 0)), (reaches_loop hc hR i 0).symm, ?_⟩
      rintro _ ⟨r, rfl⟩
      exact (isPlain_iff hc hR _).2 fun y hy => (Sum.inr_ne_inl hy).elim
  have hinj : Function.Injective (loopSet hc hR) := by
    intro i j hij
    have hmem : edgeOf hc hR (.inr (i, 0)) ∈ loopSet hc hR i := ⟨0, rfl⟩
    rw [hij] at hmem
    obtain ⟨r, hr⟩ := hmem
    exact congrArg Prod.fst (Sum.inr.inj (edgeOf_injective hc hR hr))
  rw [heq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The diagram of a drawing is coded by the oriented code.** -/
theorem drawnDiagram_isCodedBy : (drawnDiagram h o hc hR).IsCodedBy P o := by
  choose k hk hk' using exists_lowerLeft o
  refine ⟨Equiv.refl _, k, fun c => ⟨hk c, hk' c⟩,
    fun c => (strands_eq hc hR c (hk c) (hk' c)).1.symm, ?_, (ncard_plainComponents hc hR).symm⟩
  intro c c' l l' ha
  have hstrand : ∀ (c : P.Crossing) (l : Bool),
      (bif l then (drawnDiagram h o hc hR).leftStrand c
        else (drawnDiagram h o hc hR).rightStrand c) =
        edgeOf hc hR (.inl (middle h o (c, k c + bif l then 0 else 1))) := by
    intro c l
    obtain ⟨-, e1, e2⟩ := strands_eq hc hR c (hk c) (hk' c)
    cases l
    · exact e2
    · rw [Bool.cond_true, Bool.cond_true, add_zero]
      exact e1
  have hout : ∀ (c : P.Crossing) (l : Bool),
      o.out (c, k c + bif l then 0 else 1) = false := by
    intro c l
    cases l
    · exact hk' c
    · rw [Bool.cond_true, add_zero]
      exact hk c
  have e := Sum.inl.inj (eq_of_arcTo hc hR (hout c l)
    ((congrArg₂ (drawnDiagram h o hc hR).ArcTo (hstrand c l) (hstrand c' l')).mp ha))
  obtain ⟨hcr, hidx⟩ := middle_inj h o e.symm
  have hopp : P.opp (c, k c + bif l then 0 else 1) = (c, k c + bif l then 2 else 3) := by
    refine Prod.ext rfl ?_
    have key : ∀ (j : ZMod 4) (b : Bool),
        (j + bif b then 0 else 1) + 2 = j + bif b then 2 else 3 := by decide
    exact key _ _
  rw [hopp] at hcr hidx
  rcases hidx with hidx | hidx
  · exact (Prod.ext hcr hidx : ((c', k c' + bif l' then 0 else 1) : P.Dart) = _).symm
  · exfalso
    have hin : o.out (P.edge (c, k c + bif l then 2 else 3)) = false := by
      rw [o.out_edge, ← hopp, o.out_opp, hout c l]
      rfl
    have heq : ((c', k c' + bif l' then 0 else 1) : P.Dart) =
        P.opp (P.edge (c, k c + bif l then 2 else 3)) := Prod.ext hcr hidx
    have := hout c' l'
    rw [heq, o.out_opp, hin] at this
    exact Bool.noConfusion this

end Realisation

/-- **Every oriented code is the code of an uncoloured drawn diagram.** -/
theorem exists_drawnDiagram_isCodedBy (P : PD) (o : P.Orientation) :
    ∃ D : DrawnDiagram, (∀ e, D.colour e = 1) ∧ D.IsCodedBy P o := by
  obtain ⟨path, h⟩ := P.isPlanar.exists_isDrawing
  obtain ⟨ε, hc⟩ := Realisation.exists_isClose h o
  obtain ⟨R, hR⟩ := Realisation.exists_isRightBound (path := path) o
  exact ⟨Realisation.drawnDiagram h o hc hR, fun _ => rfl,
    Realisation.drawnDiagram_isCodedBy hc hR⟩

end GlFoam
