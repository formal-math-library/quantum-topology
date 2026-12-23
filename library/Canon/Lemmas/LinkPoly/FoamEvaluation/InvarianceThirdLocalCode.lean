/-
The third move with three strands running the same way, read on drawn diagrams.
-/
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatch

/-!
# The braid-like third move on drawn diagrams

Three strands that run the same way bound a triangle as in the braid word `121` or its mirror
image `212`.  Moving a strand across the triangle exchanges, along each strand, its two passages
through crossings, and in these names of the passages nothing else changes.

* `GlFoam.DrawnDiagram.IsBraidTriangle`: three crossings that form such a word.
* `GlFoam.DrawnDiagram.passageSwap`: the exchange of passages.
* `GlFoam.DrawnDiagram.ThirdMatch`: two diagrams that differ by the move.
* `GlFoam.DrawnDiagram.IsCodedBy.exists_thirdMatch`: it is read from a flipped code.
-/

namespace GlFoam

open Diagram

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The crossings `c 0`, `c 1`, `c 2` are met from below as in the word `121` if `l` is true and
as in `212` if not: the strand on the side `l` of `c 0` goes on to that side of `c 1`, the other
one to the side `l` of `c 2`, and the second strand of `c 1` to the other side of `c 2`. -/
structure IsBraidTriangle (l : Bool) (c : Fin 3 → Fin D.numCrossings) : Prop where
  /-- The crossings are different. -/
  injective : Function.Injective c
  /-- The arc from the first to the second crossing. -/
  arc₀₁ : D.arcEnd (c 0, l) = (c 1, l)
  /-- The arc from the second to the third crossing. -/
  arc₁₂ : D.arcEnd (c 1, !l) = (c 2, !l)
  /-- The arc from the first to the third crossing. -/
  arc₀₂ : D.arcEnd (c 0, !l) = (c 2, l)

/-- The exchange of the two passages of each of the three strands of a triangle. -/
def passageSwap (l : Bool) (c : Fin 3 → Fin D.numCrossings) :
    Equiv.Perm (Fin D.numCrossings × Bool) :=
  Equiv.swap (c 0, l) (c 1, l) * Equiv.swap (c 0, !l) (c 2, l) *
    Equiv.swap (c 1, !l) (c 2, !l)

variable {D}

namespace IsBraidTriangle

variable {l : Bool} {c : Fin 3 → Fin D.numCrossings} (h : D.IsBraidTriangle l c)

include h

/-- The three crossings are three. -/
theorem ne : c 0 ≠ c 1 ∧ c 0 ≠ c 2 ∧ c 1 ≠ c 2 :=
  ⟨h.injective.ne (by decide), h.injective.ne (by decide), h.injective.ne (by decide)⟩

/-- The exchanged passages. -/
theorem passageSwap_apply : D.passageSwap l c (c 0, l) = (c 1, l) ∧
    D.passageSwap l c (c 1, l) = (c 0, l) ∧ D.passageSwap l c (c 0, !l) = (c 2, l) ∧
    D.passageSwap l c (c 2, l) = (c 0, !l) ∧ D.passageSwap l c (c 1, !l) = (c 2, !l) ∧
    D.passageSwap l c (c 2, !l) = (c 1, !l) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.ne
  cases l <;> simp [passageSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.ext_iff, h₁, h₂,
    h₃, h₁.symm, h₂.symm, h₃.symm]

omit h in
/-- The passages away from the triangle stay. -/
theorem passageSwap_of_ne {x : Fin D.numCrossings × Bool} (hx : ∀ i, x.1 ≠ c i) :
    D.passageSwap l c x = x := by
  simp [passageSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Prod.ext_iff, hx]

/-- Exchanging twice changes nothing. -/
theorem passageSwap_passageSwap (x : Fin D.numCrossings × Bool) :
    D.passageSwap l c (D.passageSwap l c x) = x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := h.passageSwap_apply
  by_cases hx : ∀ i, a ≠ c i
  · rw [passageSwap_of_ne (x := (a, b)) hx, passageSwap_of_ne (x := (a, b)) hx]
  simp only [not_forall, not_not] at hx
  obtain ⟨i, rfl⟩ := hx
  rcases Bool.eq_or_eq_not b l with rfl | rfl <;> fin_cases i <;>
    simp [p₁, p₂, p₃, p₄, p₅, p₆]

end IsBraidTriangle

/-- Two drawn diagrams that differ by a braid-like third move: a correspondence as for one code,
but with the passages of the three strands exchanged. -/
structure ThirdMatch (D D' : DrawnDiagram) (l : Bool) where
  /-- The three crossings. -/
  corner : Fin 3 → Fin D.numCrossings
  /-- They form a triangle. -/
  triangle : D.IsBraidTriangle l corner
  /-- The corresponding crossing. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- Corresponding crossings have the same sign. -/
  positive_iff : ∀ x, D'.IsPositive (crossing x) ↔ D.IsPositive x
  /-- Arcs lead to corresponding passages, those of the triangle being exchanged. -/
  arcEnd_map : ∀ x, D'.arcEnd (Prod.map crossing id (D.passageSwap l corner x)) =
    Prod.map crossing id (D.passageSwap l corner (D.arcEnd x))
  /-- The corresponding component without crossings. -/
  loop : D.PlainLoop ≃ D'.PlainLoop

namespace ThirdMatch

variable {D' : DrawnDiagram} {l : Bool} (m : ThirdMatch D D' l)

/-- The triangle after the move is the mirror word on the same crossings, read backwards. -/
theorem triangle_image :
    D'.IsBraidTriangle (!l) fun i => m.crossing (m.corner i.rev) := by
  have h := m.triangle
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := h.passageSwap_apply
  refine ⟨m.crossing.injective.comp (h.injective.comp Fin.rev_injective), ?_, ?_, ?_⟩
  · have := m.arcEnd_map (m.corner 1, !l)
    rw [h.arc₁₂, p₅, p₆] at this
    simpa using this
  · have := m.arcEnd_map (m.corner 0, l)
    rw [h.arc₀₁, p₁, p₂] at this
    simpa using this
  · have := m.arcEnd_map (m.corner 0, !l)
    rw [h.arc₀₂, p₃, p₄] at this
    simpa using this

/-- The passages keep their names. -/
theorem passageSwap_image (x : Fin D.numCrossings × Bool) :
    D'.passageSwap (!l) (fun i => m.crossing (m.corner i.rev)) (Prod.map m.crossing id x) =
      Prod.map m.crossing id (D.passageSwap l m.corner x) := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := m.triangle.passageSwap_apply
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ := m.triangle_image.passageSwap_apply
  obtain ⟨a, b⟩ := x
  by_cases hx : ∀ i, a ≠ m.corner i
  · rw [IsBraidTriangle.passageSwap_of_ne (x := (a, b)) hx,
      IsBraidTriangle.passageSwap_of_ne fun i => m.crossing.injective.ne (hx i.rev)]
  simp only [not_forall, not_not] at hx
  obtain ⟨i, rfl⟩ := hx
  simp only [Bool.not_not, Fin.rev_zero, show Fin.rev (1 : Fin 3) = 1 from rfl,
    show Fin.rev (2 : Fin 3) = 0 from rfl, show (Fin.last 2 : Fin 3) = 2 from rfl]
    at q₁ q₂ q₃ q₄ q₅ q₆
  rcases Bool.eq_or_eq_not b l with rfl | rfl <;> fin_cases i <;>
    simp [p₁, p₂, p₃, p₄, p₅, p₆, q₁, q₂, q₃, q₄, q₅, q₆]

/-- The move backwards. -/
protected def symm : ThirdMatch D' D (!l) where
  corner i := m.crossing (m.corner i.rev)
  triangle := m.triangle_image
  crossing := m.crossing.symm
  positive_iff x := by rw [← m.positive_iff, Equiv.apply_symm_apply]
  arcEnd_map x := by
    obtain ⟨x, rfl⟩ := (m.crossing.prodCongr (Equiv.refl Bool)).surjective x
    have h := m.arcEnd_map (D.passageSwap l m.corner x)
    rw [m.triangle.passageSwap_passageSwap] at h
    have hx : (m.crossing.prodCongr (Equiv.refl Bool)) x = Prod.map m.crossing id x := rfl
    rw [hx, h, m.passageSwap_image, m.passageSwap_image, m.triangle.passageSwap_passageSwap]
    simp [Prod.map_map]
  loop := m.loop.symm

end ThirdMatch

/-- The dart at which a strand arrives at a crossing, its lower left dart being `(x, k x)`. -/
def inDart (P : PD) (k : P.Crossing → ZMod 4) (p : P.Crossing × Bool) : P.Dart :=
  (p.1, k p.1 + bif p.2 then 0 else 1)

/-- The dart at which a strand leaves a crossing. -/
def outDart (P : PD) (k : P.Crossing → ZMod 4) (p : P.Crossing × Bool) : P.Dart :=
  (p.1, k p.1 + bif p.2 then 2 else 3)

/-- The four darts at a crossing in their order. -/
theorem rot_inDart (P : PD) (k : P.Crossing → ZMod 4) (x : P.Crossing) :
    P.rot (inDart P k (x, true)) = inDart P k (x, false) ∧
      P.rot (inDart P k (x, false)) = outDart P k (x, true) ∧
      P.rot (outDart P k (x, true)) = outDart P k (x, false) ∧
      P.rot (outDart P k (x, false)) = inDart P k (x, true) := by
  simp only [PD.rot, inDart, outDart, cond_true, cond_false, add_zero, add_assoc, Prod.mk.injEq,
    true_and, add_right_inj, add_eq_left]
  decide

/-- A strand comes in at the lower darts and leaves at the upper ones. -/
theorem out_inDart {P : PD} {o : P.Orientation} {k : P.Crossing → ZMod 4}
    (hin : ∀ x, o.out (x, k x) = false ∧ o.out (x, k x + 1) = false) (p : P.Crossing × Bool) :
    o.out (inDart P k p) = false ∧ o.out (outDart P k p) = true := by
  obtain ⟨x, l⟩ := p
  have e₁ := o.out_opp (x, k x)
  have e₂ := o.out_opp (x, k x + 1)
  simp only [PD.opp, (hin x).1, (hin x).2, add_assoc, Bool.not_false,
    show (1 : ZMod 4) + 2 = 3 by decide] at e₁ e₂
  cases l <;> simp [inDart, outDart, (hin x).1, (hin x).2, e₁, e₂]

/-- A strand leaves at two darts and arrives at two. -/
theorem eq_inDart_or_outDart {P : PD} {o : P.Orientation} {k : P.Crossing → ZMod 4}
    (hin : ∀ x, o.out (x, k x) = false ∧ o.out (x, k x + 1) = false) (d : P.Dart) :
    (o.out d = false ∧ (d = inDart P k (d.1, true) ∨ d = inDart P k (d.1, false))) ∨
      (o.out d = true ∧ (d = outDart P k (d.1, true) ∨ d = outDart P k (d.1, false))) := by
  obtain ⟨x, i⟩ := d
  obtain ⟨j, rfl⟩ : ∃ j, i = k x + j := ⟨i - k x, (add_sub_cancel (k x) i).symm⟩
  have h₂ : o.out (x, k x + 2) = true := (out_inDart hin (x, true)).2
  have h₃ : o.out (x, k x + 3) = true := (out_inDart hin (x, false)).2
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with rfl | rfl | rfl | rfl
  · exact .inl ⟨by rw [add_zero]; exact (hin x).1, .inl (by simp [inDart])⟩
  · exact .inl ⟨(hin x).2, .inr (by simp [inDart])⟩
  · exact .inr ⟨h₂, .inl (by simp [outDart])⟩
  · exact .inr ⟨h₃, .inr (by simp [outDart])⟩

/-- A code with a triangle of strands running the same way, named so that the dart at the first
corner goes out and that at the second comes in. -/
theorem corners_of_out {P : PD} {o : P.Orientation} {k : P.Crossing → ZMod 4}
    (hin : ∀ x, o.out (x, k x) = false ∧ o.out (x, k x + 1) = false) {a b c : P.Dart}
    (hab : P.edge (P.rot a) = b) (hbc : P.edge (P.rot b) = c) (hca : P.edge (P.rot c) = a)
    (ha : o.out a = true) (hb : o.out b = false) :
    a = outDart P k (a.1, true) ∧
      (o.out c = true → b = inDart P k (b.1, true) ∧ c = outDart P k (c.1, false)) ∧
      (o.out c = false → b = inDart P k (b.1, false) ∧ c = inDart P k (c.1, true)) := by
  have hout := out_inDart hin
  have hra : o.out (P.rot a) = true := by
    have := o.out_edge (P.rot a)
    rw [hab, hb] at this
    simpa using this.symm
  have hrb : o.out c = !o.out (P.rot b) := hbc ▸ o.out_edge (P.rot b)
  have hrc : o.out (P.rot c) = false := by
    have := o.out_edge (P.rot c)
    rw [hca, ha] at this
    simpa using this.symm
  have ea := eq_inDart_or_outDart hin a
  have eb := eq_inDart_or_outDart hin b
  have ec := eq_inDart_or_outDart hin c
  rw [ha] at ea
  rw [hb] at eb
  simp only [reduceCtorEq, false_and, true_and, false_or, or_false] at ea eb
  refine ⟨?_, fun hc => ⟨?_, ?_⟩, fun hc => ⟨?_, ?_⟩⟩
  · rcases ea with e | e
    · exact e
    · rw [e, (rot_inDart P k a.1).2.2.2, (hout _).1] at hra
      simp at hra
  · rcases eb with e | e
    · exact e
    · rw [e, (rot_inDart P k b.1).2.1, (hout _).2, hc] at hrb
      simp at hrb
  · rw [hc] at ec
    simp only [reduceCtorEq, false_and, true_and, false_or] at ec
    rcases ec with e | e
    · rw [e, (rot_inDart P k c.1).2.2.1, (hout _).2] at hrc
      simp at hrc
    · exact e
  · rcases eb with e | e
    · rw [e, (rot_inDart P k b.1).1, (hout _).1, hc] at hrb
      simp at hrb
    · exact e
  · rw [hc] at ec
    simp only [reduceCtorEq, false_and, true_and, or_false] at ec
    rcases ec with e | e
    · exact e
    · rw [e, (rot_inDart P k c.1).2.1, (hout _).2] at hrc
      simp at hrc

/-- Renaming the corners in their cyclic order gives the same exchange. -/
theorem trianglePerm_rotate (P : PD) {a b c : P.Dart} (h₁ : a.1 ≠ b.1) (h₂ : b.1 ≠ c.1)
    (h₃ : a.1 ≠ c.1) : P.trianglePerm b c a = P.trianglePerm a b c := by
  have comm : ∀ x y z w : P.Dart, x ≠ z → x ≠ w → y ≠ z → y ≠ w →
      Commute (Equiv.swap x y) (Equiv.swap z w) := fun x y z w e₁ e₂ e₃ e₄ =>
    Equiv.Perm.Disjoint.commute fun u => by
      by_cases hx : u = x ∨ u = y
      · right
        rcases hx with rfl | rfl <;> exact Equiv.swap_apply_of_ne_of_ne ‹_› ‹_›
      · left
        simp only [not_or] at hx
        exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
  have four : ∀ z : ZMod 4, z + 1 ≠ z ∧ z + 1 ≠ z + 2 ∧ z + 1 + 2 ≠ z ∧ z + 1 + 2 ≠ z + 2 := by
    decide
  obtain ⟨A, i⟩ := a
  obtain ⟨B, j⟩ := b
  obtain ⟨C, m⟩ := c
  have ne₁ : B ≠ A := h₁.symm
  have ne₂ : C ≠ B := h₂.symm
  have ne₃ : C ≠ A := h₃.symm
  have fi := four i
  have fj := four j
  have hc : Commute (Equiv.swap (P.rot (A, i)) (P.opp (B, j)) *
      Equiv.swap (P.opp (P.rot (A, i))) (B, j))
      (Equiv.swap (P.rot (B, j)) (P.opp (C, m)) * Equiv.swap (P.opp (P.rot (B, j))) (C, m) *
        Equiv.swap (P.rot (C, m)) (P.opp (A, i)) * Equiv.swap (P.opp (P.rot (C, m))) (A, i)) := by
    refine ((((comm _ _ _ _ ?_ ?_ ?_ ?_).mul_right (comm _ _ _ _ ?_ ?_ ?_ ?_)).mul_right
      (comm _ _ _ _ ?_ ?_ ?_ ?_)).mul_right (comm _ _ _ _ ?_ ?_ ?_ ?_)).mul_left
      ((((comm _ _ _ _ ?_ ?_ ?_ ?_).mul_right (comm _ _ _ _ ?_ ?_ ?_ ?_)).mul_right
      (comm _ _ _ _ ?_ ?_ ?_ ?_)).mul_right (comm _ _ _ _ ?_ ?_ ?_ ?_))
    all_goals simp [PD.rot, PD.opp, ne₁, ne₁.symm, ne₂.symm, ne₃.symm, fi.1, fi.2.1, fi.2.2.1,
      fi.2.2.2, fj.1.symm, fj.2.1.symm, fj.2.2.1.symm, fj.2.2.2.symm]
  simpa only [PD.trianglePerm, mul_assoc] using hc.eq.symm

/-- A crossing of a drawing is positive exactly if its sign in a code is. -/
theorem isOver_eq_true_iff_sign {P : PD} {o : P.Orientation} {x : P.Crossing} {i : ZMod 4}
    (h : o.out (x, i) = false ∧ o.out (x, i + 1) = false) :
    P.isOver (x, i) = true ↔ P.sign o x = 1 := by
  rw [PD.sign_eq_ite P o x i, h.1, h.2, P.isOver_rot x i]
  cases P.isOver (x, i) <;> simp

/-- **The move read on drawings.**  A code flipped at a triangle of positive crossings whose
three strands run the same way gives two diagrams that differ by the braid-like move, the word
`121` of positive crossings on the one side. -/
theorem IsCodedBy.exists_thirdMatch {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} (h : D.IsCodedBy P o) (h' : D'.IsCodedBy P' o') {a b c : P.Dart}
    (hne : a.1 ≠ b.1 ∧ b.1 ≠ c.1 ∧ a.1 ≠ c.1) (hab : P.edge (P.rot a) = b)
    (hbc : P.edge (P.rot b) = c) (hca : P.edge (P.rot c) = a)
    (hout : ¬ (o.out a = o.out b ∧ o.out b = o.out c))
    (hs : P.sign o a.1 = 1 ∧ P.sign o b.1 = 1 ∧ P.sign o c.1 = 1)
    (hflip : P.FlipsAtCarrying a b c P' o.out o'.out) :
    (∃ m : ThirdMatch D D' true, ∀ i, D.IsPositive (m.corner i)) ∨
      ∃ m : ThirdMatch D' D true, ∀ i, D'.IsPositive (m.corner i) := by
  suffices key : ∀ a b c : P.Dart, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
      P.edge (P.rot a) = b → P.edge (P.rot b) = c → P.edge (P.rot c) = a →
      P.sign o a.1 = 1 ∧ P.sign o b.1 = 1 ∧ P.sign o c.1 = 1 →
      o.out a = true → o.out b = false → P.FlipsAtCarrying a b c P' o.out o'.out →
      (∃ m : ThirdMatch D D' true, ∀ i, D.IsPositive (m.corner i)) ∨
        ∃ m : ThirdMatch D' D true, ∀ i, D'.IsPositive (m.corner i) by
    have hflip' : ∀ a b c : P.Dart, a.1 ≠ b.1 → b.1 ≠ c.1 → a.1 ≠ c.1 →
        P.FlipsAtCarrying a b c P' o.out o'.out → P.FlipsAtCarrying b c a P' o.out o'.out :=
      fun a b c h₁ h₂ h₃ hf => by
        simpa only [PD.FlipsAtCarrying, PD.flipEdge, trianglePerm_rotate P h₁ h₂ h₃] using hf
    cases ha : o.out a <;> cases hb : o.out b <;> cases hc : o.out c
    case false.false.false => simp [ha, hb, hc] at hout
    case true.true.true => simp [ha, hb, hc] at hout
    case true.false.false => exact key a b c hne.1 hne.2.1 hne.2.2 hab hbc hca hs ha hb hflip
    case true.false.true => exact key a b c hne.1 hne.2.1 hne.2.2 hab hbc hca hs ha hb hflip
    case true.true.false =>
      exact key b c a hne.2.1 hne.2.2.symm hne.1.symm hbc hca hab ⟨hs.2.1, hs.2.2, hs.1⟩ hb hc
        (hflip' a b c hne.1 hne.2.1 hne.2.2 hflip)
    case false.true.false =>
      exact key b c a hne.2.1 hne.2.2.symm hne.1.symm hbc hca hab ⟨hs.2.1, hs.2.2, hs.1⟩ hb hc
        (hflip' a b c hne.1 hne.2.1 hne.2.2 hflip)
    all_goals
      exact key c a b hne.2.2.symm hne.1 hne.2.1.symm hca hab hbc ⟨hs.2.2, hs.1, hs.2.1⟩ hc ha
        (hflip' b c a hne.2.1 hne.2.2.symm hne.1.symm
          (hflip' a b c hne.1 hne.2.1 hne.2.2 hflip))
  intro a b c h₁ h₂ h₃ hab hbc hca hs ha hb hflip
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h
  obtain ⟨σ', k', hin', hpos', harc', hloops'⟩ := h'
  obtain ⟨hl, e, r, hedge, hover, hdir⟩ := hflip
  have hk : ∀ x, k' (e x) = k x + r x := fun x => by
    refine eq_of_out_false o' (e x) (hin' _).1 (hin' _).2 ?_ ?_
    · rw [hdir, (hin x).1]
    · rw [add_right_comm, hdir, (hin x).2]
  obtain ⟨eq⟩ : Nonempty (D.PlainLoop ≃ D'.PlainLoop) := by
    refine ⟨(Finite.card_eq.1 ?_).some⟩
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hloops, ← hloops', hl]
  -- the arcs of the code are the arcs of the drawing
  let Φ : P.Crossing × Bool → Fin D.numCrossings × Bool := Prod.map σ id
  have arcD : ∀ p : P.Crossing × Bool,
      P.edge (outDart P k p) = inDart P k (Prod.map σ.symm id (D.arcEnd (Φ p))) := fun p =>
    edge_arcEnd harc p.1 p.2
  have arcD' : ∀ p : P.Crossing × Bool, P'.edge (e p.1, (outDart P k p).2 + r p.1) =
      (σ'.symm (D'.arcEnd (σ' (e p.1), p.2)).1, k' (σ'.symm (D'.arcEnd (σ' (e p.1), p.2)).1) +
        bif (D'.arcEnd (σ' (e p.1), p.2)).2 then 0 else 1) := fun p => by
    rw [← edge_arcEnd harc' (e p.1) p.2, hk, outDart, add_right_comm]
  have dartInj : ∀ p q : P.Crossing × Bool, inDart P k p = inDart P k q → p = q := by
    rintro ⟨x, u⟩ ⟨y, v⟩ h
    simp only [inDart, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    revert h
    simp only [add_right_inj, Prod.mk.injEq, true_and]
    cases u <;> cases v <;> decide
  have harc₂ : ∀ p q : P.Crossing × Bool, P.edge (outDart P k p) = inDart P k q →
      D.arcEnd (Φ p) = Φ q := fun p q hpq => by
    rw [arcD] at hpq
    rw [← dartInj _ _ hpq]
    simp [Φ, Prod.map]
  obtain ⟨ea, hT, hF⟩ := corners_of_out hin hab hbc hca ha hb
  obtain ⟨r₀, r₁, r₂, r₃⟩ := rot_inDart P k a.1
  obtain ⟨s₀, s₁, s₂, s₃⟩ := rot_inDart P k b.1
  obtain ⟨t₀, t₁, t₂, t₃⟩ := rot_inDart P k c.1
  have oppD : ∀ p : P.Crossing × Bool, P.opp (inDart P k p) = outDart P k p ∧
      P.opp (outDart P k p) = inDart P k p := by
    rintro ⟨x, l⟩
    cases l <;> simp only [PD.opp, inDart, outDart, cond_true, cond_false, add_zero, add_assoc,
      Prod.mk.injEq, true_and, add_right_inj, add_eq_left] <;> decide
  -- a triangle of the code gives a triangle of the drawing and its exchange of passages
  have fin : ∀ (l : Bool) (t : Fin 3 → P.Crossing), Function.Injective t →
      D.arcEnd (Φ (t 0, l)) = Φ (t 1, l) → D.arcEnd (Φ (t 1, !l)) = Φ (t 2, !l) →
      D.arcEnd (Φ (t 0, !l)) = Φ (t 2, l) →
      (∀ p, P.trianglePerm a b c (inDart P k p) =
          inDart P k (Prod.map σ.symm id (D.passageSwap l (σ ∘ t) (Φ p))) ∧
        P.trianglePerm a b c (outDart P k p) =
          outDart P k (Prod.map σ.symm id (D.passageSwap l (σ ∘ t) (Φ p)))) →
      (∀ i, P.sign o (t i) = 1) →
      ∃ m : ThirdMatch D D' l, ∀ i, D.IsPositive (m.corner i) := by
    intro l t ht a₁ a₂ a₃ hperm hsign
    have tri : D.IsBraidTriangle l (σ ∘ t) := ⟨σ.injective.comp ht, a₁, a₂, a₃⟩
    refine ⟨⟨σ ∘ t, tri, (σ.symm.trans e).trans σ', fun x => ?_, fun x => ?_, eq⟩, fun i =>
      (hpos (t i)).1 ((isOver_eq_true_iff_sign (hin (t i))).2 (hsign i))⟩
    · obtain ⟨x, rfl⟩ := σ.surjective x
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [← hpos', ← hpos, hk, hover]
    · obtain ⟨⟨x, u⟩, rfl⟩ := (σ.prodCongr (Equiv.refl Bool)).surjective x
      obtain ⟨⟨y, v⟩, hy⟩ := (σ.prodCongr (Equiv.refl Bool)).surjective
        (D.passageSwap l (σ ∘ t) (Φ (x, u)))
      have hy' : D.passageSwap l (σ ∘ t) (Φ (x, u)) = Φ (y, v) := hy.symm
      show D'.arcEnd (Prod.map ((σ.symm.trans e).trans σ') id
          (D.passageSwap l (σ ∘ t) (Φ (x, u)))) = _
      rw [hy']
      have h₁ := hedge y (outDart P k (y, v)).2
      have hflipEdge : P.flipEdge a b c (y, (outDart P k (y, v)).2) =
          inDart P k (Prod.map σ.symm id (D.passageSwap l (σ ∘ t) (D.arcEnd (Φ (x, u))))) := by
        show P.trianglePerm a b c (P.edge ((P.trianglePerm a b c).symm (outDart P k (y, v)))) = _
        have : (P.trianglePerm a b c).symm (outDart P k (y, v)) = outDart P k (x, u) := by
          rw [Equiv.symm_apply_eq, (hperm (x, u)).2, hy']
          simp [Φ, Prod.map]
        rw [this, arcD, (hperm _).1]
        simp [Φ, Prod.map]
      rw [arcD' (y, v), hflipEdge] at h₁
      show D'.arcEnd (σ' (e (σ.symm (σ y))), v) = _
      rw [Equiv.symm_apply_apply]
      generalize hz : D.passageSwap l (σ ∘ t) (D.arcEnd (Φ (x, u))) = z at h₁
      show _ = Prod.map _ id (D.passageSwap l (σ ∘ t) (D.arcEnd (Φ (x, u))))
      rw [hz]
      obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₁
      simp only [inDart, Prod.map] at h₂ h₃
      refine Prod.ext ?_ ?_
      · exact σ'.symm_apply_eq.1 h₂
      · rw [h₂, hk, add_right_comm, add_left_inj, add_right_inj] at h₃
        revert h₃
        simp only [Prod.map, id]
        generalize (D'.arcEnd (σ' (e y), v)).2 = q
        generalize z.2 = q'
        revert q q'
        decide
  obtain ⟨hA, hB⟩ : (∀ p q : P.Crossing × Bool, inDart P k p ≠ outDart P k q) ∧
      ∀ p q : P.Crossing × Bool, outDart P k p ≠ inDart P k q := by
    constructor <;> intro p q h <;> have h' := congrArg o.out h <;>
      simp [(out_inDart hin p).1, (out_inDart hin p).2, (out_inDart hin q).1,
        (out_inDart hin q).2] at h'
  have iin : Function.Injective (inDart P k) := fun p q => dartInj p q
  have iout : Function.Injective (outDart P k) := fun p q h => iin <| by
    rw [← (oppD p).2, ← (oppD q).2, h]
  -- the swaps of the darts are the swaps of the passages
  have hcount : ∀ u v : P.Crossing × Bool, ∀ p, Equiv.swap (inDart P k u) (inDart P k v)
        (inDart P k p) = inDart P k (Equiv.swap u v p) ∧
      Equiv.swap (inDart P k u) (inDart P k v) (outDart P k p) = outDart P k p ∧
      Equiv.swap (outDart P k u) (outDart P k v) (inDart P k p) = inDart P k p ∧
      Equiv.swap (outDart P k u) (outDart P k v) (outDart P k p) =
        outDart P k (Equiv.swap u v p) := fun u v p =>
    ⟨iin.swap_apply _ _ _, Equiv.swap_apply_of_ne_of_ne (hB _ _) (hB _ _),
      Equiv.swap_apply_of_ne_of_ne (hA _ _) (hA _ _), iout.swap_apply _ _ _⟩
  have swap₁ := fun u v p => (hcount u v p).1
  have swap₂ := fun u v p => (hcount u v p).2.1
  have swap₃ := fun u v p => (hcount u v p).2.2.1
  have swap₄ := fun u v p => (hcount u v p).2.2.2
  cases hc : o.out c
  · obtain ⟨eb, ec⟩ := hF hc
    refine .inr ((fin false ![a.1, b.1, c.1] ?_ ?_ ?_ ?_ ?_ (Fin.forall_fin_succ.2
      ⟨hs.1, Fin.forall_fin_two.2 ⟨hs.2.1, hs.2.2⟩⟩)).elim fun m hm =>
        ⟨m.symm, fun i => (m.positive_iff _).2 (hm i.rev)⟩)
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm] at h ⊢
    · refine harc₂ (a.1, false) (b.1, false) ?_
      rw [← r₂, ← ea, hab]; exact eb
    · refine harc₂ (b.1, true) (c.1, true) ?_
      rw [← s₁, ← eb, hbc]; exact ec
    · refine harc₂ (a.1, true) (c.1, false) ?_
      rw [← t₀, ← ec, ← ea]
      conv_lhs => rw [← hca]
      exact P.edge_edge _
    · intro p
      obtain ⟨x, u⟩ := p
      have : P.trianglePerm a b c =
          Equiv.swap (outDart P k (a.1, false)) (outDart P k (b.1, false)) *
          Equiv.swap (inDart P k (a.1, false)) (inDart P k (b.1, false)) *
          Equiv.swap (outDart P k (b.1, true)) (outDart P k (c.1, true)) *
          Equiv.swap (inDart P k (b.1, true)) (inDart P k (c.1, true)) *
          Equiv.swap (inDart P k (c.1, false)) (inDart P k (a.1, true)) *
          Equiv.swap (outDart P k (c.1, false)) (outDart P k (a.1, true)) := by
        conv_lhs => rw [ea, eb, ec]
        simp only [PD.trianglePerm, r₂, s₁, t₀, (oppD _).1, (oppD _).2]
      simp only [this, Equiv.Perm.mul_apply, swap₁, swap₂, swap₃, swap₄, Φ, passageSwap]
      have cases₃ : x = a.1 ∨ x = b.1 ∨ x = c.1 ∨ (x ≠ a.1 ∧ x ≠ b.1 ∧ x ≠ c.1) := by tauto
      rcases cases₃ with rfl | rfl | rfl | ⟨xa, xb, xc⟩
      case inr.inr.inr =>
        constructor <;> congr 1 <;> cases u <;> simp [Equiv.swap_apply_def, xa, xb, xc]
      all_goals constructor <;> congr 1 <;> cases u <;>
        simp [Equiv.swap_apply_def, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm]
  · obtain ⟨eb, ec⟩ := hT hc
    refine .inl (fin true ![a.1, c.1, b.1] ?_ ?_ ?_ ?_ ?_
      (Fin.forall_fin_succ.2 ⟨hs.1, Fin.forall_fin_two.2 ⟨hs.2.2, hs.2.1⟩⟩))
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp [h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm] at h ⊢
    · refine harc₂ (a.1, true) (c.1, true) ?_
      rw [← t₃, ← ec, ← ea]
      conv_lhs => rw [← hca]
      exact P.edge_edge _
    · refine harc₂ (c.1, false) (b.1, false) ?_
      rw [← s₀, ← eb, ← ec]
      conv_lhs => rw [← hbc]
      exact P.edge_edge _
    · refine harc₂ (a.1, false) (b.1, true) ?_
      rw [← r₂, ← ea, hab]; exact eb
    · intro p
      obtain ⟨x, u⟩ := p
      have : P.trianglePerm a b c =
          Equiv.swap (outDart P k (a.1, false)) (outDart P k (b.1, true)) *
          Equiv.swap (inDart P k (a.1, false)) (inDart P k (b.1, true)) *
          Equiv.swap (inDart P k (b.1, false)) (inDart P k (c.1, false)) *
          Equiv.swap (outDart P k (b.1, false)) (outDart P k (c.1, false)) *
          Equiv.swap (inDart P k (c.1, true)) (inDart P k (a.1, true)) *
          Equiv.swap (outDart P k (c.1, true)) (outDart P k (a.1, true)) := by
        conv_lhs => rw [ea, eb, ec]
        simp only [PD.trianglePerm, r₂, s₀, t₃, (oppD _).1, (oppD _).2]
      simp only [this, Equiv.Perm.mul_apply, swap₁, swap₂, swap₃, swap₄, Φ, passageSwap]
      have cases₃ : x = a.1 ∨ x = b.1 ∨ x = c.1 ∨ (x ≠ a.1 ∧ x ≠ b.1 ∧ x ≠ c.1) := by tauto
      rcases cases₃ with rfl | rfl | rfl | ⟨xa, xb, xc⟩
      case inr.inr.inr =>
        constructor <;> congr 1 <;> cases u <;> simp [Equiv.swap_apply_def, xa, xb, xc]
      all_goals constructor <;> congr 1 <;> cases u <;>
        simp [Equiv.swap_apply_def, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm]

/-- A triangle of an oriented third move runs cyclically only if the crossing of the top with the
bottom strand differs in sign from the two others. -/
theorem not_cyclic_of_sign {X : Σ P : PD, P.Orientation} {a b c : X.1.Dart} {tm tb mb : Bool}
    (hab : X.1.edge (X.1.rot a) = b) (hbc : X.1.edge (X.1.rot b) = c)
    (hca : X.1.edge (X.1.rot c) = a) (ha : X.1.isOver a = true) (hc : X.1.isOver c = false)
    (htm : tm = true ↔ X.1.sign X.2 (if X.1.isOver b then a.1 else c.1) = 1)
    (htb : tb = true ↔ X.1.sign X.2 (if X.1.isOver b then c.1 else a.1) = 1)
    (hmb : mb = true ↔ X.1.sign X.2 b.1 = 1) (h : tb = tm ∨ tb = mb) :
    ¬ (X.2.out a = X.2.out b ∧ X.2.out b = X.2.out c) := by
  rintro ⟨e₁, e₂⟩
  -- at a corner the dart after it is read from the next corner
  have hsign : ∀ d : X.1.Dart, X.1.sign X.2 d.1 = 1 ↔
      ((X.2.out d == X.2.out (X.1.rot d)) != X.1.isOver (X.1.rot d)) = true := fun d => by
    obtain ⟨x, i⟩ := d
    have o₀ := X.2.out_opp (x, 0)
    have o₁ := X.2.out_opp (x, 1)
    have v₁ := X.1.isOver_eq x i
    simp only [PD.opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at o₀ o₁
    rw [PD.sign, PD.rot, X.1.isOver_rot x i, v₁]
    rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
        rfl | rfl | rfl | rfl <;>
      simp only [zero_add, show (1 : ZMod 4) + 1 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
        show (3 : ZMod 4) + 1 = 0 by decide] <;>
      cases h₀ : X.2.out (x, 0) <;> cases h₁ : X.2.out (x, 1) <;>
      cases h₂ : X.1.oddOver x <;> simp_all +decide
  have hrot : ∀ d d' : X.1.Dart, X.1.edge (X.1.rot d) = d' → X.2.out (X.1.rot d) = !X.2.out d' :=
    fun d d' hd => by rw [← hd, X.2.out_edge, Bool.not_not]
  have hover : ∀ d : X.1.Dart, X.1.isOver (X.1.rot d) = !X.1.isOver d := fun d =>
    X.1.isOver_rot d.1 d.2
  have ka := hsign a
  have kb := hsign b
  have kc := hsign c
  rw [hrot a b hab, hover, ha, e₁] at ka
  rw [hrot b c hbc, hover, e₂] at kb
  rw [hrot c a hca, hover, hc, e₁, e₂] at kc
  cases hb : X.1.isOver b <;> cases hout : X.2.out c <;> simp [hb, hout] at ka kb kc htm htb hmb <;>
    cases tm <;> cases tb <;> cases mb <;> simp_all

/-- The third move with three positive crossings gives diagrams that differ by the braid-like
move, the word `121` of positive crossings being on one of the two sides. -/
theorem exists_thirdMatch_of_flips {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} (h : D.IsCodedBy P o) (h' : D'.IsCodedBy P' o')
    (hflip : PD.FlipsOrientedTriangle true true true ⟨P, o⟩ ⟨P', o'⟩) :
    (∃ m : ThirdMatch D D' true, ∀ i, D.IsPositive (m.corner i)) ∨
      ∃ m : ThirdMatch D' D true, ∀ i, D'.IsPositive (m.corner i) := by
  obtain ⟨a, b, c, h₁, h₂, h₃, hab, hbc, hca, ha, hc, htm, htb, hmb, hf⟩ := hflip
  refine h.exists_thirdMatch h' ⟨h₁, h₂, h₃⟩ hab hbc hca
    (not_cyclic_of_sign hab hbc hca ha hc htm htb hmb (.inl rfl)) ?_ hf
  have e₁ := htm.1 rfl
  have e₂ := htb.1 rfl
  cases hb : P.isOver b <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at e₁ e₂
  · exact ⟨e₂, hmb.1 rfl, e₁⟩
  · exact ⟨e₁, hmb.1 rfl, e₂⟩

end DrawnDiagram

end GlFoam
