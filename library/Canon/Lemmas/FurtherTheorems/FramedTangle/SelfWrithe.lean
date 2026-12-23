/-
Framed Reidemeister moves keep the framing of every strand.
-/
import Canon.Lemmas.BarNatan.StrandPair
import Canon.Lemmas.BarNatan.TangleLinking
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.FurtherTheorems.FramedTangle.Moves

/-!
# Framed Reidemeister moves and the framing of the strands

The framing of a strand in a diagram is the sum of the signs of its crossings with itself.  The
usual first move changes it, the framed moves do not.  More generally, colour the strands with two
colours and let every crossing contribute a number `w x y ε` that depends on the colours `x`, `y` of
its two strands and on its sign `ε`.  If `w` is symmetric in the colours and odd in the sign, then
framed moves do not change the sum over the crossings.

## Main results

* `BarNatan.OrientedTangleDiagram.IsStrandColouring.eq_of_numClosed_eq_zero`: without closed strands
  a colouring of the strands with one colour at all ends is constant.
* `FurtherTheorems.FramedTangle.FramedReidemeisterEquivalent.colouringSet_eq`: diagrams of one framed
  tangle have the same colourings of their strands, with the same sums over the crossings.
-/

namespace BarNatan.OrientedTangleDiagram

variable {s : List Bool} {w : Bool → Bool → ℤ → ℤ}

/-- In a diagram without closed strands every marked point lies on a strand with ends, so a
colouring of the strands that has one colour at all ends has this colour everywhere. -/
theorem IsStrandColouring.eq_of_numClosed_eq_zero {T : OrientedTangleDiagram s}
    {κ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool} (hκ : T.IsStrandColouring κ)
    (hT : T.toTangleDiagram.numClosed = 0) {x₀ : Bool} (h : ∀ q, κ (Sum.inl q) = x₀)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) : κ x = x₀ := by
  have ha := ArcDiagram.substArc_involutive T.arcs fun _ => crossStrands
  have hb := ArcDiagram.substSeam_involutive (ι := Fin T.numCrossings) (ks := fun _ => 4)
    (k := s.length) (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
  have hl : IsEmpty (ArcDiagram.SubstLoop T.arcs fun _ => crossStrands) :=
    Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_left hT)
  obtain ⟨z, hz, hfree⟩ :
      ∃ z, (curveSetoid ha hb).r (Sum.inl x) z ∧ ArcDiagram.substSeam z = z := by
    by_contra hne
    push Not at hne
    exact hl.false (ClosedCurve.ofPoint ha hb (Sum.inl x) hne)
  let Φ : ArcDiagram.SubstEnd (Fin T.numCrossings) (fun _ => 4) s.length (fun _ => Fin 0)
      (fun _ i => i.elim0) → Bool :=
    Sum.elim κ fun y => Sum.elim (fun p => κ (Sum.inr ⟨y.1, p⟩)) (fun z => z.1.elim0) y.2
  have key : Φ (Sum.inl x) = Φ z := by
    refine apply_eq_of_curveSetoid ha hb Φ ?_ ?_ hz
    · rintro (y | ⟨c, (p | y)⟩)
      · exact hκ.1 y
      · exact hκ.2 c p
      · exact y.1.elim0
    · rintro ((q | ⟨c, p⟩) | ⟨c, (p | y)⟩)
      · rfl
      · rfl
      · rfl
      · exact y.1.elim0
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · exact key.trans (h q)
  · exact absurd hfree Sum.inr_ne_inl
  · exact absurd hfree Sum.inl_ne_inr
  · exact y.1.elim0

/-- The sum over the crossings of an odd function of their signs is the writhe times its value at
`1`. -/
theorem sum_apply_sign (T : OrientedTangleDiagram s) {f : ℤ → ℤ} (hf : ∀ ε, f (-ε) = -f ε) :
    ∑ c, f (T.sign c) = (T.numPositive - T.numNegative) * f 1 := by
  unfold numPositive numNegative
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : T.sign c = 1 ∨ T.sign c = -1 := by
    unfold sign
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  rcases hc with hc | hc
  · rw [hc, if_pos rfl, if_neg (by decide), sub_zero, one_mul]
  · rw [hc, if_pos rfl, if_neg (by decide), zero_sub, neg_one_mul, hf]

/-- A diagram of a single unknotted strand whose writhe vanishes has the colourings of the strand
without crossings. -/
theorem colouringSet_eq_strand (hodd : ∀ x y ε, w x y (-ε) = -w x y ε) {a : Bool}
    {P : OrientedTangleDiagram [a, !a]} (h : OrientedTangle.mk P = OrientedTangle.mk (strand a))
    (hP : P.numPositive = P.numNegative) : P.colouringSet w = (strand a).colouringSet w := by
  have hcl : P.toTangleDiagram.numClosed = 0 :=
    (congrArg OrientedTangle.numClosed h).trans
      (by decide +kernel : TangleDiagram.strand.numClosed = 0)
  have hsum : ∀ κ, P.IsStrandColouring κ → P.crossingSum w κ = 0 := fun κ hκ => by
    obtain ⟨κ', hκ', h1, -⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h hκ
    have h2 : ∀ q : Fin 2, κ (Sum.inl q) = κ (Sum.inl (0 : Fin 2)) := fun q => by
      match q with
      | 0 => rfl
      | 1 => exact (h1 _).symm.trans ((hκ'.1 (Sum.inl (0 : Fin 2))).trans (h1 _))
    have h3 := hκ.eq_of_numClosed_eq_zero hcl h2
    unfold crossingSum
    simp only [h3]
    rw [P.sum_apply_sign (hodd _ _), hP, sub_self, zero_mul]
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨β, ℓ⟩ ⟨κ, hκ, rfl, rfl⟩
    obtain ⟨κ', hκ', h1, -⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h hκ
    exact ⟨κ', hκ', funext h1, (hsum κ hκ).symm⟩
  · rintro ⟨β, ℓ⟩ ⟨κ, hκ, rfl, rfl⟩
    obtain ⟨κ', hκ', h1, -⟩ := OrientedTangle.exists_isStrandColouring_of_mk_eq h.symm hκ
    exact ⟨κ', hκ', funext h1, hsum κ' hκ'⟩

end BarNatan.OrientedTangleDiagram

open BarNatan BarNatan.OrientedTangleDiagram

namespace FurtherTheorems.FramedTangle

variable {s : List Bool} {T T' : OrientedTangleDiagram s} {w : Bool → Bool → ℤ → ℤ}

/-- A framed move does not change the colourings of the strands, the colours at the ends and the sum
over the crossings. -/
theorem FramedMove.colouringSet_eq (hw : ∀ x y ε, w x y ε = w y x ε)
    (hodd : ∀ x y ε, w x y (-ε) = -w x y ε) (h : FramedMove T T') :
    T.colouringSet w = T'.colouringSet w := by
  induction h with
  | r1 h h' hp hn =>
    exact colouringSet_eq_strand hodd ((Quot.sound (.inr h)).trans (Quot.sound (.inr h')))
      (hp.trans hn.symm)
  | r2 a c => exact colouringSet_bigon hw hodd a c
  | r3 h a b c => exact colouringSet_triangle h a b c
  | act D T T' i J ν hJ J' ν' hJ' _ hj ih =>
    refine colouringSet_eq_of_isActOriented (OrientedPlanarArcCode.isActOriented_composite hJ ν)
      (OrientedPlanarArcCode.isActOriented_composite hJ' ν') fun j => ?_
    by_cases hji : j = i
    · exact hji ▸ ih
    · rw [hj j hji]

/-- **Diagrams of one framed tangle** have the same colourings of their strands, with the same
colours at the ends and the same sums over the crossings. -/
theorem FramedReidemeisterEquivalent.colouringSet_eq (hw : ∀ x y ε, w x y ε = w y x ε)
    (hodd : ∀ x y ε, w x y (-ε) = -w x y ε) (h : FramedReidemeisterEquivalent T T') :
    T.colouringSet w = T'.colouringSet w := by
  induction h with
  | rel _ _ h => exact h.elim (Iso.colouringSet_eq hw) (FramedMove.colouringSet_eq hw hodd)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The framing of the strands**: if two diagrams draw one framed tangle, every colouring of the
strands of the first is matched by a colouring of the strands of the second with the same colours at
the ends and with the same sum of the signs of the crossings at which strands of the colour `true`
meet. -/
theorem FramedReidemeisterEquivalent.exists_isStrandColouring
    (h : FramedReidemeisterEquivalent T T')
    {κ : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool} (hκ : T.IsStrandColouring κ) :
    ∃ κ', T'.IsStrandColouring κ' ∧ (∀ q, κ' (Sum.inl q) = κ (Sum.inl q)) ∧
      T'.crossingSum (fun x y ε => if x && y then ε else 0) κ' =
        T.crossingSum (fun x y ε => if x && y then ε else 0) κ := by
  have h1 := h.colouringSet_eq (w := fun x y ε => if x && y then ε else 0)
    (fun x y _ => by rw [Bool.and_comm]) fun x y ε => by split_ifs <;> simp
  obtain ⟨κ', hκ', h2, h3⟩ := (Set.ext_iff.1 h1 (_, _)).1 ⟨κ, hκ, rfl, rfl⟩
  exact ⟨κ', hκ', congrFun h2, h3⟩

end FurtherTheorems.FramedTangle
