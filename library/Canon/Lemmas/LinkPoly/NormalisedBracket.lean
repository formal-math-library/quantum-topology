/-
The Kauffman bracket normalised to take the value `1` on a circle.
-/
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Diagram.Skein
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.LinkPoly.Bigon
import Canon.Lemmas.LinkPoly.BracketTriangle
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.JonesTransfer
import Canon.Lemmas.LinkPoly.KauffmanWitness

/-!
# The normalised Kauffman bracket

The Kauffman bracket `⟨D⟩` of a diagram with at least one component is a multiple of
`δ = -A ^ 2 - A ^ (-2)`.  The quotient is the state sum in which a state with `c` circles
contributes `δ ^ (c - 1)`; it takes the value `1` on a circle without crossings.  This file
defines this state sum at a unit `A` of any commutative ring and records how it behaves under
relabellings, under the Reidemeister moves, under added circles and at a crossing.  These are the
rules that characterise Kauffman's invariant of regular isotopy at `a = -A ^ 3`,
`z = A + A⁻¹`, and its Dubrovnik form at `a = -A ^ 3`, `z = A - A⁻¹`.

* `LinkPoly.normBracket`: the normalised state sum.
* `LinkPoly.delta_mul_normBracket`: `δ` times it is the Kauffman state sum.
* `LinkPoly.normBracket_eq_mul_of_kauffmanBracket_eq_mul`: an identity between the Kauffman
  brackets of two diagrams with at least one component gives the same identity between their
  normalised state sums at every unit of every commutative ring.
* `LinkPoly.normBracket_eq_of_iso`, `LinkPoly.normBracket_of_isOmega2`,
  `LinkPoly.normBracket_of_isOmega3`: invariance.
* `LinkPoly.normBracket_of_addsCurl_true`, `LinkPoly.normBracket_of_addsCurl_false`: a positive
  curl multiplies it by `-A ^ 3`, a negative one by `-A⁻¹ ^ 3`.
* `LinkPoly.normBracket_add_of_isKauffmanQuadruple`,
  `LinkPoly.normBracket_sub_of_isKauffmanQuadruple`: the relations between the four diagrams that
  differ at one crossing.
* `LinkPoly.normBracket_unknot`, `LinkPoly.normBracket_kink`,
  `LinkPoly.normBracket_kink_crossingChange`: its values on the diagrams of the unknot with at
  most one crossing.
* `LinkPoly.jonesAt_eq_zpow_mul_normBracket`: the Jones state sum of an oriented diagram at
  `t ^ (1 / 2) = A⁻¹ ^ 2` is `(-A ^ 3) ^ (-w)` times the normalised state sum, `w` the writhe.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The normalised Kauffman state sum of a diagram at a unit `A` of a commutative ring: the sum
over all states `s` of `A ^ a * A⁻¹ ^ b * (-A ^ 2 - A⁻¹ ^ 2) ^ (c - 1)`, where `a` is the number
of crossings with `s c = false`, `b` the number of crossings with `s c = true` and `c` the number
of circles of `s`.  A state without circles, which only the diagram without components has,
contributes `1`. -/
def normBracket (A : Rˣ) (D : PD) : R :=
  ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (D.numCircles s - 1)

/-- For a diagram with a crossing or a loop, `-A ^ 2 - A⁻¹ ^ 2` times the normalised state sum is
the Kauffman state sum. -/
theorem delta_mul_normBracket (A : Rˣ) (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * normBracket A D = bracketAt A D := by
  unfold normBracket bracketAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (one_le_numCircles D h s)
  rw [hk, Nat.add_sub_cancel, pow_succ]
  ring

variable {S : Type*} [CommRing S]

/-- A ring homomorphism carries the normalised state sum at `A` to the normalised state sum at
the image of `A`. -/
theorem map_normBracket (f : R →+* S) (A : Rˣ) (D : PD) :
    f (normBracket A D) = normBracket (Units.map (f : R →* S) A) D := by
  simp [normBracket, map_sum]

/-- The normalised state sum at a unit `A` of a commutative ring is the value at `A` of the
normalised state sum in the ring of Laurent polynomials. -/
theorem eval₂_normBracket (A : Rˣ) (D : PD) :
    eval₂ (Int.castRingHom R) A (normBracket (isUnit_T (R := ℤ) 1).unit D) = normBracket A D := by
  rw [map_normBracket, map_eval₂_unit_T]

/-- **Transfer from the bracket.**  If the Kauffman brackets of two diagrams with at least one
component each satisfy `⟨D'⟩ = p * ⟨D⟩` for a Laurent polynomial `p`, then the normalised state
sums at every unit `A` of every commutative ring satisfy the same identity, with `p` evaluated at
`A`. -/
theorem normBracket_eq_mul_of_kauffmanBracket_eq_mul {D D' : PD}
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) (hD' : 0 < D'.numCrossings ∨ 0 < D'.loops)
    (p : ℤ[T;T⁻¹]) (h : kauffmanBracket D' = p * kauffmanBracket D) (A : Rˣ) :
    normBracket A D' = eval₂ (Int.castRingHom R) A p * normBracket A D := by
  have key : normBracket (isUnit_T (R := ℤ) 1).unit D' =
      p * normBracket (isUnit_T (R := ℤ) 1).unit D := by
    refine mul_left_cancel₀ neg_sq_unit_T_sub_ne_zero ?_
    rw [delta_mul_normBracket _ _ hD', mul_left_comm, delta_mul_normBracket _ _ hD]
    exact h
  rw [← eval₂_normBracket A D', key, map_mul, eval₂_normBracket]

/-- The normalised state sum is unchanged by a relabelling. -/
theorem normBracket_eq_of_iso (A : Rˣ) {D D' : PD} (h : D.Iso D') :
    normBracket A D = normBracket A D' :=
  h.sum_state_eq fun a b c =>
    (A : R) ^ a * ((A⁻¹ : Rˣ) : R) ^ b * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (c - 1)

/-- A diagram from which a curl can be removed has a crossing, and so has a crossing or a loop
what is left of it. -/
theorem pos_of_addsCurl {positive : Bool} {D D' : PD} (h : PD.AddsCurl positive D D') :
    (0 < D.numCrossings ∨ 0 < D.loops) ∧ (0 < D'.numCrossings ∨ 0 < D'.loops) := by
  obtain ⟨d, -, -, f, r, he⟩ := h
  have hD' : 0 < D'.numCrossings ∨ 0 < D'.loops := Or.inl (Fin.pos d.1)
  exact ⟨he.pos (List.nodup_singleton _) hD', hD'⟩

/-- A diagram from which a bigon can be removed has a crossing, and so has a crossing or a loop
what is left of it. -/
theorem pos_of_addsBigon {D D' : PD} (h : D.AddsBigon D') :
    (0 < D.numCrossings ∨ 0 < D.loops) ∧ (0 < D'.numCrossings ∨ 0 < D'.loops) := by
  obtain ⟨a, b, hab, -, -, -, f, r, he⟩ := h
  have hD' : 0 < D'.numCrossings ∨ 0 < D'.loops := Or.inl (Fin.pos a.1)
  exact ⟨he.pos (by simpa using hab) hD', hD'⟩

/-- Adding a positive curl multiplies the normalised state sum by `-A ^ 3`. -/
theorem normBracket_of_addsCurl_true (A : Rˣ) {D D' : PD} (h : PD.AddsCurl true D D') :
    normBracket A D' = -(A : R) ^ 3 * normBracket A D := by
  have hp := pos_of_addsCurl h
  rw [normBracket_eq_mul_of_kauffmanBracket_eq_mul hp.1 hp.2 (-T 3)
    (kauffmanBracket_of_addsCurl_true h) A]
  simp [eval₂_T]

/-- Adding a negative curl multiplies the normalised state sum by `-A⁻¹ ^ 3`. -/
theorem normBracket_of_addsCurl_false (A : Rˣ) {D D' : PD} (h : PD.AddsCurl false D D') :
    normBracket A D' = -((A⁻¹ : Rˣ) : R) ^ 3 * normBracket A D := by
  have hp := pos_of_addsCurl h
  rw [normBracket_eq_mul_of_kauffmanBracket_eq_mul hp.1 hp.2 (-T (-3))
    (kauffmanBracket_of_addsCurl_false h) A]
  simp [eval₂_T]

/-- The normalised state sum is unchanged by a second Reidemeister move. -/
theorem normBracket_of_isOmega2 (A : Rˣ) {D D' : PD} (h : D.IsOmega2 D') :
    normBracket A D' = normBracket A D := by
  have hp : (0 < D.numCrossings ∨ 0 < D.loops) ∧ (0 < D'.numCrossings ∨ 0 < D'.loops) := by
    rcases h.addsBigon with h' | h'
    · exact pos_of_addsBigon h'
    · exact (pos_of_addsBigon h').symm
  rw [normBracket_eq_mul_of_kauffmanBracket_eq_mul hp.1 hp.2 1
    (by rw [one_mul]; exact kauffmanBracket_of_isOmega2 h) A, map_one, one_mul]

/-- The two diagrams of a triangle move have crossings. -/
theorem pos_of_flipsTriangle {D D' : PD} (h : D.FlipsTriangle D') :
    0 < D.numCrossings ∧ 0 < D'.numCrossings := by
  obtain ⟨a, b, c, -, -, -, -, -, -, -, hiso⟩ := PD.flipsTriangle_iff.1 h
  have h1 := hiso.numCrossings_eq
  have h2 : (D.flipTriangle a b c).numCrossings = D.numCrossings := rfl
  have h3 := Fin.pos a.1
  omega

/-- The normalised state sum is unchanged by a third Reidemeister move. -/
theorem normBracket_of_isOmega3 (A : Rˣ) {D D' : PD} (h : D.IsOmega3 D') :
    normBracket A D' = normBracket A D := by
  have hp : 0 < D.numCrossings ∧ 0 < D'.numCrossings := by
    rcases h with h | h
    · exact pos_of_flipsTriangle h
    · exact (pos_of_flipsTriangle h).symm
  rw [normBracket_eq_mul_of_kauffmanBracket_eq_mul (Or.inl hp.1) (Or.inl hp.2) 1
    (by rw [one_mul]; exact (kauffmanBracket_eq_of_isOmega3 h).symm) A, map_one, one_mul]

/-- The normalised state sum is unchanged by relabellings and by the second and third
Reidemeister moves: it is an invariant of regular isotopy. -/
theorem normBracket_eq_of_moves (A : Rˣ) {D D' : PD}
    (h : D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') : normBracket A D = normBracket A D' := by
  rcases h with h | h | h
  · exact normBracket_eq_of_iso A h
  · exact (normBracket_of_isOmega2 A h).symm
  · exact (normBracket_of_isOmega3 A h).symm

/-- The inverse of the unit `-A ^ 3` is `-A⁻¹ ^ 3`. -/
theorem val_inv_neg_pow_three (A : Rˣ) :
    (((-A ^ 3)⁻¹ : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
  rw [inv_neg, ← inv_pow, Units.val_neg, Units.val_pow_eq_pow_val]

/-- Every state of a diagram without crossings has as many circles as the diagram has
components. -/
theorem numCircles_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) (s : D.State) :
    D.numCircles s = D.loops := by
  have hE : IsEmpty D.Dart := ⟨fun d => by have := d.1.2; omega⟩
  have hQ : IsEmpty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
    ⟨fun q => Quotient.inductionOn q fun d => hE.false d⟩
  rw [D.numCircles_eq]
  unfold StateCircles.numCircles
  rw [Nat.card_of_isEmpty, zero_add]

/-- The normalised state sum of a diagram without crossings with `k + 1` components is
`(-A ^ 2 - A⁻¹ ^ 2) ^ k`; in particular it is `1` on a circle. -/
theorem normBracket_of_numCrossings_eq_zero (A : Rˣ) (D : PD) (h : D.numCrossings = 0) :
    normBracket A D = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (D.loops - 1) := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  have : Unique D.State := Pi.uniqueOfIsEmpty _
  unfold normBracket
  rw [Fintype.sum_unique, numCircles_of_numCrossings_eq_zero D h]
  simp

/-- Adding a circle without crossings to a diagram with a crossing or a loop multiplies the
normalised state sum by `-A ^ 2 - A⁻¹ ^ 2`. -/
theorem normBracket_loops_succ (A : Rˣ) (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    normBracket A { D with loops := D.loops + 1 } =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * normBracket A D := by
  unfold normBracket
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (one_le_numCircles D h s)
  have hl : PD.numCircles { D with loops := D.loops + 1 } s = D.numCircles s + 1 :=
    (Nat.add_assoc _ _ _).symm
  rw [hl, hk, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
  ring

/-- The normalised state sum of the round circle is `1`. -/
theorem normBracket_unknot (A : Rˣ) : normBracket A KauffmanWitness.unknot = 1 :=
  (normBracket_of_numCrossings_eq_zero A KauffmanWitness.unknot rfl).trans (pow_zero _)

/-- The normalised state sum of the diagram of the unknot with one positive crossing is
`-A ^ 3`. -/
theorem normBracket_kink (A : Rˣ) : normBracket A KauffmanWitness.kink = -(A : R) ^ 3 := by
  rw [normBracket_of_addsCurl_true A KauffmanWitness.addsCurl_unknot_kink, normBracket_unknot,
    mul_one]

/-- The normalised state sum of the diagram of the unknot with one positive crossing, after the
crossing is changed, is `-A⁻¹ ^ 3`. -/
theorem normBracket_kink_crossingChange (A : Rˣ) :
    normBracket A (KauffmanWitness.kink.crossingChange (0 : Fin 1)) =
      -((A⁻¹ : Rˣ) : R) ^ 3 := by
  rw [normBracket_of_addsCurl_false A KauffmanWitness.addsCurl_unknot_kink_crossingChange,
    normBracket_unknot, mul_one]

/-- The normalised state sum expanded at a crossing: `A` times the sum for the `A`-smoothing plus
`A⁻¹` times the sum for the `B`-smoothing. -/
theorem normBracket_resolve (A : Rˣ) (D : PD) (c : D.Crossing) :
    normBracket A D = (A : R) * normBracket A (D.resolve c false) +
      ((A⁻¹ : Rˣ) : R) * normBracket A (D.resolve c true) :=
  D.sum_state_resolve (A : R) ((A⁻¹ : Rˣ) : R)
    (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (k - 1)) c

/-- The normalised state sum of a diagram with one crossing changed, in terms of the two
smoothings of the original crossing. -/
theorem normBracket_crossingChange (A : Rˣ) (D : PD) (c : D.Crossing) :
    normBracket A (D.crossingChange c) = ((A⁻¹ : Rˣ) : R) * normBracket A (D.resolve c false) +
      (A : R) * normBracket A (D.resolve c true) :=
  D.sum_state_crossingChange (A : R) ((A⁻¹ : Rˣ) : R)
    (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (k - 1)) c

/-- The normalised state sums of four diagrams that differ at one crossing as the two crossings
and the two smoothings satisfy Kauffman's relation with `z = A + A⁻¹`. -/
theorem normBracket_add_of_isKauffmanQuadruple (A : Rˣ) {Dp Dm D0 Dinf : PD}
    (h : PD.IsKauffmanQuadruple Dp Dm D0 Dinf) :
    normBracket A Dp + normBracket A Dm =
      ((A : R) + ((A⁻¹ : Rˣ) : R)) * (normBracket A D0 + normBracket A Dinf) := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h
  rw [normBracket_resolve A Dp c, normBracket_crossingChange A Dp c]
  ring

/-- The normalised state sums of four diagrams that differ at one crossing as the two crossings
and the two smoothings satisfy the relation of the Dubrovnik polynomial with `z = A - A⁻¹`. -/
theorem normBracket_sub_of_isKauffmanQuadruple (A : Rˣ) {Dp Dm D0 Dinf : PD}
    (h : PD.IsKauffmanQuadruple Dp Dm D0 Dinf) :
    normBracket A Dp - normBracket A Dm =
      ((A : R) - ((A⁻¹ : Rˣ) : R)) * (normBracket A D0 - normBracket A Dinf) := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h
  rw [normBracket_resolve A Dp c, normBracket_crossingChange A Dp c]
  ring

/-- **The Jones state sum from the normalised bracket.**  Let `A` be a unit of a commutative
ring.  The Jones state sum of an oriented diagram at `A⁻¹ ^ 2` is `(-A ^ 3) ^ (-w)` times the
normalised Kauffman state sum at `A`, where `w` is the writhe of the diagram. -/
theorem jonesAt_eq_zpow_mul_normBracket (A : Rˣ) (D : PD) (o : D.Orientation) :
    jonesAt (A⁻¹ ^ 2) D o = (((-A ^ 3) ^ (-D.writhe o) : Rˣ) : R) * normBracket A D := by
  unfold jonesAt normBracket
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card with hp
  set m := (Finset.univ.filter fun c => D.sign o c = -1).card with hm
  have hn : p + m = D.numCrossings := card_pos_add_card_neg D o
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hx1 : (((A⁻¹ ^ 2 : Rˣ)) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by simp
  have hx2 : ((((A⁻¹ ^ 2)⁻¹ : Rˣ)) : R) = (A : R) ^ 2 := by simp
  have hg : (((-A ^ 3) ^ (-D.writhe o) : Rˣ) : R) =
      (-(A : R) ^ 3) ^ m * (-((A⁻¹ : Rˣ) : R) ^ 3) ^ p := by
    have hw : -D.writhe o = (m : ℤ) - (p : ℤ) := by rw [writhe_eq_sub]; ring
    have hinv : (-A ^ 3 : Rˣ)⁻¹ = -A⁻¹ ^ 3 := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_mul_eq_one]
      ext
      simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one]
      calc -((A⁻¹ : Rˣ) : R) ^ 3 * -(A : R) ^ 3 = ((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 3 := by ring
        _ = 1 := by rw [hab, one_pow]
    rw [hw, zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, hinv]
    simp
  have hN : (-1 : R) ^ D.numCrossings = (-1) ^ (p + m) := by rw [hn]
  rw [hg, hx1, hx2, Finset.mul_sum, Finset.mul_sum, hN]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = p + m :=
    (card_false_add_card_true D s).trans hn.symm
  generalize D.numCircles s - 1 = k
  generalize (Finset.univ.filter fun c => s c = false).card = a at hs ⊢
  generalize (Finset.univ.filter fun c => s c = true).card = b at hs ⊢
  generalize (A : R) = u at hab ⊢
  generalize ((A⁻¹ : Rˣ) : R) = v at hab ⊢
  have e1 : ∀ j : ℕ, (u * v) ^ j = 1 := fun j => by rw [hab, one_pow]
  have hv : v ^ (2 * p + 2 * b + a) = v ^ (3 * p + b + m) := by
    congr 1
    omega
  calc (-1) ^ (p + m) * (v ^ 2) ^ p * (u ^ 2) ^ (2 * m) * ((v ^ 2) ^ b * (-v ^ 2 - u ^ 2) ^ k)
      = (-1) ^ (p + m) * (v ^ 2) ^ p * (u ^ 2) ^ (2 * m) *
          ((v ^ 2) ^ b * (-v ^ 2 - u ^ 2) ^ k) * (u * v) ^ a := by rw [e1, mul_one]
    _ = (-u ^ 2 - v ^ 2) ^ k * (-1) ^ (p + m) * u ^ (4 * m + a) * v ^ (2 * p + 2 * b + a) := by
      ring
    _ = (-u ^ 2 - v ^ 2) ^ k * (-1) ^ (p + m) * u ^ (4 * m + a) * v ^ (3 * p + b + m) := by
      rw [hv]
    _ = (-u ^ 3) ^ m * (-v ^ 3) ^ p * (u ^ a * v ^ b * (-u ^ 2 - v ^ 2) ^ k) * (u * v) ^ m := by
      ring
    _ = (-u ^ 3) ^ m * (-v ^ 3) ^ p * (u ^ a * v ^ b * (-u ^ 2 - v ^ 2) ^ k) := by
      rw [e1, mul_one]

end LinkPoly
