/-
The recursive relations of the Kauffman bracket.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.LinkPoly.NormalisedBracket
import Canon.Lemmas.LinkPoly.SkeinStateSum

/-!
# The recursive relations of the Kauffman bracket

`LinkPoly.kauffmanBracket` is given as a sum over states.  It is the one function on link diagrams
that satisfies the three recursive relations from which the bracket is usually defined: the
relation at a crossing, the relation for a further circle and the value on the empty diagram.

* `LinkPoly.kauffmanBracket_eq_of_resolve`, `LinkPoly.kauffmanBracket_of_addLoop` and
  `LinkPoly.kauffmanBracket_of_loops_eq_zero`: the three relations.
* `LinkPoly.eq_kauffmanBracket_iff`: a function on diagrams satisfies the three relations exactly
  when it is the Kauffman bracket.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The inverse of the variable of the ring of Laurent polynomials, as a unit. -/
theorem val_inv_unit_T :
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [IsUnit.unit_spec, ← T_add]
  simp

/-- The value of a circle as a Laurent polynomial. -/
theorem circle_unit_T :
    -(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 = -T 2 - T (-2) := by
  rw [val_inv_unit_T, IsUnit.unit_spec, T_pow, T_pow]
  norm_num

/-- **The relation at a crossing.**  The bracket of a diagram is `A` times the bracket of the
diagram with a crossing replaced by its `A`-smoothing plus `A⁻¹` times the bracket of the diagram
with the crossing replaced by its `B`-smoothing. -/
theorem kauffmanBracket_eq_of_resolve (D : PD) (c : D.Crossing) :
    kauffmanBracket D = T 1 * kauffmanBracket (D.resolve c false) +
      T (-1) * kauffmanBracket (D.resolve c true) := by
  have h := StateSum.sum_bracket_expand (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])
    (fun k => (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^ k)
    (PD.skip_injective c) (PD.skip_ne c)
    (fun i hi => ⟨PD.unskip c i hi, PD.skip_unskip c i hi⟩) D.numCircles
    (D.resolve c false).numCircles (D.resolve c true).numCircles
    (fun s hs => (PD.numCircles_resolve_of_eq D c _ s hs).symm)
    (fun s hs => (PD.numCircles_resolve_of_eq D c _ s hs).symm)
  rw [val_inv_unit_T, IsUnit.unit_spec] at h
  unfold kauffmanBracket bracketAt
  rw [val_inv_unit_T, IsUnit.unit_spec]
  exact h

/-- **The relation for a further circle**: it multiplies the bracket by `-A ^ 2 - A ^ (-2)`. -/
theorem kauffmanBracket_of_addLoop (D : PD) :
    kauffmanBracket D.addLoop = (-T 2 - T (-2)) * kauffmanBracket D := by
  have hc (s : D.State) : PD.numCircles D.addLoop s = D.numCircles s + 1 :=
    (Nat.add_assoc _ _ _).symm
  unfold kauffmanBracket bracketAt
  rw [circle_unit_T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hc s, pow_succ', mul_left_comm]
  rfl

/-- **The value on the empty diagram**: a diagram without crossings and circles has the bracket
`1`. -/
theorem kauffmanBracket_of_loops_eq_zero (D : PD) (h : D.numCrossings = 0) (h' : D.loops = 0) :
    kauffmanBracket D = 1 := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  have : Unique D.State := Pi.uniqueOfIsEmpty _
  unfold kauffmanBracket bracketAt
  rw [Fintype.sum_unique, numCircles_of_numCrossings_eq_zero D h, h']
  simp

/-- **The Kauffman bracket is the function on link diagrams that its recursive relations define.**
A function `F` on diagrams satisfies `F D = A * F D_A + A⁻¹ * F D_B` at every crossing of every
diagram, is multiplied by `-A ^ 2 - A ^ (-2)` by a further circle and has the value `1` on the empty
diagram exactly when it is the Kauffman bracket. -/
theorem eq_kauffmanBracket_iff (F : PD → ℤ[T;T⁻¹]) :
    F = kauffmanBracket ↔
      (∀ (D : PD) (c : D.Crossing),
        F D = T 1 * F (D.resolve c false) + T (-1) * F (D.resolve c true)) ∧
      (∀ D : PD, F D.addLoop = (-T 2 - T (-2)) * F D) ∧
      ∀ D : PD, D.numCrossings = 0 → D.loops = 0 → F D = 1 := by
  constructor
  · rintro rfl
    exact ⟨kauffmanBracket_eq_of_resolve, kauffmanBracket_of_addLoop,
      kauffmanBracket_of_loops_eq_zero⟩
  · rintro ⟨hs, hl, he⟩
    have h0 (k : ℕ) : ∀ D : PD, D.numCrossings = 0 → D.loops = k → F D = kauffmanBracket D := by
      induction k with
      | zero => exact fun D h h' => (he D h h').trans (kauffmanBracket_of_loops_eq_zero D h h').symm
      | succ k ih =>
        intro D h h'
        have hD : D = PD.addLoop { D with loops := k } := by
          obtain ⟨n, e, h1, h2, io, h3, l⟩ := D
          subst h'
          rfl
        rw [hD, hl, kauffmanBracket_of_addLoop, ih { D with loops := k } h rfl]
    funext D
    induction hn : D.numCrossings generalizing D with
    | zero => exact h0 D.loops D hn rfl
    | succ n ih =>
      have c : D.Crossing := ⟨0, by omega⟩
      have hr (b : Bool) : (D.resolve c b).numCrossings = n := by
        rw [PD.numCrossings_resolve, hn, Nat.add_sub_cancel]
      rw [hs D c, kauffmanBracket_eq_of_resolve D c, ih _ (hr false), ih _ (hr true)]

end LinkPoly
