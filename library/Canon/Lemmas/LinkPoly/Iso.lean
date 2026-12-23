/-
The Kauffman bracket under relabelling, mirror image and added components without crossings.
-/
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.LinkPoly.JonesBridge
import Mathlib.Tactic.Ring

/-!
# The Kauffman bracket: relabellings, mirror images, components without crossings

Two codes of a link diagram that differ by a relabelling (`Diagram.PD.Iso`) have the same Kauffman
bracket.  The bracket of the mirror image of a diagram is the bracket of the diagram with `A`
replaced by `A⁻¹`.  A simple closed curve without crossings added to a diagram multiplies its
bracket by `δ = -A ^ 2 - A ^ (-2)`.

## Main results

* `LinkPoly.bracketAt_eq_of_isIsoVia`, `LinkPoly.kauffmanBracket_eq_of_isIsoVia`,
  `LinkPoly.kauffmanBracket_eq_of_iso`: the bracket does not depend on the labelling.
* `LinkPoly.bracketAt_mirror`: `bracketAt A D.mirror = bracketAt A⁻¹ D`.
* `LinkPoly.kauffmanBracket_mirror`: `kauffmanBracket D.mirror = invert (kauffmanBracket D)`.
* `LinkPoly.bracketAt_loops_add`: `k` more components without crossings multiply the Kauffman
  state sum at `A` by `(-A ^ 2 - A⁻¹ ^ 2) ^ k`.
* `LinkPoly.kauffmanBracket_loops_add`: they multiply the Kauffman bracket by
  `(-T 2 - T (-2)) ^ k`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-! ### Relabellings -/

section Relabel

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The Kauffman state sum at a unit of a commutative ring is unchanged by relabelling. -/
theorem bracketAt_eq_of_isIsoVia {R : Type*} [CommRing R] (A : Rˣ) (h : D.IsIsoVia D' e r) :
    bracketAt A D = bracketAt A D' :=
  h.sum_state_eq fun a b c =>
    (A : R) ^ a * ((A⁻¹ : Rˣ) : R) ^ b * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ c

/-- The Kauffman bracket is unchanged by a relabelling. -/
theorem kauffmanBracket_eq_of_isIsoVia (h : D.IsIsoVia D' e r) :
    kauffmanBracket D = kauffmanBracket D' :=
  bracketAt_eq_of_isIsoVia _ h

/-- Two codes that differ by a relabelling have the same Kauffman bracket. -/
theorem kauffmanBracket_eq_of_iso (h : D.Iso D') : kauffmanBracket D = kauffmanBracket D' := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff D D').1 h
  exact kauffmanBracket_eq_of_isIsoVia h

end Relabel

/-! ### The mirror image -/

/-- The Kauffman state sum of the mirror image of a diagram at `A` is the state sum of the diagram
at `A⁻¹`. -/
theorem bracketAt_mirror {R : Type*} [CommRing R] (A : Rˣ) (D : PD) :
    bracketAt A D.mirror = bracketAt A⁻¹ D := by
  unfold bracketAt
  rw [inv_inv]
  refine (D.mirror_sum_state fun a b c =>
    (A : R) ^ a * ((A⁻¹ : Rˣ) : R) ^ b * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ c).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The automorphism `A ↦ A⁻¹` of the ring of Laurent polynomials carries the variable, as a unit,
to its inverse. -/
theorem map_invert_unit_T :
    Units.map ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T 1).unit =
      (isUnit_T 1).unit⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply Units.ext
  rw [Units.val_mul, Units.coe_map]
  change invert (T 1) * T 1 = 1
  rw [invert_T, ← T_add]
  rfl

/-- The Kauffman bracket of the mirror image of a diagram is the bracket of the diagram with `A`
replaced by `A⁻¹`. -/
theorem kauffmanBracket_mirror (D : PD) :
    kauffmanBracket D.mirror = invert (kauffmanBracket D) := by
  unfold kauffmanBracket
  rw [bracketAt_mirror, ← map_invert_unit_T]
  exact (map_bracketAt ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) _ D).symm

/-! ### Components without crossings -/

/-- Adding `k` components without crossings to a diagram multiplies its Kauffman state sum at `A`
by `(-A ^ 2 - A⁻¹ ^ 2) ^ k`. -/
theorem bracketAt_loops_add {R : Type*} [CommRing R] (A : Rˣ) (D : PD) (k : ℕ) :
    bracketAt A { D with loops := D.loops + k } =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k * bracketAt A D := by
  unfold bracketAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [D.numCircles_loops_add k s, pow_add]
  ring

/-- Adding `k` components without crossings to a diagram multiplies its Kauffman bracket by
`δ ^ k`, where `δ = -A ^ 2 - A ^ (-2)`. -/
theorem kauffmanBracket_loops_add (D : PD) (k : ℕ) :
    kauffmanBracket { D with loops := D.loops + k } = (-T 2 - T (-2)) ^ k * kauffmanBracket D := by
  unfold kauffmanBracket
  rw [bracketAt_loops_add, unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow]
  rfl

end LinkPoly
