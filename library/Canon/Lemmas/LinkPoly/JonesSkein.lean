/-
The Jones polynomial: skein relation, mirror image, additional components without crossings.
-/
import Canon.Diagram.Resolve
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.JonesBridge

/-!
# The Jones polynomial: skein relation, mirror image, additional circles

Three relations between the Jones polynomials of oriented diagrams, none of which needs
planarity.  The variable of the Laurent polynomials stands for `t ^ (1 / 2)`.

* For a skein triple `(L₊, L₋, L₀)` of oriented diagrams,
  `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`.
* Changing every crossing of an oriented diagram replaces `V(t)` by `V(t⁻¹)`.  The mirror image
  has the arcs of the diagram, so an orientation of the mirror image can have the same directions
  as an orientation of the diagram; the statements are about such pairs.
* A component without crossings, disjoint from the rest of a nonempty diagram, multiplies the
  Jones polynomial by `-t ^ (1 / 2) - t ^ (-1 / 2)`.

## Main results

* `LinkPoly.jonesAt_skein`: the skein relation for the Jones state sum at a unit `x` of a
  commutative ring, `x` standing for `t ^ (1 / 2)`.
* `LinkPoly.jonesAt_skein_units`: the same with the coefficients `x⁻¹ ^ 2` and its inverse read
  from one unit of the ring.
* `LinkPoly.jones_skein`: the skein relation for the Jones polynomial.
* `LinkPoly.map_jonesAt`: a ring homomorphism carries the Jones state sum to the Jones state sum.
* `LinkPoly.invert_jones`: the Jones polynomial with its variable inverted.
* `LinkPoly.jonesAt_mirror`, `LinkPoly.jones_mirror`: the Jones polynomial of the mirror image.
* `LinkPoly.jonesAt_loops_add`, `LinkPoly.jones_loops_add`, `LinkPoly.jones_addLoop`: additional
  components without crossings.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-! ### Skein relation -/

/-- **The skein relation of the Jones state sum** at a unit `x` of a commutative ring: for a
skein triple `(L₊, L₋, L₀)`, `x⁻¹ ^ 2 * V(L₊) - x ^ 2 * V(L₋) = (x - x⁻¹) * V(L₀)`. -/
theorem jonesAt_skein (x : Rˣ) {P M Z : Σ D : PD, D.Orientation} (h : PD.IsSkeinTriple P M Z) :
    ((x⁻¹ : Rˣ) : R) ^ 2 * jonesAt x P.1 P.2 - (x : R) ^ 2 * jonesAt x M.1 M.2 =
      ((x : R) - ((x⁻¹ : Rˣ) : R)) * jonesAt x Z.1 Z.2 :=
  jonesSum_skein x h

/-- The skein relation of the Jones state sum at a unit `x`, with the two coefficients written
as the unit `a = x⁻¹ ^ 2` and its inverse: `a * V(L₊) - a⁻¹ * V(L₋) = (x - x⁻¹) * V(L₀)`. -/
theorem jonesAt_skein_units (x : Rˣ) {P M Z : Σ D : PD, D.Orientation}
    (h : PD.IsSkeinTriple P M Z) :
    ((x⁻¹ ^ 2 : Rˣ) : R) * jonesAt x P.1 P.2 - (((x⁻¹ ^ 2)⁻¹ : Rˣ) : R) * jonesAt x M.1 M.2 =
      ((x : R) - ((x⁻¹ : Rˣ) : R)) * jonesAt x Z.1 Z.2 := by
  have h1 : ((x⁻¹ ^ 2 : Rˣ) : R) = ((x⁻¹ : Rˣ) : R) ^ 2 := Units.val_pow_eq_pow_val _ _
  have h2 : (((x⁻¹ ^ 2)⁻¹ : Rˣ) : R) = (x : R) ^ 2 := by
    rw [inv_pow, inv_inv]
    exact Units.val_pow_eq_pow_val _ _
  rw [h1, h2]
  exact jonesAt_skein x h

/-- **The skein relation of the Jones polynomial.**  For a skein triple `(L₊, L₋, L₀)` of
oriented diagrams, `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`; the variable of
the Laurent polynomials stands for `t ^ (1 / 2)`. -/
theorem jones_skein {P M Z : Σ D : PD, D.Orientation} (h : PD.IsSkeinTriple P M Z) :
    T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 Z.2 := by
  have h' := jonesAt_skein (isUnit_T (R := ℤ) 1).unit h
  rw [IsUnit.unit_spec, inv_unit_T, T_pow, T_pow] at h'
  exact h'

/-! ### Mirror image -/

/-- A ring homomorphism carries the Jones state sum at a unit `x` to the Jones state sum at the
image of `x`. -/
theorem map_jonesAt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Rˣ) (D : PD)
    (o : D.Orientation) : f (jonesAt x D o) = jonesAt (Units.map (f : R →* S) x) D o :=
  map_jonesSum f x D o

/-- The Jones polynomial with its variable inverted is the Jones state sum at the inverse of the
variable. -/
theorem invert_jones (D : PD) (o : D.Orientation) :
    invert (jones D o) = jonesAt (isUnit_T 1).unit⁻¹ D o := by
  unfold jones
  rw [← map_invert_unit_T]
  exact map_jonesAt ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) _ D o

/-- The Jones state sum of the mirror image at a unit `x`, for an orientation with the same
directions as an orientation `o` of the diagram, is the Jones state sum of the diagram at `x⁻¹`
for `o`. -/
theorem jonesAt_mirror {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (o : D.Orientation)
    (o' : D.mirror.Orientation) (h : o'.out = o.out) :
    jonesAt x D.mirror o' = jonesAt x⁻¹ D o :=
  StateSum.sum_jones_compl x (D.sign o) (D.mirror.sign o') D.numCircles D.mirror.numCircles
    (D.sign_eq_one_or o) (D.mirror_sign o o' h) D.mirror_numCircles

/-- The Jones polynomial of the mirror image, for an orientation with the same directions as an
orientation `o` of the diagram, is the Jones polynomial of the diagram for `o` with `t ^ (1 / 2)`
replaced by `t ^ (-1 / 2)`. -/
theorem jones_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) : jones D.mirror o' = invert (jones D o) := by
  rw [invert_jones]
  exact jonesAt_mirror _ D o o' h

/-! ### Additional components without crossings -/

/-- Adding `k` components without crossings to a diagram that has a crossing or a loop multiplies
its Jones state sum at `x` by `(-x - x⁻¹) ^ k`, for orientations with the same directions at the
crossings. -/
theorem jonesAt_loops_add (x : Rˣ) (D : PD) (k : ℕ) (o : D.Orientation)
    (o' : PD.Orientation { D with loops := D.loops + k }) (ho : o'.out = o.out)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    jonesAt x { D with loops := D.loops + k } o' =
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ k * jonesAt x D o :=
  StateSum.sum_jones_add_const x (D.sign o) (PD.sign { D with loops := D.loops + k } o')
    D.numCircles (PD.numCircles { D with loops := D.loops + k }) k
    (fun c => by
      show (if ((o'.out (c, 0) == o'.out (c, 1)) != D.oddOver c) = true then (1 : ℤ) else -1) = _
      rw [ho]
      rfl)
    (D.numCircles_loops_add k) (one_le_numCircles D h)

/-- Adding `k` components without crossings to a diagram that has a crossing or a loop multiplies
its Jones polynomial by `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ k`. -/
theorem jones_loops_add (D : PD) (k : ℕ) (o : D.Orientation)
    (o' : PD.Orientation { D with loops := D.loops + k }) (ho : o'.out = o.out)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    jones { D with loops := D.loops + k } o' = (-T 1 - T (-1)) ^ k * jones D o := by
  have h' := jonesAt_loops_add (isUnit_T (R := ℤ) 1).unit D k o o' ho h
  rwa [IsUnit.unit_spec, inv_unit_T] at h'

/-- One more circle without crossings, disjoint from a diagram that has a crossing or a loop,
multiplies the Jones polynomial by `-t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem jones_addLoop (D : PD) (o : D.Orientation) (o' : D.addLoop.Orientation)
    (ho : o'.out = o.out) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    jones D.addLoop o' = (-T 1 - T (-1)) * jones D o := by
  have h' := jones_loops_add D 1 o o' ho h
  rwa [pow_one] at h'

end LinkPoly
