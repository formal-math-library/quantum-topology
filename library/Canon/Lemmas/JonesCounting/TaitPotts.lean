import Canon.Lemmas.JonesCounting.TaitColouring

/-!
# The Jones state sum as a free sum over the colourings of the dart numbers

For a code `D : Diagram.PD` the list functions of `Canon/Lemmas/JonesCounting/TaitTables.lean`
compute a checkerboard colouring `JonesCounting.checker D` of the darts and name the circles of
its state by numbers of darts (`JonesCounting.circleLabel D`).  With these names the Potts form
of the Jones state sum (`LinkPoly.pow_mul_jonesAt_eq_sum_colouring`) is a sum over all maps from
the `4 n` dart numbers to `q` colours, of a product over the crossings that only compares the
colours of two labels: the form in which the values at `δ ^ 2 = 2` and `δ ^ 2 = 3` are computed
as Gauss sums of the signed Laplacian of the checkerboard graph.

* `LinkPoly.pow_mul_jonesAt_eq_sum_fin`: the identity, for `δ ^ 2 = q` in any commutative ring.
-/

namespace LinkPoly

open Diagram JonesCounting

/-- **The Jones state sum as a free sum over colourings of the dart numbers.**  Let `x` be a
unit of a commutative ring with `δ ^ 2 = q` a natural number, `δ = -x - x⁻¹`, and `D` a code
with `n` crossings and at least one component, `v` the number of circles of the state `t` of its
computed checkerboard colouring.  Then `q ^ (4 n - v) * δ ^ (v + 1)` times the Jones state sum
at `x` is `(-1) ^ n * x ^ (p - 2 m) * δ ^ l * x ^ |t|` times the sum over all colourings
`y` of the `4 n` dart numbers by `q` colours of the product over the crossings `c` of `w c` when
the labels of the circles through the darts `0` and `2` of `c` have the same colour and of `1`
otherwise; `w c` is `-x⁻¹ ^ 2` where `t` has the `B`-smoothing and `-x ^ 2` elsewhere. -/
theorem pow_mul_jonesAt_eq_sum_fin {R : Type*} [CommRing R] (x : Rˣ) (q : ℕ)
    (hq : (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ 2 = (q : R)) (D : PD) (o : D.Orientation)
    (hD : 0 < D.numComponentsB) :
    (q : R) ^ (4 * D.numCrossings - numVerts (edgeTableOf D)) *
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (numVerts (edgeTableOf D) + 1) * jonesAt x D o =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ((-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ D.loops *
          ((x : R) ^ (Finset.univ.filter fun c => D.checkerState (checker D) c = true).card *
            ∑ y : Fin (4 * D.numCrossings) → Fin q, ∏ c : D.Crossing,
              if y (circleLabel D (c, 0)) = y (circleLabel D (c, 2)) then
                (if D.checkerState (checker D) c = true then -((x⁻¹ : Rˣ) : R) ^ 2
                  else -(x : R) ^ 2)
              else 1)) := by
  have hq' : (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ 2 = ((Fintype.card (Fin q) : ℕ) : R) := by
    rw [Fintype.card_fin, hq]
  have h := pow_mul_jonesAt_eq_sum_colouring D o hD (checker_rot_edge D) (checker_edge D) x
    (C := Fin q) hq' (V := Fin (4 * D.numCrossings)) (r := circleLabel D)
    (isCircleLabel_circleLabel D)
  rw [Fintype.card_fin, Fintype.card_fin, ← numVerts_eq] at h
  exact h

end LinkPoly
