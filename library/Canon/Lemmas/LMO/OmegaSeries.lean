/-
The series `Ω` of Le, Murakami and Ohtsuki: its terms, and framed knots in Morse position.
-/
import Canon.LMO.Universal
import Canon.Lemmas.LMO.FramedKnot
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The series `Ω` computed from a surgery presentation

The series `Ω(M)` of a closed oriented 3-manifold `M` is computed from a Morse framed link on
which surgery gives `M`. This file holds the first facts on it: the terms of the series are read
on the elements `Ω_n` of the link, and isotopic Morse framed knots with the same framing give the
same series.

## Main results

* `LMO.component_omegaSeries`: the terms of the series.
* `LMO.omegaSeries_knot_eq_of_isotopic`: isotopic Morse framed knots with the same framing give
  the same series.
-/

open scoped Manifold

noncomputable section

namespace LMO

open Jacobi

variable {k : ℕ}

/-- The terms of the series `Ω(M)` computed from a Morse framed link `L` on which surgery gives
`M`: the empty graph in degree zero, and the part of degree `n` of `Ω_n(L)` in degree `n ≥ 1`. -/
theorem component_omegaSeries (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) (n : ℕ) :
    GradedCompletion.component (Space.degreePart ℂ) n (omegaSeries M L hL hM) =
      if n = 0 then 1 else omegaSeries.topPart ℂ n (omega n L) :=
  PowerSeries.coeff_mk n fun n => if n = 0 then 1 else omegaSeries.topPart ℂ n (omega n L)

/-- Isotopic Morse framed knots with the same framing give the same series `Ω`. -/
theorem omegaSeries_knot_eq_of_isotopic {M M' : BordismB.ClosedOrientedManifold 3}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.toLink.IsMorse) (hL' : L'.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation)
    (h : L.toLink.IsotopicB L'.toLink) (hf : L'.framing = L.framing) :
    omegaSeries M L hL hM = omegaSeries M' L' hL' hM' := by
  apply GradedCompletion.ext
  intro d
  rw [component_omegaSeries, component_omegaSeries, omega_knot_eq_of_isotopic d hL hL' h hf]

end LMO

end
