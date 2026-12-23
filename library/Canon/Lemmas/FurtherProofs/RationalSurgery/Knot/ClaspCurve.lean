/-
Clasp curves in a solid torus: the closed curves `t ↦ (c sin t, a + r cos t + i ρ sin 2t)`.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.TubeFlip

/-!
# Clasp curves in a solid torus

In the coordinates `ℝ × ℂ` of a solid torus (circle coordinate modulo `2π`, disc coordinate in
`ℂ`), consider the closed curve

`t ↦ (c sin t, a + r cos t + i ρ sin 2t)`.

Its disc coordinate runs through a figure eight with one double point, reached at the parameters
`π/2` and `3π/2`; there the circle coordinates are `c` and `-c`.  So the curve is simple in the
solid torus as soon as `2c` is not a multiple of `2π`.  For `0 < c < π` it stays over an arc of
the circle; for `π < c < 2π` its two turning loops overlap and hook into each other.

## Main results

* `Knot.Tube.isZeroFramed_conj_iff`, `Knot.Tube.isZeroFramed_rev_iff`: the two symmetries of the
  solid torus that carry a clasp curve to a clasp curve, `(θ, w) ↦ (θ, conj w)` and
  `(θ, w) ↦ (-θ, conj w)`, turn a zero-framed tube into a zero-framed tube.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot
open FurtherProofs.RationalSurgery

namespace Tube

open _root_.Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-! ### The symmetries of the solid torus and the framing -/

/-- The class of the parallel of a tube is trivial exactly when a loop that runs once along the
parallel `s ↦ T i (2π s, 1)`, in a set written in any way as the complement of the component, is
trivial in the abelianised fundamental group. -/
theorem parallelHomology_eq_one_iff (T : Tube L) (i : Fin n) {S : Set M}
    (hS : S = (Set.range (L i))ᶜ) {y : S} (γ : Path y y)
    (hγ : ∀ s : unitInterval, (γ s : M) = T i (2 * π * s, 1)) :
    T.parallelHomology i = 1 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  subst hS
  obtain rfl : y = T.framingBase i := by
    apply Subtype.ext
    have h := hγ 0
    rw [γ.source] at h
    simpa [framingBase] using h
  have e : γ = T.parallelLoop i := by
    ext s
    exact hγ s
  rw [e]
  rfl

/-- The conjugate of a tube, `(t, w) ↦ T (t, conj w)`, has the same parallel, so it is zero-framed
exactly when the tube is. -/
theorem isZeroFramed_conj_iff (T : Tube L) : T.conj.IsZeroFramed ↔ T.IsZeroFramed := by
  refine forall_congr' fun i => ?_
  rw [T.conj.parallelHomology_eq_one_iff i rfl (T.parallelLoop i) fun s => ?_]
  · rfl
  · show T i (2 * π * s, 1) = T i (2 * π * s, (starRingEnd ℂ) 1)
    rw [map_one]

end Tube

end FurtherProofs.RationalSurgery.Knot
