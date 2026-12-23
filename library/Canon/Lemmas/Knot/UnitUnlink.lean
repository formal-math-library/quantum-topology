/-
A model of the trivial link made of unit circles.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.StandardCurves

/-!
# The trivial link made of unit circles

`Knot.unlink n` is the link of `ℝ³` whose components are the `n` unit circles of the plane `z = 0`
with centres `(3 i, 0, 0)`.  It is a model of the trivial link with `n` components: it is isotopic
to the standard trivial link `Knot.trivialLink n`, whose circles have diameter `1/2` and centres
`(i, 0, 0)` (`Knot.unlink_isotopic_trivialLink`).  Its first circle is the standard plane circle of
the unknot, and the explicit discs, bands and diagrams of the library are built on this model.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A model of the trivial link with `n` components (`n ≥ 0`) made of unit circles: the `n` unit
circles of the plane `z = 0` with centres `(3 i, 0, 0)`; the `i`-th component is
`t ↦ (3 i + cos t, sin t, 0)`.  It is isotopic to the standard trivial link `Knot.trivialLink n`
(`Knot.unlink_isotopic_trivialLink`), and its first component is the plane circle of the standard
unknot. -/
def unlink (n : ℕ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (fun i => unlinkCurve i) (fun i => contDiff_unlinkCurve i)
    (fun i => periodic_unlinkCurve i) (fun i => deriv_unlinkCurve_ne_zero i)
    (fun _ _ _ _ h => ⟨Fin.ext (unlinkCurve_injective h).1, (unlinkCurve_injective h).2⟩)

end Knot
