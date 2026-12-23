import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Setup
import Canon.Skein.RogerYang

/-!
# The links of the puncture-skein relation

The puncture-skein relation is between a link with two consecutive ends at a puncture and its two
resolutions, which differ from it only in a ball around the puncture.
`Skein.RogerYang.IsPunctureTriple` says that there is such a ball, and
`Skein.RogerYang.Quantum.IsBallTriple` that a given ball is one.

## Main result

* `Published.Links.PunctureTriple.isPunctureTriple_iff`: the first holds when the second does for
  some ball.
-/

open scoped Manifold ContDiff

namespace Published.Links.PunctureTriple

open Skein.RogerYang Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- **The links of the puncture-skein relation agree**: three links are a
`Skein.RogerYang.IsPunctureTriple` at the puncture `v` exactly when they are a
`Skein.RogerYang.Quantum.IsBallTriple` at `v` for some ball `φ`. -/
theorem isPunctureTriple_iff (o : Manifold.Orientation (𝓡 2) Sbar) (v : Sbar)
    (Lp Ll Lr : Link V) :
    IsPunctureTriple o v Lp Ll Lr ↔ ∃ φ, IsBallTriple o v φ Lp Ll Lr :=
  Iff.rfl

end Published.Links.PunctureTriple
