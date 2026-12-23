/-
Lemmas of `TorusTripleCurves`, with lighter imports.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# The sides of the circles of the straight triple on the torus

The lemmas of `FloerAnalysis.Triangle.TorusTripleCurves` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.TorusTriple.proj_add_eq'`
-/

noncomputable section

namespace FloerAnalysis.TorusTriple

open Set HeegaardFloer Filter

open scoped Manifold ContDiff Real Topology

/-- A translate of a point over a point of the torus lies over the translate of that point. -/
theorem proj_add_eq' {a a' : ℂ} (h : AngleTorus.proj a = AngleTorus.proj a') (w : ℂ) :
    AngleTorus.proj (a + w) = AngleTorus.proj (a' + w) := by
  have h1 : Circle.exp a.re = Circle.exp a'.re := congrArg Prod.fst h
  have h2 : Circle.exp a.im = Circle.exp a'.im := congrArg Prod.snd h
  show AngleTorus.mk _ _ = AngleTorus.mk _ _
  rw [Complex.add_re, Complex.add_im, Complex.add_re, Complex.add_im, Circle.exp_add,
    Circle.exp_add, Circle.exp_add, Circle.exp_add, h1, h2]

end FloerAnalysis.TorusTriple
