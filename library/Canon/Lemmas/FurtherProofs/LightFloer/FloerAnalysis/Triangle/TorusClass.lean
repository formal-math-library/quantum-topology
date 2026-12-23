/-
Lemmas of `TorusClass`, with lighter imports.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# The class of the triangle on the torus

The lemmas of `FloerAnalysis.Triangle.TorusClass` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.TorusTriangle.eq_of_proj_eq'`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Complex Metric Set Filter

open HeegaardFloer HeegaardFloer.AngleTorus

namespace FloerAnalysis

namespace TorusTriangle

/-- A point of the plane with coordinates in `[-π, π]` is the only one of them over its image,
up to the two sides of the square. -/
theorem eq_of_proj_eq' {a b : ℂ} (hre : |a.re - b.re| < 2 * π) (him : |a.im - b.im| < 2 * π)
    (h : proj a = proj b) : a = b := by
  have key : ∀ s t : ℝ, |s - t| < 2 * π → Circle.exp s = Circle.exp t → s = t := by
    intro s t hst he
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    obtain ⟨h1, h2⟩ := abs_lt.1 hst
    have hπ := Real.pi_pos
    have hn1 : (n : ℝ) < 1 := by nlinarith
    have hn2 : -1 < (n : ℝ) := by nlinarith
    have hn0 : n = 0 := by
      have i1 : n < 1 := by exact_mod_cast hn1
      have i2 : -1 < n := by exact_mod_cast hn2
      omega
    simp [hn0] at hn
    exact hn
  exact Complex.ext (key _ _ hre (congrArg Prod.fst h)) (key _ _ him (congrArg Prod.snd h))

end TorusTriangle

end FloerAnalysis
