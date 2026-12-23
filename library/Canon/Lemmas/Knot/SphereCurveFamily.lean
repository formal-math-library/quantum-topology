/-
Isotopies of links in the 3-sphere from smooth families of curves in four-space.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies in the 3-sphere from families of curves

A link in the 3-sphere is conveniently written through curves in `ℝ⁴` that stay on the unit sphere
(`Knot.Link.ofSphereCurve`).  This file produces isotopies between such links from a jointly smooth
family of curves in `ℝ⁴` whose members over the unit interval are links on the sphere.  It is the
counterpart, for the 3-sphere, of `Knot.Link.isotopic_of_curveFamily`.

## Main results

* `Knot.Link.isotopic_of_sphereCurveFamily`: a jointly smooth family of curves on the unit sphere
  of `ℝ⁴` whose members for parameters in `[0, 1]` are links gives an isotopy between the links at
  `0` and at `1`.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- A jointly smooth family `Γ u` of closed curves in `ℝ⁴` whose members for `u` in `[0, 1]` lie on
the unit sphere and are links there (periodic, with nowhere vanishing velocity, injective modulo
the period and with disjoint components) gives an isotopy, in the 3-sphere, from the link at
`u = 0` to the link at `u = 1`.  Nothing is asked of the curves for `u` outside `[0, 1]`: the
family is run through by a smooth monotone function with values in `[0, 1]`. -/
theorem isotopic_of_sphereCurveFamily
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 4))
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hmem : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, Γ u i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi))
    (hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h0 : ∀ i t, Γ 0 i t = L i t) (h1 : ∀ i t, Γ 1 i t = L' i t) : L.IsotopicB L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ (Real.smoothTransition p.1) i p.2 := by
    intro i
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hΓ i).comp h
  have hcurve : ∀ u i, ContDiff ℝ ∞ (Γ (Real.smoothTransition u) i) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact (hjoint i).comp h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun u => ofSphereCurve (Γ (Real.smoothTransition u)) (hcurve u) (hmem _ (hφ u))
    (hper _ (hφ u)) (hderiv _ (hφ u)) (hinj _ (hφ u)), ?_, ?_, ?_⟩
  · intro i
    exact Manifold.contMDiff_sphere_prod_of_contDiff (hjoint i)
      (fun p => hmem _ (hφ p.1) i p.2)
  · refine Link.ext fun i t => Subtype.ext ?_
    simp [Real.smoothTransition.zero, h0]
  · refine Link.ext fun i t => Subtype.ext ?_
    simp [Real.smoothTransition.one, h1]

end Link

end Knot
