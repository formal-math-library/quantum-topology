/-
Straight-line isotopies of parametrized links in a normed space.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straight-line isotopies of links

If every convex combination `(1 - a) • L + a • L'`, `0 ≤ a ≤ 1`, of two parametrized links in a
real normed space is again a parametrized link, then the two links are isotopic: the family of
these combinations, run through by a smooth clamp of the parameter, is an isotopy.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A jointly smooth map of two real variables with values in a normed space is smooth as a map of
manifolds from the product of two copies of the real line. -/
theorem contMDiff_prod_of_contDiff {g : ℝ × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ g := by
  have h := hg.contMDiff
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

/-- The velocity of a convex combination of two components of links in a normed space. -/
theorem deriv_segment (L L' : Link 𝓘(ℝ, F) F n) (a : ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun t => (1 - a) • L i t + a • L' i t) t =
      (1 - a) • deriv (L i) t + a • deriv (L' i) t := by
  have h1 : DifferentiableAt ℝ (L i) t := (L.contDiff i).differentiable (by simp) t
  have h2 : DifferentiableAt ℝ (L' i) t := (L'.contDiff i).differentiable (by simp) t
  exact ((h1.hasDerivAt.const_smul (1 - a)).add (h2.hasDerivAt.const_smul a)).deriv

/-- **Straight-line isotopy.**  Two parametrized links `L`, `L'` in a real normed space are
isotopic as soon as every convex combination `(1 - a) • L + a • L'` with `0 ≤ a ≤ 1` is a
parametrized link: its velocity vanishes nowhere, and it takes the same value at two parameters
only if they are the same point of the same circle. -/
theorem isotopic_of_segment (L L' : Link 𝓘(ℝ, F) F n)
    (hderiv : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      (1 - a) • deriv (L i) t + a • deriv (L' i) t ≠ 0)
    (hinj : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • L i s + a • L' i s = (1 - a) • L j t + a • L' j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    L.IsotopicB L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => ofContDiff
    (fun i t => (1 - Real.smoothTransition u) • L i t + Real.smoothTransition u • L' i t)
    (fun i => ((L.contDiff i).const_smul _).add ((L'.contDiff i).const_smul _))
    (fun i t => by
      show (1 - Real.smoothTransition u) • L i (t + 2 * Real.pi) +
        Real.smoothTransition u • L' i (t + 2 * Real.pi) = _
      rw [L.periodic i t, L'.periodic i t])
    (fun i t => by
      rw [deriv_segment]
      exact hderiv _ (hφ u) i t)
    (fun i j s t h => hinj _ (hφ u) i j s t h), ?_, ?_, ?_⟩
  · intro i
    apply contMDiff_prod_of_contDiff
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have hL' : ContDiff ℝ ∞ fun p : ℝ × ℝ => L' i p.2 := (L'.contDiff i).comp contDiff_snd
    exact ((contDiff_const.sub hu).smul hL).add (hu.smul hL')
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]

end Link

end Knot
