/-
Isotopies of links in a normed space from smooth families of curves.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies from families of curves

A link in a real normed space is given by smooth periodic curves.  This file produces isotopies
between such links from a family of curves that is only known to consist of links for parameters
in the unit interval.  The special case of the segment between two links is
`Knot.Link.isotopic_of_segment` in `Canon.Lemmas.Knot.SegmentIsotopy`.

## Main results

* `Knot.Link.isotopic_of_curveFamily`: a jointly smooth family of curves whose members over
  `[0, 1]` are links gives an isotopy between its members at `0` and at `1`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A map from the plane of the two parameters to a normed space is smooth for the product
manifold structure exactly when it is smooth in the usual sense. -/
theorem contMDiff_prod_iff_contDiff {f : ℝ × ℝ → F} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff

/-- A jointly smooth family `Γ u` of closed curves whose members for `u` in `[0, 1]` are links
(periodic, with nowhere vanishing velocity, injective modulo the period and with disjoint
components) gives an isotopy from the link at `u = 0` to the link at `u = 1`.  Nothing is asked of
the curves outside `[0, 1]`: the family is run through by a smooth monotone function with values
in `[0, 1]`. -/
theorem isotopic_of_curveFamily (L L' : Link 𝓘(ℝ, F) F n) (Γ : ℝ → Fin n → ℝ → F)
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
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
  refine ⟨fun u => ofContDiff (Γ (Real.smoothTransition u)) (hcurve u) (hper _ (hφ u))
    (hderiv _ (hφ u)) (hinj _ (hφ u)), ?_, ?_, ?_⟩
  · intro i
    exact contMDiff_prod_iff_contDiff.2 (hjoint i)
  · ext i t
    simp [Real.smoothTransition.zero, h0]
  · ext i t
    simp [Real.smoothTransition.one, h1]

end Link

end Knot
