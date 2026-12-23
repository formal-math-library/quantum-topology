/-
The place of the part outside the axis from a bound on the gathered marks.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusBridge
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusExact
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusPlace

/-!
# The part outside the axis of the designed grid of a word

If every component of the closed word runs through a cut position and the gathered marks of the
designed grid have homology of dimension one at most, the part outside the axis is exact exactly
outside one interval, and its Euler characteristic is `± T ^ s (1 - T⁻¹) ^ (size w - n)` for the
top `s` of the interval, the form in which `Grid.BraidGrid.two_mul_place_append` moves it.

## Main results

* `Grid.BraidGrid.exists_outer_exact`.
-/

open Module FloerLinks.Detection

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (e : Bool)
  (x₀ : Equiv.Perm (Fin (n + 1)))

include hn

/-- **Exact outside one interval**, the gathered marks having one class at most. -/
theorem exists_outer_exact
    (hcut : ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w (crossings w)).comp c = (diagram w (crossings w)).comp (colIdx w (.left k)))
    (T : SignAssignment (size w - n + 1))
    (hfin : Module.Finite ℚ (↥(LinearMap.ker ((weightedMatrix T
        (foldWeight (fusedCol w (n := n)) (fusedRow w)
          (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars ℚ)) ⧸
      (LinearMap.range ((weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
          (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars
            ℚ)).comap
        (LinearMap.ker ((weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
          (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars
            ℚ)).subtype))
    (hone : finrank ℚ (↥(LinearMap.ker ((weightedMatrix T
        (foldWeight (fusedCol w (n := n)) (fusedRow w)
          (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars ℚ)) ⧸
      (LinearMap.range ((weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
          (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars
            ℚ)).comap
        (LinearMap.ker ((weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
          (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars
            ℚ)).subtype) ≤ 1) :
    ∃ s₀ : ℤ,
      (∀ a, IsExactOn (weightedMatrix T
          (forbidWeight (axisOuterCells w hnm hn (crossings w)) (1 : _ × _ → ℚ)))
          {v | (axisDiagram w hnm (crossings w) e).totalAlexander
            ((axisSplit w hnm).lift x₀ v) = a} ↔
        a < s₀ - (size w - n : ℕ) ∨ s₀ < a) ∧
      ∃ u : ℤˣ, outerEuler w hnm e x₀ =
        (u : ℤ) • (LaurentPolynomial.T s₀ * (1 - LaurentPolynomial.T (-1)) ^ (size w - n)) :=
  exists_axisOuter_exact w hnm hn (crossings w) e x₀ hcut T _
    (weightedMatrix_foldWeight_markWeight_mul_self w (crossings w) hn hnm T)
    (map_constantCoeff_foldWeight_markWeight w (crossings w) hn hnm T) hone
    (outerEuler_ne_zero w hnm e hn x₀ hcut)

end Grid.BraidGrid
