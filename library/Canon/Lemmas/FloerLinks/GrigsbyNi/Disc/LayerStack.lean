/-
A stack of discs crossed by lines, with squares in each layer.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.DiscFlatten

/-!
# Stacks of layers

Discs of the infinite cylinder, horizontal near the side at increasing heights, are crossed once
by each of finitely many lines; in each layer every line is joined to the side by a square of arcs
from disc to disc off the lines.

## Main definitions

* `FloerLinks.GrigsbyNi.IsLayerSquare`: a square from the side to a line inside a layer.
* `FloerLinks.GrigsbyNi.IsLayerStack`: the stack.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

variable {ι : Type*}

/-- A square of arcs from the disc `D₀` to the disc `D₁` within the layer between them, from a
rising path on the side to the segment of the line `γ i`, off all lines before it gets there. -/
structure IsLayerSquare (γ : ι → ℝ → ℂ × ℝ) (D₀ D₁ : ℂ → ℂ × ℝ) (i : ι) (E : ℝ → ℝ → ℂ × ℝ) :
    Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2
  deriv_ne_zero : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, deriv (E s) t ≠ 0
  injOn : ∀ s ∈ Ioc (0 : ℝ) 1, InjOn (E s) (Icc 0 1)
  start : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1,
    E s 0 = D₀ z ∧ deriv (E s) 0 ∉ range (fderiv ℝ D₀ z)
  finish : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1,
    E s 1 = D₁ z ∧ deriv (E s) 1 ∉ range (fderiv ℝ D₁ z)
  interior : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    ‖(E s t).1‖ < 1 ∧ E s t ∉ D₀ '' ball 0 1 ∧ E s t ∉ D₁ '' ball 0 1
  avoid : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, E s t ∉ range (γ j)
  line : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, E 1 t = γ i (φ t)
  side : ∀ t ∈ Icc (0 : ℝ) 1, ‖(E 0 t).1‖ = 1 ∧ 0 < (deriv (E 0) t).2

/-- Discs `D 0, …, D N` at increasing heights `τ` near the side, pairwise disjoint, crossed once
by each of the disjoint lines `γ`, with a square for each line in each layer. -/
structure IsLayerStack (γ : ι → ℝ → ℂ × ℝ) (τ : ℕ → ℝ) (D : ℕ → ℂ → ℂ × ℝ) (N : ℕ) : Prop where
  lt : ∀ j < N, τ j < τ (j + 1)
  disc : ∀ j ≤ N, IsLevelDisc (τ j) (D j)
  disjoint : ∀ i j, i < j → j ≤ N → Disjoint (D i '' ball 0 1) (D j '' ball 0 1)
  contDiff : ∀ i, ContDiff ℝ ∞ (γ i)
  deriv_ne_zero : ∀ i u, deriv (γ i) u ≠ 0
  mapsTo : ∀ i u, ‖(γ i u).1‖ < 1
  injective : Function.Injective fun p : ι × ℝ => γ p.1 p.2
  crossing : ∀ i, ∀ j ≤ N, ∃! u, γ i u ∈ D j '' ball 0 1
  square : ∀ j < N, ∀ i, ∃ E, IsLayerSquare γ (D j) (D (j + 1)) i E

end GrigsbyNi

end FloerLinks
