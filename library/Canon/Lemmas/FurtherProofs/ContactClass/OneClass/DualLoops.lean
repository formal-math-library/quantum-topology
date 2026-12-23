/-
Loops on a page that are dual to strips.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips

/-!
# Dual loops

A page that strips cut into a disc is a neighbourhood of loops through one point, each of which
crosses one strip.

## Main definitions

* `ContactClass.IsDualLoops π L F w g`: the loops `g i` at `w` cross the strips `F i`.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The curves `g i` are smooth loops at `w` on the page of angle `π` of the open book with binding
`L`, embedded and disjoint but for `w`, which they leave and reach along different rays of a chart
of the page.  The loop `g i` crosses the strip `F i` once, in the middle, and no other strip, and
the rest of the page reaches the binding. -/
structure IsDualLoops {κ : Type*} (π : M → ℂ) (L : Knot.Link (𝓡 3) M n) (F : κ → ℝ × ℝ → M) (w : M)
    (g : κ → ℝ → M) : Prop where
  /-- The loops are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g i)
  /-- They are immersed. -/
  mfderiv_ne_zero : ∀ i u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ) ≠ 0
  /-- They lie in the page. -/
  mem_page : ∀ i u, π (g i u) = -1 ∧ g i u ∉ ⋃ j, range (L j)
  /-- They begin at the point. -/
  apply_zero : ∀ i, g i 0 = w
  /-- They end at the point. -/
  apply_one : ∀ i, g i 1 = w
  /-- They meet nowhere else. -/
  eq_of_eq : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g i u = g k v → i = k ∧ u = v
  /-- Near the point they are different rays. -/
  exists_star : ∃ (χ : ℂ → M) (a : κ × Bool → ℂ),
    (∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ z) ∧
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0) ∧ (∀ᶠ z in 𝓝 0, π (χ z) = -1) ∧ Injective a ∧
    (∀ p, ‖a p‖ = 1) ∧ ∀ i, ∀ᶠ u : ℝ in 𝓝 0,
      g i u = χ (u * a (i, false)) ∧ g i (1 - u) = χ (u * a (i, true))
  /-- A loop meets the half of a strip about its middle line in the middle of its own strip only. -/
  eq_of_mem_strip : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
    g i u = F k p → k = i ∧ p.1 = 1 / 2
  /-- It crosses the strip forward, at half the time. -/
  exists_crossing : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in 𝓝 0, g i (1 / 2 + u) = F i (1 / 2, c * u)
  /-- The rest of the page reaches the binding. -/
  exists_reaching : ∀ x, π x = -1 → x ∉ ⋃ j, range (L j) → x ∉ ⋃ i, g i '' Icc 0 1 →
    ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ j, range (L j)).Nonempty ∧
      C ⊆ ((⋃ j, range (L j)) ∪ {q | π q = -1}) \ ⋃ i, g i '' Icc 0 1

end ContactClass
