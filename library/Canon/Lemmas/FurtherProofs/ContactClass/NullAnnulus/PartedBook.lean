/-
Open books with a strip that can be pulled apart.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Strips that can be pulled apart

The lower and the upper circle of a strip of an open book cross in the middle of the strip.  When
the lower circle is moved up and the upper one down, they may become disjoint.  Whether they do is
seen from the half turns of the strip, forward and backward.

## Main definitions

* `FurtherProofs.ContactClass.IsParted L ρ H F i₀ i₁`: the strip `F i₁` can be pulled apart.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n d : ℕ}

/-- The strip `F i₁` of the open book with binding `L`, angle `ρ` and page turn `H` can be *pulled
apart* off the strip `F i₀`: the forward half turns of its arcs above the height `1 / 4` miss the
backward half turns of its arcs below the height `-1 / 4` and of the strips other than `F i₀`, and
its middle is joined to the rest of the page off these arcs and their half turns. -/
structure IsParted (L : Knot.Link (𝓡 3) M n) (ρ : M → ℂ) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (F : Fin d → ℝ × ℝ → M) (i₀ i₁ : Fin d) : Prop where
  ne : i₁ ≠ i₀
  apply_ne : ∀ j ≠ i₀, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 4 : ℝ) (1 / 2),
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), (j = i₁ → q.2 ≤ -1 / 4) →
      H π (F i₁ p) ≠ H (-π) (F j q)
  exists_isPreconnected : ∃ S ⊆ (⋃ i, range (L i)) ∪ {q | ρ q = -1 ∨ ρ q = 1}, IsPreconnected S ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 4 : ℝ) (1 / 2), F i₁ p ∉ S ∧ H π (F i₁ p) ∉ S) ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (-1 / 4), F i₁ p ∉ S ∧ H (-π) (F i₁ p) ∉ S) ∧
    (∃ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 / 4 : ℝ) (1 / 4), F i₁ p ∈ S) ∧
    (S ∩ (openPage L ρ \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1))).Nonempty

end FurtherProofs.ContactClass
