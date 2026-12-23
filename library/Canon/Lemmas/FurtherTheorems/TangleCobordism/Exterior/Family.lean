/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Close

/-!
# Closing a family of tangles

A smooth family of tangles with fixed end points is closed by one mirror image to a smooth family of
links.

## Main result

* `FurtherTheorems.TangleCobordism.contDiff_closeLink`
-/

open Set
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open TangleB (toDiagramSpaceL)

variable {k l k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {F : ℝ → TangleB k l} {a b : Fin k ≃ Fin k₀}

/-- The links that close a smooth family of tangles form a smooth family. -/
theorem contDiff_closeLink (h₀ : HasRays T₀) (h : ∀ u, HasRays (F u))
    (he : ∀ u, EndsAgree T₀ (F u) a b) (hF : TangleB.IsSmoothFamily F)
    (i : Fin (numCyc (closePerm l l₀ a b))) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => closeLink h₀ (h p.1) (he p.1) i p.2 := by
  have hc : ∀ x, ContDiff ℝ ∞ fun p : ℝ × ℝ => closePiece T₀ (F p.1) x p.2 := by
    rintro ((i | j) | (i | j))
    · exact toDiagramSpaceL.contDiff.comp ((hF.2.2.1 i).comp (g := fun p : ℝ × ℝ =>
        (F p.1).arc i p.2) (f := fun p : ℝ × ℝ => (p.1, 3 * p.2 - 1)) (by fun_prop))
    · exact toDiagramSpaceL.contDiff.comp (hF.2.2.2 j)
    · exact toDiagramSpaceL.contDiff.comp
        ((contDiff_boxPiece T₀ (F 0) (Sum.inr (Sum.inl i))).comp contDiff_snd)
    · exact toDiagramSpaceL.contDiff.comp
        ((contDiff_boxPiece T₀ (F 0) (Sum.inr (Sum.inr j))).comp contDiff_snd)
  have hn : ∀ x u₀, ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, 0), closePiece T₀ (F p.1) x (1 + p.2) =
      closePiece T₀ (F p.1) (closePerm l l₀ a b x) p.2 := fun x u₀ => by
    filter_upwards [(continuous_snd.tendsto (u₀, (0 : ℝ))).eventually
      (Ioo_mem_nhds (show (-1 / 6 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 6 by norm_num))] with p hp
    exact congrArg TangleB.toDiagramSpace (boxPiece_one_add h₀ (h p.1) (he p.1) x hp)
  exact (contDiff_concat (c := fun x u => closePiece T₀ (F u) x) hn hc
    (rep (closePerm l l₀ a b) i)).comp (f := fun p : ℝ × ℝ =>
      (p.1, len (closePerm l l₀ a b) i * p.2 / (2 * Real.pi))) (by fun_prop)

end FurtherTheorems.TangleCobordism
