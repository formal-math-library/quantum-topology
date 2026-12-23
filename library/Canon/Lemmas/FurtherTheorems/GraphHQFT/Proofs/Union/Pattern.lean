/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Rim
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Sum

/-!
# Patterns carried by homeomorphisms

## Main results

* `FurtherTheorems.GraphHQFT.IsTilePattern.map`: a continuous bijection carries a pattern on a surface
  less tiles to one on another surface.
-/

open Set Function

namespace FurtherTheorems.GraphHQFT

variable {X Y ι T : Type} [TopologicalSpace X] [TopologicalSpace Y] {τ : ι → ℝ × ℝ → X}
  {ε : ι → Bool} {tri : T → C(stdSimplex ℝ (Fin 3), X)} {positive : T → Bool}
  {mate : T × Fin 3 → Option (T × Fin 3)} {side : ι × Bool → T × Fin 3}

/-- **A pattern carried by a continuous bijection.** -/
theorem IsTilePattern.map (H : IsTilePattern τ ε tri positive mate side) {f : C(X, Y)}
    (hf : Bijective f) {σ : ι → ℝ × ℝ → Y}
    (hσ : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, σ i p = f (τ i p)) :
    IsTilePattern σ ε (fun t => f.comp (tri t)) positive mate side :=
  { H with
    tri_edge := fun a b h q => congrArg f (H.tri_edge a b h q)
    glued := fun z z' h => H.glued z z' (hf.1 h)
    iUnion_range := by
      have hσ' : ∀ i, σ i '' Ioo 0 1 ×ˢ Ioo (-1) 1 = f '' (τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1) := fun i =>
        (image_congr fun p hp => hσ i p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).trans
          (image_comp _ _ _)
      simp only [hσ', ← image_iUnion, ← image_compl_eq hf, ← H.iUnion_range]
      exact (iUnion_congr fun t => range_comp f (tri t)).trans (image_iUnion).symm
    tri_side := fun i κ u =>
      (congrArg f (H.tri_side i κ u)).trans (hσ i _ (CutGraph.tileEdge_mem κ u)).symm }

end FurtherTheorems.GraphHQFT
