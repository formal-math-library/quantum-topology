/-
Compactness of the truncated tetrahedron and of fundamental shadow links.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Basic

/-!
# Fundamental shadow links are compact

The truncated tetrahedron is compact, and so are the union of its edges and the link that the edges
make up.

## Main results

* `Published2.ShadowBlock.compactSpace_block`, `Published2.ShadowBlock.isCompact_link`.
-/

namespace Published2.ShadowBlock

open FundamentalShadowLink (Block)

/-- The barycentric coordinates are continuous on the truncated tetrahedron. -/
theorem continuous_coord (i : Fin 4) : Continuous fun p : Block => p.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The truncated tetrahedron is compact. -/
theorem compactSpace_block : CompactSpace Block := by
  have hc : IsCompact {p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1} := by
    refine (isCompact_univ_pi fun _ : Fin 4 =>
      isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).of_isClosed_subset ?_ fun p hp i _ => hp.1 i
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  exact isCompact_iff_compactSpace.1 hc

/-- The union of the edges of the truncated tetrahedron is closed. -/
theorem isClosed_edges : IsClosed {p : Block | ∃ i j, i ≠ j ∧ p.1 i = 0 ∧ p.1 j = 0} := by
  have h : {p : Block | ∃ i j, i ≠ j ∧ p.1 i = 0 ∧ p.1 j = 0} =
      ⋃ i, ⋃ j, ⋃ _ : i ≠ j, {p : Block | p.1 i = 0} ∩ {p : Block | p.1 j = 0} := by
    ext p
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, j, h, hi, hj⟩ => ⟨i, j, h, hi, hj⟩, fun ⟨i, j, h, hi, hj⟩ => ⟨i, j, h, hi, hj⟩⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => (isClosed_eq (continuous_coord i) continuous_const).inter
      (isClosed_eq (continuous_coord j) continuous_const)

/-- A fundamental shadow link is compact. -/
theorem isCompact_link {g : ℕ} (D : FundamentalShadowLink g) : IsCompact D.link := by
  have := compactSpace_block
  exact ((isClosed_edges.preimage (continuous_fst.comp continuous_snd)).isCompact).image
    continuous_quot_mk

end Published2.ShadowBlock
