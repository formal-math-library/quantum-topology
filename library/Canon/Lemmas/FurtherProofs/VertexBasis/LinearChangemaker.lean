/-
Changemaker lattices that are linear lattices have parameters on the Berge list.
-/
import Canon.Lemmas.Greene.Gappy
import Canon.Lemmas.Greene.LinearModelConnected
import Canon.Lemmas.Greene.Tight.Main
import Canon.Lemmas.Greene.VertexBasis.ExpandedPath
import Canon.Lemmas.Greene.VertexBasis.ExpandedTriangle
import Canon.Lemmas.Greene.VertexBasis.GappySquare
import Canon.Lemmas.Greene.VertexBasis.TightEight
import Canon.Lemmas.Greene.VertexBasis.TightExpanded
import Canon.Lemmas.FurtherProofs.VertexBasis.Gappy
import Canon.Lemmas.FurtherProofs.VertexBasis.JustRight
import Canon.Lemmas.FurtherProofs.VertexBasis.Tight

/-!
# Linear changemaker lattices

The combinatorial half of Greene's solution of the lens space realisation problem, with vertex bases
whose pairings are compared by their coefficients.

## Main statements

* `FurtherProofs.VertexBasis.hasBergeBasis`: the structure theorems of Sections 6–8 with their
  vertex bases.
-/

namespace FurtherProofs.VertexBasis

open Finset Greene Greene.Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- **Greene, Propositions 6.2–8.8.** The lattice orthogonal to a changemaker that is isometric to
a single linear lattice has a vertex basis with parameters on the Berge list. -/
theorem hasBergeBasis (M : LinearModel σ) (h : IsChangemaker σ)
    (hgap : ∀ p, 0 < p → p < M.data.length → ¬ M.data.gap p) : HasBergeBasis σ := by
  by_cases ht : ∃ T : Idx n, IsTightAt σ T
  · obtain ⟨T, hT⟩ := ht
    have hnt : ∀ i : Idx n, i ≠ T → ¬ IsTightAt σ i := fun i hi e =>
      hi (M.eq_of_isTightAt h e hT)
    rcases Tight.isTightShape M h T hT with s | s | s | s | s
    · exact Tight.hasBergeBasis_of_isEightShape h hT hnt s
    · exact Tight.hasBergeBasis_of_isExpandedShape h hT hnt s
    · exact hasBergeBasis_of_isBreakableShape₁ M h hT s
    · exact hasBergeBasis_of_isBreakableShape₂ M h hT s
    · exact hasBergeBasis_of_isBreakableShape₃ M h hT s
  have hnt : ∀ i : Idx n, ¬ IsTightAt σ i := fun i e => ht ⟨i, e⟩
  by_cases hex : ∃ x, x ≤ n ∧ IsGappyAt (supports σ) x
  · obtain ⟨g, k, j, hG, hS⟩ := exists_isGappyShape M h hnt hex
    rcases hS with ⟨hgn, s⟩ | ⟨s | s | s | s | s | s | s, hT⟩ | s | s | s
    · exact hG.hasBergeBasis_of_isNothingShape₂ h hnt hgn s
    · exact hasBergeBasis_of_isNothingShape₁ h hG hnt s hT
    · exact hasBergeBasis_of_isNothingShape₃ h hG hnt s hT
    · exact hasBergeBasis_of_isNothingShape₄ h hG hnt s hT
    · exact hasBergeBasis_of_isNothingShape₅ h hG hnt s hT
    · exact hasBergeBasis_of_isBaseShape₁ h hG hnt s hT
    · exact hasBergeBasis_of_isBaseShape₂ h hG hnt s hT
    · exact hasBergeBasis_of_isBaseShape₃ h hG hnt s hT
    · exact hasBergeBasis_of_isTriangleShape h hG hnt s
    · exact hasBergeBasis_of_isExtraShape₁ h hG hnt s
    · exact hasBergeBasis_of_isExtraShape₂ h hG hnt s
  have hR : IsJustRightUpTo σ (firstSupport (supports σ)) n := by
    refine ⟨le_rfl, fun j hj hjn => ⟨hnt ⟨j, hj⟩, ?_⟩⟩
    have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hj)
    obtain ⟨hlt, hIco⟩ := (isUnbreakableGraph M h hnt).eq_Ico_of_not_gappy hj1 hjn
      fun hg => hex ⟨j, hjn, hg⟩
    exact ⟨hlt, fun i => by rw [← mem_supports, hIco, mem_Ico]⟩
  rcases hR.justRightShape M h hgap with
    ((s | s | s) | (s | s | s | s | s)) | (s | s | s)
  · exact hasBergeBasis_of_isTriangleShape₁ h hR s
  · exact hasBergeBasis_of_isTriangleShape₂ h hR s
  · exact hR.hasBergeBasis_of_isTriangleShape₃ h s
  · exact hasBergeBasis_of_isJoinShape₁ h hR s
  · exact hasBergeBasis_of_isJoinShape₂ h hR s
  · exact hasBergeBasis_of_isJoinShape₃ h hR s
  · exact hasBergeBasis_of_isJoinShape₄ h hR s
  · exact hasBergeBasis_of_isJoinShape₅ h hR s
  · exact hasBergeBasis_of_forall_small h hR s
  · exact hasBergeBasis_of_isTailShape h hR s
  · exact hR.hasBergeBasis_of_isExpandedShape h s

end FurtherProofs.VertexBasis
