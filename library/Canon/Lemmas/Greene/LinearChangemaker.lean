/-
Changemaker lattices that are linear lattices have parameters on the Berge list.
-/
import Canon.Lemmas.Greene.Gappy
import Canon.Lemmas.Greene.LinearModelConnected
import Canon.Lemmas.Greene.Tight.Main
import Canon.Lemmas.Greene.VertexBasis.ExpandedPath
import Canon.Lemmas.Greene.VertexBasis.ExpandedTriangle
import Canon.Lemmas.Greene.VertexBasis.GappyBaseFirst
import Canon.Lemmas.Greene.VertexBasis.GappyBaseSecond
import Canon.Lemmas.Greene.VertexBasis.GappyBaseThird
import Canon.Lemmas.Greene.VertexBasis.GappyFifth
import Canon.Lemmas.Greene.VertexBasis.GappyFirst
import Canon.Lemmas.Greene.VertexBasis.GappyFourth
import Canon.Lemmas.Greene.VertexBasis.GappySquare
import Canon.Lemmas.Greene.VertexBasis.GappyTail
import Canon.Lemmas.Greene.VertexBasis.GappyThird
import Canon.Lemmas.Greene.VertexBasis.JustRightJoin
import Canon.Lemmas.Greene.VertexBasis.JustRightTriangle
import Canon.Lemmas.Greene.VertexBasis.TightBreakable
import Canon.Lemmas.Greene.VertexBasis.TightEight
import Canon.Lemmas.Greene.VertexBasis.TightExpanded

/-!
# Linear changemaker lattices

The combinatorial half of Greene's solution of the lens space realisation problem: if the lattice
orthogonal to a changemaker is isometric to the linear lattice of a string with numerator `p` and
denominator `q`, then some pair `(p, k)` is on the Berge list with `q k² ≡ -1` modulo `p`, for
the string or its reverse.

## Main statements

* `Greene.LinearModel.hasBergeBasis`: the structure theorems of Sections 6–8 with their vertex
  bases.
* `Greene.IsChangemaker.exists_isBergeParameter_of_isometry`: the conclusion.
-/

namespace Greene

open Finset Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- **Greene, Propositions 6.2–8.8.** The lattice orthogonal to a changemaker that is isometric to
a single linear lattice has a vertex basis with parameters on the Berge list. -/
theorem LinearModel.hasBergeBasis (M : LinearModel σ) (h : IsChangemaker σ)
    (hgap : ∀ p, 0 < p → p < M.data.length → ¬ M.data.gap p) : HasBergeBasis σ := by
  by_cases ht : ∃ T : Idx n, IsTightAt σ T
  · obtain ⟨T, hT⟩ := ht
    have hnt : ∀ i : Idx n, i ≠ T → ¬ IsTightAt σ i := fun i hi e =>
      hi (M.eq_of_isTightAt h e hT)
    rcases Tight.isTightShape M h T hT with s | s | s | s | s
    · exact Tight.hasBergeBasis_of_isEightShape h hT hnt s
    · exact Tight.hasBergeBasis_of_isExpandedShape h hT hnt s
    · exact Tight.hasBergeBasis_of_isBreakableShape₁ M h hT s
    · exact Tight.hasBergeBasis_of_isBreakableShape₂ M h hT s
    · exact Tight.hasBergeBasis_of_isBreakableShape₃ M h hT s
  have hnt : ∀ i : Idx n, ¬ IsTightAt σ i := fun i e => ht ⟨i, e⟩
  by_cases hex : ∃ x, x ≤ n ∧ IsGappyAt (supports σ) x
  · obtain ⟨g, k, j, hG, hS⟩ := exists_isGappyShape M h hnt hex
    rcases hS with ⟨hgn, s⟩ | ⟨s | s | s | s | s | s | s, hT⟩ | s | s | s
    · exact hG.hasBergeBasis_of_isNothingShape₂ h hnt hgn s
    · exact hG.hasBergeBasis_of_isNothingShape₁ h hnt s hT
    · exact hG.hasBergeBasis_of_isNothingShape₃ h hnt s hT
    · exact hG.hasBergeBasis_of_isNothingShape₄ h hnt s hT
    · exact hG.hasBergeBasis_of_isNothingShape₅ h hnt s hT
    · exact hG.hasBergeBasis_of_isBaseShape₁ h hnt s hT
    · exact hG.hasBergeBasis_of_isBaseShape₂ h hnt s hT
    · exact hG.hasBergeBasis_of_isBaseShape₃ h hnt s hT
    · exact hG.hasBergeBasis_of_isTriangleShape h hnt s
    · exact hG.hasBergeBasis_of_isExtraShape₁ h hnt s
    · exact hG.hasBergeBasis_of_isExtraShape₂ h hnt s
  have hR : IsJustRightUpTo σ (firstSupport (supports σ)) n := by
    refine ⟨le_rfl, fun j hj hjn => ⟨hnt ⟨j, hj⟩, ?_⟩⟩
    have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hj)
    obtain ⟨hlt, hIco⟩ := (isUnbreakableGraph M h hnt).eq_Ico_of_not_gappy hj1 hjn
      fun hg => hex ⟨j, hjn, hg⟩
    exact ⟨hlt, fun i => by rw [← mem_supports, hIco, mem_Ico]⟩
  rcases hR.justRightShape M h hgap with
    ((s | s | s) | (s | s | s | s | s)) | (s | s | s)
  · exact hR.hasBergeBasis_of_isTriangleShape₁ h s
  · exact hR.hasBergeBasis_of_isTriangleShape₂ h s
  · exact hR.hasBergeBasis_of_isTriangleShape₃ h s
  · exact hR.hasBergeBasis_of_isJoinShape₁ h s
  · exact hR.hasBergeBasis_of_isJoinShape₂ h s
  · exact hR.hasBergeBasis_of_isJoinShape₃ h s
  · exact hR.hasBergeBasis_of_isJoinShape₄ h s
  · exact hR.hasBergeBasis_of_isJoinShape₅ h s
  · exact hR.hasBergeBasis_of_forall_small h s
  · exact hR.hasBergeBasis_of_isTailShape h s
  · exact hR.hasBergeBasis_of_isExpandedShape h s

/-- **Greene, Theorem 1.7, combinatorial half.** If the lattice orthogonal to a changemaker is
isometric to the linear lattice of a string `l` with numerator `p` and denominator `q`, then some
`(p, k)` is on the Berge list and `p` divides `q k² + 1`, for `l` or its reverse. -/
theorem IsChangemaker.exists_isBergeParameter_of_isometry (h : IsChangemaker σ) {l : List ℤ}
    (hl : ∀ a ∈ l, (2 : ℤ) ≤ a)
    (f : perp σ ≃ₗ[ℤ] (LinearLatticeData.ofString l).lattice)
    (hf : ∀ x y, (LinearLatticeData.ofString l).form (f x) (f y) = perpForm σ x y) :
    ∃ k, IsBergeParameter (num l) k ∧
      (num l ∣ den l * k ^ 2 + 1 ∨ num l ∣ den l.reverse * k ^ 2 + 1) :=
  (LinearModel.hasBergeBasis ⟨_, f, hf⟩ h fun p hp hpl hg => by
    simp only [LinearLatticeData.ofString] at hpl hg
    omega).exists_isBergeParameter h hl f hf

end Greene
