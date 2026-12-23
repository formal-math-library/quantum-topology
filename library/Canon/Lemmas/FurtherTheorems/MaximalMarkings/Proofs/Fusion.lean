/-
In a sphere with four holes one cut may be exchanged for another.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Moves
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.PointSlide

/-!
# Four-holed spheres

The circles around the first two and around the last two of three holes of a disc each leave two
pairs of pants.  With suitable stars in the lower half of the disc a fusion exchanges one cut for
the other.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_fusion`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M N : Marking X}

/-- **Four-holed spheres.**  The cut around the first two of three holes may be exchanged for the
one around the last two. -/
theorem exists_fusion (hsame : ∀ A B : Marking X, IsMaximal A → IsMaximal B →
      A.curves = B.curves → A.points = B.points → IsJoined A B)
    (hM : IsMaximal M) {c P : Set S} (hc : c ∈ M.curves)
    (hP : IsCutSystem I M.curves P) {φ : ℂ → S}
    (hφ : IsPieceChart X (M.curves \ {c}) (P ∪ X.markedPoints) 4 {-2, 0, 2} φ)
    (hφc : φ '' sphere (-1) 2 = c) (hφp : φ (-1 - 2 * Complex.I) ∈ P) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = insert (φ '' sphere 1 2) (M.curves \ {c}) ∧
      IsJoined M N := by
  obtain ⟨M₁, hM₁, hc₁, hp₁, hMM₁⟩ := exists_points hM hP
  have h₁ := (isRoundCut_four (b := -1) (Or.inl rfl)).1
  have hD := hP.sdiff_singleton hc
  set O := φ '' openHoledDisc 4 {-2, 0, 2} with hO
  have hOo : IsOpen O := hD.isOpen_piece Subset.rfl hφ.2.2.1
  have e₁ : φ '' sphere ((-1 : ℝ) : ℂ) 2 = c := by simpa using hφc
  have hcO : c ⊆ O := e₁ ▸ image_mono h₁.subset
  have hins : insert c (M.curves \ {c}) = M.curves := insert_sdiff_self_of_mem hc
  have hpc : φ (-1 - 2 * Complex.I) ∈ c := hφc ▸ mem_image_of_mem φ (by
    rw [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg]
    simp)
  -- the points off the cut
  have hφ' : IsPieceChart X (M.curves \ {c}) (P \ c ∪ X.markedPoints) 4 {-2, 0, 2} φ :=
    ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, fun p hp =>
      (hφ.2.2.2.2.2 hp).imp_left fun h => ⟨h, fun h' =>
        notMem_region_of_mem_vertices hφ (by norm_num) hp (subset_region hφ.2.2.1 (hcO h'))⟩⟩
  have hPc : insert (φ (-1 - 2 * Complex.I)) (P \ c) = P := by
    refine Subset.antisymm (insert_subset hφp sdiff_subset) fun p hp => ?_
    by_cases hpc' : p ∈ c
    · exact Or.inl ((hP.existsUnique_point c hc).unique ⟨hp, hpc'⟩ ⟨hφp, hpc⟩)
    · exact Or.inr ⟨hp, hpc'⟩
  have hs : ∀ U, IsCutComponent I (M.curves \ {c}) U → U ≠ O →
      IsStar X (M.curves \ {c}) (P \ c) U (seamsIn M₁.edges U) (seamsIn M₁.distinguished U) := by
    intro U hU hUO
    have hU' : IsCutComponent I M₁.curves U := by
      rw [hc₁, ← hins]
      exact e₁ ▸ (h₁.isCutComponent_iff hφ).2 (Or.inl ⟨hU, hUO⟩)
    refine (hM₁ U hU').of_disjoint hOo ((eq_or_disjoint hφ.2.2.1 hU).resolve_left hUO) hU
      (fun d hd => ?_) fun p hp => ?_
    · rcases eq_or_ne d c with rfl | h
      exacts [Or.inr hcO, Or.inl ⟨hc₁ ▸ hd, h⟩]
    · by_cases h : p ∈ c
      exacts [Or.inr (hcO h), Or.inl ⟨hp₁ ▸ hp, h⟩]
  obtain ⟨M', N, hM', hN, hc', hp', hcN, -, hMN⟩ := exists_isAMove hD hφ' _ _ hs
  rw [hφc, hins] at hc'
  rw [hPc] at hp'
  exact ⟨N, hN, hcN, isMoveRelation_isJoined.trans (isMoveRelation_isJoined.trans hMM₁
    (hsame _ _ hM₁ hM' (hc₁.trans hc'.symm) (hp₁.trans hp'.symm)))
    (isMoveRelation_isJoined.fusion hM' hN hMN)⟩

end FurtherTheorems.MaximalMarkings
