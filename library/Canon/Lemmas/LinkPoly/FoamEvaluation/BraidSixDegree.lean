/-
The six-valent foam has degree zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRational
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The degree of the six-valent foam

A colouring of the six-valent foam is a chain of three roles.  A pair of colours away from the
roles has no surfaces and the surfaces of the three pairs of roles cancel, so the foam has weight
degree zero.

* `GlFoam.BraidSix.sum_biSum`: the three pairs of roles.
* `GlFoam.BraidDrawing.IsSixFrame.hasWeightDegree_sixFoam`: the degree.
* `GlFoam.BraidDrawing.IsSixFrame.isMatrixOfDegree_sixFoam`: that of its colour matrix.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

namespace BraidSix

open LocalStep ChainStep

/-- The surfaces of the three pairs of roles cancel. -/
theorem sum_biSum : ∀ back e e', IsLinked back e e' →
    biSum (program back) (pigments back e e') (table back e) 0 1 +
        biSum (program back) (pigments back e e') (table back e) 0 2 +
      biSum (program back) (pigments back e e') (table back e) 1 2 = 0 := by
  decide +kernel

/-- A symmetric function of roles is summed over the pairs of colours as over the three pairs of
roles. -/
theorem sum_pigmentPairs_roleSum {N : ℕ} {f : Fin 3 → Fin N} (hf : Function.Injective f)
    {φ : Fin 3 → Fin 3 → ℤ} (hφ : ∀ a b, φ a b = φ b a) :
    ∑ p ∈ pigmentPairs N, roleSum f φ p.1 p.2 = φ 0 1 + φ 0 2 + φ 1 2 := by
  have h : ∀ a b : Fin 3, (∑ p ∈ pigmentPairs N,
      if f a = p.1 ∧ f b = p.2 then φ a b else 0) = if f a < f b then φ a b else 0 := by
    intro a b
    have e : ∀ p : Fin N × Fin N, (f a = p.1 ∧ f b = p.2) = ((f a, f b) = p) := fun p => by
      simp [Prod.ext_iff]
    simp only [e]
    rw [Finset.sum_ite_eq]
    simp [pigmentPairs]
  simp only [roleSum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  simp only [h, Fin.sum_univ_three, lt_irrefl, if_false, hφ 1 0, hφ 2 0, hφ 2 1]
  have h₀₁ : f 0 ≠ f 1 := hf.ne (by decide)
  have h₀₂ : f 0 ≠ f 2 := hf.ne (by decide)
  have h₁₂ : f 1 ≠ f 2 := hf.ne (by decide)
  rcases h₀₁.lt_or_gt with u | u <;> rcases h₀₂.lt_or_gt with u' | u' <;>
    rcases h₁₂.lt_or_gt with u'' | u'' <;> simp [u, u', u'', u.not_gt, u'.not_gt, u''.not_gt] <;>
    omega

end BraidSix

namespace BraidDrawing

open ChainStep

namespace IsSixFrame

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' r'' : (diagram w).State}
  {c : Fin 4 → Fin w.length} {a p : ℕ} {back : Bool} (h : IsSixFrame w c a p back r r')
  {hg' : (diagram w).IsThinning r'' ((diagram w).pieceThickness r')}
  {W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')}
  (hW : DrawnDiagram.IsChainFoam c ((diagram w).isThinning_pieceThickness r) hg'
    (BraidSix.program back) W)

include h hW

/-- **The six-valent foam has weight degree zero.** -/
theorem hasWeightDegree_sixFoam : SlabFoam.HasWeightDegree N W 0 := fun y => by
  classical
  refine ⟨0, by rw [hW.numerator_eq_one]; exact MvPolynomial.isHomogeneous_one _ _, ?_⟩
  obtain ⟨α, hα⟩ := (levelColouringEquiv w N r).surjective
    ⟨W.bottomPigments y, Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isColouring_bottomPigments y⟩⟩
  obtain ⟨β, hβ⟩ := (levelColouringEquiv w N r').surjective
    ⟨W.topPigments y, Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isColouring_topPigments y⟩⟩
  obtain ⟨A, κ, hκ, h₀, h₅, -, hbi, -⟩ :=
    h.exists_history hW (congrArg Subtype.val hα).symm (congrArg Subtype.val hβ).symm
  obtain ⟨hl, rfl⟩ := h.history_roles hκ h₀ h₅
  have hf := h.injective_of_history hκ h₀ h₅
  rw [h₀, h.pieceColour_table] at hbi
  let φ := fun u v => biSum (BraidSix.program back)
    (BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β))
    (BraidSix.table back (sixChoice c back α)) u v
  have key : ∀ i j, 2 * eulerChar W.vertex (y.bichrome i j) =
      BraidSix.roleSum (h.roles α) φ i j := by
    intro i j
    have hmono : ∀ i, monoSum (BraidSix.program back)
        ((BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map (h.roles α))
        (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) i = 0 := by
      intro i
      by_cases hi : i ∈ Set.range (h.roles α)
      · obtain ⟨q, rfl⟩ := hi
        rw [monoSum_image hf]
        exact BraidSix.monoSum_eq_zero back _ _ hl q
      · exact monoSum_of_notMem_range hf _ _ _ hi
    rw [hbi]
    by_cases hr : i ∈ Set.range (h.roles α) ∧ j ∈ Set.range (h.roles α)
    · obtain ⟨⟨u, rfl⟩, v, rfl⟩ := hr
      rw [biSum_image hf, BraidSix.roleSum_apply hf]
    · rw [BraidSix.roleSum_eq_zero (not_and_or.1 hr)]
      rcases not_and_or.1 hr with hi | hj
      · rw [biSum_comm, biSum_of_notMem_range hf _ _ _ _ hi, hmono]
      · rw [biSum_of_notMem_range hf _ _ _ _ hj, hmono]
  have e : 2 * ∑ q ∈ pigmentPairs N, eulerChar W.vertex (y.bichrome q.1 q.2) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun q _ => key q.1 q.2,
      BraidSix.sum_pigmentPairs_roleSum hf fun u v => biSum_comm _ _ _ u v]
    exact BraidSix.sum_biSum back _ _ hl
  omega

/-- **Its colour matrix has degree zero.** -/
theorem isMatrixOfDegree_sixFoam :
    IsMatrixOfDegree 0 (rationalMatrix (SlabFoam.colourMatrix N W)) :=
  SlabFoam.isMatrixOfDegree_colourMatrix (h.hasWeightDegree_sixFoam hW)
    ((diagram w).hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
      (Brick.brickMoves_hasDualFamilies N) r)
    ((diagram w).hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
      (Brick.brickMoves_hasDualFamilies N) r')

end IsSixFrame

end BraidDrawing

end GlFoam
