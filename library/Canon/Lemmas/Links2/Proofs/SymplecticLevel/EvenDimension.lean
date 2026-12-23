import Canon.Lemmas.Links2.SymplecticLevel.GlobalDimension
import Canon.Lemmas.TensorCat.SymplecticLevel.DimensionSign

/-!
# The dimension of the even part at equal rank and level

The proofs write the dimension of the even part of the symplectic fusion category with rank and
level `N` as a closed formula.  For a positive rank this is the official sum of the squares of the
quantum dimensions.  At `N = 0` the formula gives one half and the sum is one.

## Main results

* `Published2.Links.SymplecticLevel.evenPartDim_eq_iff`
-/

namespace Published2.Links.SymplecticLevel

open Real TensorCat.SymplecticLevel Published2.SymplecticLevel

private theorem evenPartDim_zero : evenPartDim 0 = 1 / 2 := by
  simp [evenPartDim, sineDet]

private theorem evenGlobalDimension_zero : evenGlobalDimension 0 0 = 1 := by
  have h : {μ : YoungDiagram | μ ∈ TubaWenzl.symplecticLabels 0 0 ∧ Even μ.card} = {⊥} := by
    ext μ
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hne
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 fun h' => hne (YoungDiagram.ext h')
      have h0 := YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _)
        (show (c.1, c.2) ∈ μ from hc) : (0, 0) ∈ μ)
      exact (h0.trans_le h.1.1).false
    · rintro rfl
      simp [TubaWenzl.symplecticLabels, YoungDiagram.colLen, YoungDiagram.rowLen, YoungDiagram.card]
  rw [evenGlobalDimension, h, finsum_mem_singleton]
  simp [quantumDimension, sMatrix]

/-- The closed formula of the proofs for the dimension of the even part,
`TensorCat.SymplecticLevel.evenPartDim`, is the global dimension at rank and level `N`,
`Published2.SymplecticLevel.evenGlobalDimension`, exactly for `N ≠ 0`. -/
theorem evenPartDim_eq_iff (N : ℕ) : evenPartDim N = evenGlobalDimension N N ↔ N ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num [evenPartDim_zero, evenGlobalDimension_zero]
  · refine iff_of_true ?_ hN.ne'
    have hdet : (sineMatrix N N ⊥ ⊥).det =
        sineDet (levelAngle N 1) (fun b => ((b : ℕ) : ℝ) + 1) := by
      rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
      refine congrArg Matrix.det (Matrix.ext fun a b => congrArg sin ?_)
      have h : ∀ i : Fin N, (shiftedWeight N ⊥ i.rev : ℝ) = (i : ℕ) + 1 := fun i => by
        rw [shiftedWeight_bot, Fin.val_rev]
        have := i.isLt
        exact_mod_cast (by omega : N - (N - (i + 1)) = (i : ℕ) + 1)
      rw [Fin.revPerm_apply, Fin.revPerm_apply, h, h, levelAngle]
      ring
    rw [evenGlobalDimension_eq hN hN, hdet, evenPartDim]
    ring

end Published2.Links.SymplecticLevel
