import Canon.Lemmas.GradedAlgebra.MonoidAlgebraPieces
import Canon.RingTheory.GradedAlgebra.PiAlgebra
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Examples of `π`-algebras

The group algebra `K[π]`, with the pieces `K α`, and a finitely generated projective `K`-algebra
placed in degree `1`.
-/

namespace PiAlgebra

variable (π : Type*) [Group π] (K : Type*) [CommRing K]

/-- The group algebra `K[π]` as a `π`-algebra: its piece of degree `α` is `K α`. -/
noncomputable def groupAlgebra : PiAlgebra π K where
  Carrier := MonoidAlgebra K π
  piece α := LinearMap.range (MonoidAlgebra.lsingle (R := K) (S := K) α)
  independent := MonoidAlgebra.iSupIndep_range_lsingle K π
  iSup_piece := MonoidAlgebra.iSup_range_lsingle K π
  finite α := MonoidAlgebra.finite_range_lsingle K π α
  projective α := MonoidAlgebra.projective_range_lsingle K π α
  mul_mem := MonoidAlgebra.mul_mem_range_lsingle
  one_mem := MonoidAlgebra.one_mem_range_lsingle

/-- A `K`-algebra `A` that is a finitely generated projective `K`-module, as a `π`-algebra
concentrated in degree `1`: the piece of degree `1` is `A` and the other pieces are zero. -/
noncomputable def concentrated (A : Type*) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Projective K A] : PiAlgebra π K where
  Carrier := A
  piece α := ⨆ _ : α = 1, ⊤
  independent := by
    rw [iSupIndep_def]
    intro α
    by_cases h : α = 1
    · have hbot : (⨆ (β : π) (_ : β ≠ α), ⨆ _ : β = 1, (⊤ : Submodule K A)) = ⊥ := by
        refine le_bot_iff.1 (iSup₂_le fun β hβ => ?_)
        rw [iSup_neg (fun hβ1 => hβ (hβ1.trans h.symm))]
      rw [hbot]
      exact disjoint_bot_right
    · rw [iSup_neg h]
      exact disjoint_bot_left
  iSup_piece := eq_top_iff.2 (le_iSup_of_le 1 (by rw [iSup_pos rfl]))
  finite α := by
    by_cases h : α = 1
    · rw [iSup_pos h]
      exact Module.Finite.equiv Submodule.topEquiv.symm
    · rw [iSup_neg h]
      infer_instance
  projective α := by
    by_cases h : α = 1
    · rw [iSup_pos h]
      exact Module.Projective.of_equiv Submodule.topEquiv.symm
    · rw [iSup_neg h]
      infer_instance
  mul_mem {α β a b} ha hb := by
    by_cases hα : α = 1
    · by_cases hβ : β = 1
      · rw [iSup_pos (by rw [hα, hβ, one_mul])]
        exact Submodule.mem_top
      · rw [iSup_neg hβ, Submodule.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · rw [iSup_neg hα, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _
  one_mem := by
    rw [iSup_pos rfl]
    exact Submodule.mem_top

end PiAlgebra
