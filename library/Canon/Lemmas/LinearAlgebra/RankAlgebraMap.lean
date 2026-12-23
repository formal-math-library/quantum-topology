/-
The rank of a matrix over a larger ring.
-/
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of a matrix over a larger ring

## Main result

* `Matrix.rank_map_algebraMap`: the rank over a domain is that over a field which contains it.
-/

namespace Matrix

variable {R L m n : Type*} [CommRing R] [Field L] [Algebra R L] [FaithfulSMul R L] [Finite m]
  [Fintype n]

/-- **The rank does not change over a larger field.** -/
theorem rank_map_algebraMap (A : Matrix m n R) : (A.map (algebraMap R L)).rank = A.rank := by
  have : IsDomain R := .of_faithfulSMul R L
  refine le_antisymm ?_ ?_
  · obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' L (A.map (algebraMap R L)).col
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have h : LinearIndependent R (A.col ∘ a) := linearIndependent_algebraMap_comp_iff.1 hli
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli,
      ← finrank_span_eq_card h]
    have := Module.Finite.span_of_finite R (Set.finite_range A.col)
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
  · obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := R)
      (M := LinearMap.range A.mulVecLin) le_rfl
    choose u hu using fun i => (f i).2
    have h : LinearIndependent L fun i => algebraMap R L ∘ (f i : m → R) :=
      linearIndependent_algebraMap_comp_iff.2 (hf.map' _ (Submodule.ker_subtype _))
    have hle : Submodule.span L (Set.range fun i => algebraMap R L ∘ (f i : m → R)) ≤
        LinearMap.range (A.map (algebraMap R L)).mulVecLin := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨algebraMap R L ∘ u i, funext fun j => ?_⟩
      dsimp only
      rw [← hu i]
      simp [mulVec, dotProduct]
    have h' := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card h, Fintype.card_fin] at h'

end Matrix
