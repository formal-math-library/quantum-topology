import Canon.Lemmas.PDG.GradedDimension

/-!
# The graded dimension of a line

The ground field, placed in degree `t`, has the graded dimension `T^t`.
-/

namespace PComplex

open LaurentPolynomial Module

/-- The graded dimension of the ground field in degree `t` is `T^t`. -/
theorem gradedDim_line (k : Type*) [Field k] (t : ℤ) :
    gradedDim (fun i => if i - t = 0 then ⊤ else ⊥ : ℤ → Submodule k k) = T t := by
  have h : ∀ i : ℤ, finrank k (if i - t = 0 then ⊤ else ⊥ : Submodule k k) =
      if i = t then 1 else 0 := fun i => by
    by_cases hi : i = t
    · exact (congrArg (fun S : Submodule k k => finrank k S) (if_pos (sub_eq_zero.2 hi))).trans
        ((finrank_top k k).trans ((finrank_self k).trans (if_pos hi).symm))
    · exact (congrArg (fun S : Submodule k k => finrank k S) (if_neg (sub_ne_zero.2 hi))).trans
        ((finrank_bot k k).trans (if_neg hi).symm)
  simp only [gradedDim, h]
  rw [finsum_eq_single _ t fun i hi => by simp [hi]]
  simp

end PComplex
