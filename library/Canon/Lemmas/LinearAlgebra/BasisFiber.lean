/-
The decomposition of a module with a basis along a function on the index set of the basis.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Grading a module by a function on a basis

If `b` is a basis of a module `M` and `f` a function on its index set, then `M` is the internal
direct sum of the submodules spanned by the basis vectors `b i` with a given value of `f i`
(`Module.Basis.isInternal_span_image_fiber`).
-/

/-- The spans of the fibres of a function on the index set of a basis form an internal direct
sum. -/
theorem Module.Basis.isInternal_span_image_fiber {ι κ R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [DecidableEq κ] (b : Module.Basis ι R M) (f : ι → κ) :
    DirectSum.IsInternal fun j : κ => Submodule.span R (b '' (f ⁻¹' {j})) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro j
    have h1 : (⨆ j', ⨆ (_ : j' ≠ j), Submodule.span R (b '' (f ⁻¹' {j'}))) ≤
        Submodule.span R (b '' (f ⁻¹' {j})ᶜ) := by
      refine iSup₂_le fun j' hj' => Submodule.span_mono (Set.image_mono ?_)
      intro i hi
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff] at hi ⊢
      rw [hi]
      exact hj'
    exact (b.linearIndependent.disjoint_span_image disjoint_compl_right).mono_right h1
  · rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (f i) (Submodule.subset_span ⟨i, rfl, rfl⟩)
