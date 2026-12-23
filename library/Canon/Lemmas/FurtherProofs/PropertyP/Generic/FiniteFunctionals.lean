/-
Finitely many functionals on a finite dimensional space.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Finitely many functionals

## Main results

* `FurtherProofs.PropertyP.exists_finset_forall_inner_eq_zero`: finitely many functionals separate
  the points of a finite dimensional space.
* `FurtherProofs.PropertyP.finiteDimensional_orthogonal_range`: the cokernel of a
  Fredholm operator as an orthogonal complement.
-/

open Module Set
open scoped RealInnerProductSpace

namespace FurtherProofs.PropertyP

/-- **Finitely many functionals** separate the points of a finite dimensional space. -/
theorem exists_finset_forall_inner_eq_zero {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f : ι → F} {S : Set ι} (N : Submodule ℝ F) [FiniteDimensional ℝ N]
    (h : ∀ v ∈ N, (∀ i ∈ S, ⟪v, f i⟫ = 0) → v = 0) :
    ∃ s : Finset ι, ↑s ⊆ S ∧ ∀ v ∈ N, (∀ i ∈ s, ⟪v, f i⟫ = 0) → v = 0 := by
  classical
  induction hn : finrank ℝ N using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    by_cases h0 : ∀ v ∈ N, v = 0
    · exact ⟨∅, by simp, fun v hv _ => h0 v hv⟩
    push Not at h0
    obtain ⟨v, hv, hv0⟩ := h0
    obtain ⟨i, hi, hvi⟩ : ∃ i ∈ S, ⟪v, f i⟫ ≠ 0 := by
      by_contra! h1
      exact hv0 (h v hv h1)
    set N' := N ⊓ (ℝ ∙ f i)ᗮ
    have hlt : N' < N := lt_of_le_of_ne inf_le_left fun h1 => hvi
      (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h1.ge hv).2)
    have : FiniteDimensional ℝ N' := Submodule.finiteDimensional_of_le hlt.le
    obtain ⟨s, hs, hs'⟩ := ih (finrank ℝ N') (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) N'
      (fun v hv => h v hv.1) rfl
    refine ⟨insert i s, by simp [insert_subset_iff, hi, hs], fun v hv h1 => hs' v ⟨hv, ?_⟩
      fun j hj => h1 j (Finset.mem_insert_of_mem hj)⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h1 i (Finset.mem_insert_self _ _))

/-- The cokernel of a Fredholm operator as an orthogonal complement. -/
theorem finiteDimensional_orthogonal_range {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : X →L[ℝ] F} (hT : T.IsFredholm) :
    FiniteDimensional ℝ T.rangeᗮ := by
  have : FiniteDimensional ℝ (F ⧸ T.range) := hT.finite_coker
  refine .of_injective (T.range.mkQ ∘ₗ T.rangeᗮ.subtype) (LinearMap.ker_eq_bot.1 ?_)
  refine (Submodule.eq_bot_iff _).2 fun v hv => Subtype.ext ?_
  exact Submodule.disjoint_def.1 T.range.orthogonal_disjoint v
    ((Submodule.Quotient.mk_eq_zero _).1 hv) v.2

end FurtherProofs.PropertyP
