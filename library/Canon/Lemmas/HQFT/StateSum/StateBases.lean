/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Reps
import Canon.Lemmas.StateSum.CornerFrame

/-!
# The states below the ranks are bases

The dual pairs of representatives have as many members as the dimension of their spaces, so they
are dual bases, and the finite model has the states below the rank as bases.

## Main results

* `HQFT.StateSum.Reps.isStateBases_model`: the states of the model below the ranks are dual
  bases.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork
open _root_.StateSum (tracePairing scalarTraceForm)

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum

/-- A dual pair with as many members as the dimension pairs by the unit matrix. -/
theorem apply_eq_ite_of_isDualPair {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : X →ₗ[k] Y →ₗ[k] k} {b : ι → X} {b' : ι → Y} (h : IsDualPair p b b')
    (hc : Fintype.card ι = Module.finrank k X) (i j : ι) :
    p (b i) (b' j) = if i = j then 1 else 0 := by
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank (b := b) (fun x _ => by
    rw [← h.1 x]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)) hc
  have h1 : ∑ m, (p (b i) (b' m) - if i = m then 1 else 0) • b m = 0 := by
    simp [sub_smul, Finset.sum_sub_distrib, h.1 (b i)]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h1 j)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- **The states of the model below the ranks are dual bases.** -/
theorem Reps.isStateBases_model (R : Reps k γ) {F : Finset G} {N : ℕ}
    (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N) :
    _root_.StateSum.IsStateBases (_root_.StateSum.Graded.label R.S F)
      (fun a b c (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F c) i)
      (fun a b c (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F c) i)
      (scalarTraceForm k)
      fun a b c => Finset.univ.filter fun i : Fin N =>
        (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c) where
  isDualPair a b c := by
    set a' := R.incl F a
    set b' := R.incl F b
    set c' := R.incl F c
    obtain ⟨h₁, h₂⟩ := R.isDualPair_cutoff (hN a b c)
    have key : ∀ {V : Type v₁} [AddCommGroup V] (g : Fin N → V),
        (∀ i : Fin N, R.rank a' b' c' ≤ i → g i = 0) →
        ∑ i : {i // i ∈ Finset.univ.filter fun i : Fin N => (i : ℕ) < R.rank a' b' c'}, g i =
          ∑ i, g i := fun g hg => by
      rw [Finset.sum_coe_sort _ g]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
        hg i (by simpa using hi)
    refine ⟨fun x => (key (fun i => tracePairing (scalarTraceForm k) _ _ x (R.B' a' b' c' i) •
      R.B a' b' c' i) fun i hi => by simp [R.B_eq_zero a' b' c' i hi]).trans (h₁ x),
      fun y => (key (fun i => tracePairing (scalarTraceForm k) _ _ (R.B a' b' c' i) y •
        R.B' a' b' c' i) fun i hi => by simp [R.B'_eq_zero a' b' c' i hi]).trans (h₂ y)⟩
  tr_comp a b c i hi j hj := by
    have h := R.isDualPair (R.incl F a) (R.incl F b) (R.incl F c)
    rw [tracePairing_sphericalTrace] at h
    have h1 := apply_eq_ite_of_isDualPair h (Fintype.card_fin _)
      ⟨i, (Finset.mem_filter.1 hi).2⟩ ⟨j, (Finset.mem_filter.1 hj).2⟩
    exact h1.trans (by simp [Fin.ext_iff])

end HQFT.StateSum

end
