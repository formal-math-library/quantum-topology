/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Last values of the powers of a raising operator

Let an operator `E` raise the eigenvalues of another one by `1`.  A space of eigenvectors has a
basis for which the last powers of `E` that do not vanish take independent values.

## Main results

* `exists_linearIndependent_pow`.
-/

noncomputable section

open Module

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In the span of independent eigenvectors `w` there are as many vectors for which the last nonzero
values of the powers of a raising operator are independent. -/
theorem exists_linearIndependent_pow {E h : End K V} {a : K}
    (hE : ∀ (μ : K) (u : V), h u = μ • u → h (E u) = (μ + 1) • E u) {r : ℕ} {w : Fin r → V}
    (hw : LinearIndependent K w) (hwa : ∀ j, h (w j) = a • w j) :
    ∃ (m : Fin r → ℕ) (u : Fin r → V), (∀ j, u j ∈ Submodule.span K (Set.range w)) ∧
      (∀ j, (E ^ (m j + 1)) (u j) = 0) ∧ LinearIndependent K fun j => (E ^ m j) (u j) := by
  set W := Submodule.span K (Set.range w) with hW
  have hWa : W ≤ h.eigenspace a := Submodule.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact End.mem_eigenspace_iff.2 (hwa j))
  have hpow (n : ℕ) : ∀ u ∈ W, (E ^ n) u ∈ h.eigenspace (a + n) := fun u hu => by
    rw [End.mem_eigenspace_iff]
    induction n with
    | zero =>
      rw [pow_zero, End.one_apply, End.mem_eigenspace_iff.1 (hWa hu), Nat.cast_zero, add_zero]
    | succ n ih => rw [pow_succ', End.mul_apply, hE _ _ ih, Nat.cast_succ, add_assoc]
  have hinj : Function.Injective fun n : ℕ => a + n := fun m n h =>
    Nat.cast_injective (add_left_cancel h)
  have hind := (End.eigenspaces_iSupIndep h).comp hinj
  let A (n : ℕ) : Submodule K V := W ⊓ LinearMap.ker (E ^ n)
  let T : Set V := {t | ∃ n, ∃ u ∈ W, (E ^ (n + 1)) u = 0 ∧ (E ^ n) u = t}
  have key (N : ℕ) : ∃ S : Submodule K V, S ≤ Submodule.span K T ∧
      S ≤ ⨆ n ∈ {n | n < N}, h.eigenspace (a + (n : ℕ)) ∧ finrank K (A N) ≤ finrank K S := by
    induction N with
    | zero =>
      refine ⟨⊥, bot_le, bot_le, ?_⟩
      have : A 0 = ⊥ := by
        refine eq_bot_iff.2 fun u hu => ?_
        have := (Submodule.mem_inf.1 hu).2
        rwa [pow_zero, LinearMap.mem_ker, End.one_apply] at this
      rw [this]
    | succ N ih =>
      obtain ⟨S, hS, hS', hle⟩ := ih
      let B := (A (N + 1)).map (E ^ N)
      have hB : B ≤ h.eigenspace (a + (N : ℕ)) := Submodule.map_le_iff_le_comap.2 fun u hu =>
        hpow N u hu.1
      have hdis : Disjoint S B := by
        have := hind.disjoint_biSup_biSup (s := {n | n < N}) (t := {N})
          (Set.disjoint_left.2 fun n (hn : n < N) (hn' : n = N) => hn.ne hn')
        exact this.mono hS' (by simpa using hB)
      refine ⟨S ⊔ B, sup_le hS ?_, sup_le (hS'.trans ?_) (hB.trans ?_), ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact Submodule.subset_span ⟨N, u, hu.1, hu.2, rfl⟩
      · exact biSup_mono fun n (hn : n < N) => hn.trans N.lt_succ_self
      · exact le_biSup (fun n : ℕ => h.eigenspace (a + (n : ℕ))) N.lt_succ_self
      · have h1 := Submodule.finrank_sup_add_finrank_inf_eq S B
        rw [hdis.eq_bot, finrank_bot, add_zero] at h1
        have h2 := LinearMap.finrank_range_add_finrank_ker ((E ^ N).domRestrict (A (N + 1)))
        rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h2
        have h3 : (LinearMap.ker (E ^ N)).comap (A (N + 1)).subtype =
            (A N).comap (A (N + 1)).subtype := by
          ext u
          exact ⟨fun hu => ⟨u.2.1, hu⟩, fun hu => hu.2⟩
        have h4 : A N ≤ A (N + 1) := inf_le_inf_left W fun u hu => by
          rw [LinearMap.mem_ker] at hu ⊢
          rw [pow_succ', End.mul_apply, hu, map_zero]
        rw [h3, (Submodule.comapSubtypeEquivOfLe h4).finrank_eq] at h2
        rw [h1]
        change finrank K B + _ = _ at h2
        omega
  obtain ⟨N, hN⟩ : ∃ N, W ≤ LinearMap.ker (E ^ N) := by
    have h1 (j : Fin r) : ∃ n, (E ^ n) (w j) = 0 := by
      by_contra! h0
      refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) h.finite_hasEigenvalue
      exact End.hasEigenvalue_of_hasEigenvector
        ⟨hpow n _ (Submodule.subset_span ⟨j, rfl⟩), h0 n⟩
    choose n hn using h1
    refine ⟨∑ j, n j, Submodule.span_le.2 ?_⟩
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      pow_add, End.mul_apply, hn, map_zero]
  obtain ⟨S, hS, -, hle⟩ := key N
  have hr : r ≤ finrank K (Submodule.span K T) := by
    refine le_trans ?_ (hle.trans (Submodule.finrank_mono hS))
    rw [show A N = W from inf_eq_left.2 hN, finrank_span_eq_card hw, Fintype.card_fin]
  obtain ⟨f, hf, -, hf'⟩ := Submodule.exists_fun_fin_finrank_span_eq K T
  choose m u hu h0 hfu using hf
  exact ⟨fun j => m (Fin.castLE hr j), fun j => u (Fin.castLE hr j), fun j => hu _, fun j => h0 _,
    by simp only [hfu]; exact hf'.comp _ (Fin.castLE_injective hr)⟩

end FurtherTheory.GinzburgKazhdan.Generation
