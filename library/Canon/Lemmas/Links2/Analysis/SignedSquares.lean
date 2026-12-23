import Canon.Lemmas.Bordism.Torus.SymmetricFormSigns
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Non-degenerate quadratic forms as sums of squares

A non-degenerate symmetric bilinear form on a real vector space of finite dimension is in suitable
coordinates a sum of squares with signs, the negative ones first.
-/

open Module

namespace Published2.Morse

/-- Signs can be ordered by a permutation, the negative ones first. -/
theorem exists_perm_sign {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i = 1 ∨ w i = -1) :
    ∃ (m : ℕ) (σ : Equiv.Perm (Fin n)), m ≤ n ∧
      ∀ i, w (σ i) = if (i : ℕ) < m then -1 else 1 := by
  classical
  set m : ℕ := Fintype.card {i : Fin n // w i = -1} with hm
  have hmn : m ≤ n := (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
  have h1 : Fintype.card {i : Fin n // (i : ℕ) < m} = Fintype.card {i : Fin n // w i = -1} := by
    rw [Fintype.card_fin_lt_of_le hmn, hm]
  refine ⟨m, (Fintype.equivOfCardEq h1).extendSubtype, hmn, fun i => ?_⟩
  split_ifs with h
  · exact (Fintype.equivOfCardEq h1).extendSubtype_mem i h
  · exact (hw _).resolve_right ((Fintype.equivOfCardEq h1).extendSubtype_not_mem i h)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A non-degenerate symmetric bilinear form in suitable coordinates. -/
theorem exists_equiv_eq_sum_sq {B : W →L[ℝ] W →L[ℝ] ℝ} (hs : ∀ u v, B u v = B v u)
    (h : ∀ u, (∀ w, B u w = 0) → u = 0) :
    ∃ (m : ℕ) (A : W ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W))), m ≤ finrank ℝ W ∧
      ∀ w, 1 / 2 * B w w = ∑ i : Fin (finrank ℝ W),
        if (i : ℕ) < m then -A w i ^ 2 else A w i ^ 2 := by
  set e := toEuclidean (E := W)
  obtain ⟨A, s, hs', hA⟩ := HigherBord.exists_equiv_apply_eq_sum
    (B.bilinearComp (e.symm : _ →L[ℝ] W) (e.symm : _ →L[ℝ] W)) (fun a b => hs _ _)
    ((injective_iff_map_eq_zero _).2 fun a ha => (map_eq_zero_iff e.symm e.symm.injective).1
      (h _ fun w => by simpa using DFunLike.congr_fun ha (e w)))
  obtain ⟨m, σ, hm, hσ⟩ := exists_perm_sign hs'
  refine ⟨m, (e.trans A.symm).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv, hm, fun w => ?_⟩
  have h1 := hA (A.symm (e w))
  simp only [ContinuousLinearMap.bilinearComp_apply, A.apply_symm_apply] at h1
  rw [← Equiv.sum_comp σ] at h1
  refine Eq.trans (by simp) (h1.trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [hσ]
  have h2 : ((e.trans A.symm).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv) w i =
        A.symm (e w) (σ i) := by
    simp
  rw [h2]
  split_ifs <;> simp

end Published2.Morse
