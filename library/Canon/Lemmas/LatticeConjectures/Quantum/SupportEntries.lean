/-
The matrix entries of an operator with support in a set of sites.
-/
import Canon.Quantum.SiteOperator
import Mathlib.Data.Finset.Piecewise

/-!
# Entries of an operator supported on a set of sites

An operator `O` on a system of sites whose support lies in a set `A` has zero matrix entries
between configurations that differ outside `A`, and its entry at two configurations that agree
outside `A` depends only on their restrictions to `A`.
-/

open Quantum (localOpOn support)

namespace LatticeConjectures

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}

/-- A site outside the support of an operator is outside some set of sites on which it acts. -/
theorem exists_localOpOn_of_notMem_support {i : X} (hi : i ∉ support O) :
    ∃ (S : Finset X) (B : Matrix (∀ j : S, L j) (∀ j : S, L j) ℂ), i ∉ S ∧ O = localOpOn S B := by
  simpa [support, and_comm] using hi

/-- The matrix entry of an operator between two configurations that differ at a site outside its
support is zero. -/
theorem entry_eq_zero_of_notMem_support {i : X} (hi : i ∉ support O) {x y : ∀ j, L j}
    (hxy : x i ≠ y i) : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y = 0 := by
  obtain ⟨S, B, hiS, rfl⟩ := exists_localOpOn_of_notMem_support hi
  simp only [localOpOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  rw [if_neg fun h => hxy (h i hiS)]

/-- Changing two configurations that agree at a site outside the support of an operator to one
common value at that site does not change the matrix entry. -/
theorem entry_update_of_notMem_support {i : X} (hi : i ∉ support O) {x y : ∀ j, L j}
    (hxy : x i = y i) (v : L i) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (Function.update x i v) (Function.update y i v) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y := by
  obtain ⟨S, B, hiS, rfl⟩ := exists_localOpOn_of_notMem_support hi
  simp only [localOpOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  have hoff : (∀ j, j ∉ S → Function.update x i v j = Function.update y i v j) ↔
      ∀ j, j ∉ S → x j = y j := by
    refine forall₂_congr fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hxy]
    · simp [hj]
  have hres : ∀ z : ∀ j, L j, (fun j : S => Function.update z i v j) = fun j : S => z j :=
    fun z => funext fun j => Function.update_of_ne
        (fun h : (j : X) = i => hiS (by rw [← h]; exact j.2)) v z
  rw [hres, hres]
  exact if_congr hoff rfl rfl

/-- An operator with support in `A` has zero matrix entries between configurations that differ
outside `A`. -/
theorem entry_eq_zero_of_support_subset {A : Set X} (hO : support O ⊆ A) {x y : ∀ j, L j}
    {i : X} (hi : i ∉ A) (hxy : x i ≠ y i) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y = 0 :=
  entry_eq_zero_of_notMem_support (fun h => hi (hO h)) hxy

/-- For an operator with support in `A`, the matrix entry at configurations `x y` that agree
outside `A` depends only on their restrictions to `A`. -/
theorem entry_congr_of_support_subset {A : Set X} (hO : support O ⊆ A) {x y x' y' : ∀ j, L j}
    (hx : ∀ i ∈ A, x i = x' i) (hy : ∀ i ∈ A, y i = y' i) (h : ∀ i, i ∉ A → x i = y i)
    (h' : ∀ i, i ∉ A → x' i = y' i) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x' y' := by
  classical
  suffices key : ∀ D : Finset X, (∀ i ∈ D, i ∉ A) →
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (D.piecewise x' x) (D.piecewise y' y) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y by
    have h1 := key (Finset.univ.filter fun i => i ∉ A) fun i hi => (Finset.mem_filter.mp hi).2
    have hpx : (Finset.univ.filter fun i => i ∉ A).piecewise x' x = x' := funext fun i => by
      by_cases hi : i ∈ A
      · simp [Finset.piecewise, hi, hx i hi]
      · simp [Finset.piecewise, hi]
    have hpy : (Finset.univ.filter fun i => i ∉ A).piecewise y' y = y' := funext fun i => by
      by_cases hi : i ∈ A
      · simp [Finset.piecewise, hi, hy i hi]
      · simp [Finset.piecewise, hi]
    rw [hpx, hpy] at h1
    exact h1.symm
  intro D hD
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hiD ih =>
    have hiA : i ∉ A := hD i (Finset.mem_insert_self i D)
    rw [Finset.piecewise_insert, Finset.piecewise_insert, ← h' i hiA,
      entry_update_of_notMem_support (fun h => hiA (hO h)) (by simp [hiD, h i hiA]),
      ih fun j hj => hD j (Finset.mem_insert_of_mem hj)]

/-- The image of a vector under an operator, component by component, through the matrix
entries of the operator. -/
theorem ofLp_apply_eq_sum_entry (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))
    (ψ : EuclideanSpace ℂ (∀ x, L x)) (x : ∀ j, L j) :
    (O ψ).ofLp x = ∑ y, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y * ψ.ofLp y := by
  conv_lhs => rw [← StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ)) O]
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

end LatticeConjectures
