/-
Blockwise invertible changes of a basis over a subring.
-/
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Blockwise changes of basis

Inverse matrices with entries in a subring in each block of a basis give a second basis with the
same span over the subring.

## Main results

* `GilmerMasbaum.exists_basis_of_blocks`.
-/

open Module Finset

namespace GilmerMasbaum

variable {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V] {X Y : κ → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)]
  [∀ i, DecidableEq (Y i)] in
/-- Combining by a right inverse and then by its inverse gives the vectors back. -/
private theorem sum_smul_sum_smul {α β W : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [AddCommGroup W] [Module K W] (S : Matrix α β K) (T : Matrix β α K) (hST : S * T = 1)
    (w : α → W) (x : α) : ∑ y, S x y • ∑ z, T y z • w z = w x := by
  simp only [smul_sum, smul_smul]
  refine sum_comm.trans ?_
  have h : ∀ z, ∑ y, (S x y * T y z) • w z = (1 : Matrix α α K) x z • w z := fun z => by
    rw [← sum_smul, ← hST, Matrix.mul_apply]
  simp only [h]
  rw [sum_eq_single x (fun y _ hy => by rw [Matrix.one_apply_ne hy.symm, zero_smul])
    (fun h => absurd (mem_univ x) h), Matrix.one_apply_eq, one_smul]

/-- **A blockwise unimodular change of basis.** -/
theorem exists_basis_of_blocks (O : Subring K) (b : Basis (Σ i, X i) K V)
    (M : ∀ i, Matrix (Y i) (X i) K) (N : ∀ i, Matrix (X i) (Y i) K)
    (hM : ∀ i y x, M i y x ∈ O) (hN : ∀ i x y, N i x y ∈ O) (hMN : ∀ i, M i * N i = 1)
    (hNM : ∀ i, N i * M i = 1) :
    ∃ f : Basis (Σ i, Y i) K V, (∀ i y, f ⟨i, y⟩ = ∑ x, M i y x • b ⟨i, x⟩) ∧
      Submodule.span O (Set.range f) = Submodule.span O (Set.range b) := by
  set v : (Σ i, Y i) → V := fun p => ∑ x, M p.1 p.2 x • b ⟨p.1, x⟩ with hv
  set P : V →ₗ[K] (Σ i, Y i) →₀ K :=
    b.constr K fun p => ∑ y, N p.1 p.2 y • Finsupp.single ⟨p.1, y⟩ 1 with hP
  have hback : ∀ p : Σ i, X i, ∑ y, N p.1 p.2 y • v ⟨p.1, y⟩ = b p := fun ⟨i, x⟩ =>
    sum_smul_sum_smul (N i) (M i) (hNM i) (fun z => b ⟨i, z⟩) x
  have hQP : (Finsupp.linearCombination K v).comp P = LinearMap.id := b.ext fun p => by
    simp [hP, Basis.constr_basis, hback]
  have hPQ : P.comp (Finsupp.linearCombination K v) = LinearMap.id :=
    Finsupp.lhom_ext' fun p => LinearMap.ext_ring <| by
      obtain ⟨i, y⟩ := p
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul, LinearMap.id_apply, hv, hP, map_sum, map_smul, Basis.constr_basis]
      exact sum_smul_sum_smul (M i) (N i) (hMN i) (fun z => Finsupp.single (⟨i, z⟩ : Σ i, Y i) (1 : K)) y
  set f : Basis (Σ i, Y i) K V := Basis.ofRepr (LinearEquiv.ofLinearMap P
    (Finsupp.linearCombination K v) hPQ hQP) with hf
  have hfv : ∀ p, f p = v p := fun p => by
    rw [hf]
    simp
  refine ⟨f, fun i y => hfv _, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨⟨i, y⟩, rfl⟩
    rw [hfv]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ (⟨_, hM i y x⟩ : O) (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨⟨i, x⟩, rfl⟩
    rw [← hback]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ (⟨_, hN i x y⟩ : O)
      (Submodule.subset_span ⟨_, hfv _⟩)

end GilmerMasbaum
