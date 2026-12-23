/-
Generalised kernels of sums of operators.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Generalised kernels

The generalised kernel of an operator that is a sum of operators on parts of the space is the sum of
their generalised kernels.

## Main results

* `LaszloTheta.finrank_maxGenEigenspace_eq_sum`.
-/

open Module

namespace LaszloTheta

variable {k Y : Type*} [Field k] [AddCommGroup Y] [Module k Y]

/-- A map that commutes with operators keeps their generalised kernels. -/
theorem map_mem_maxGenEigenspace {Z : Type*} [AddCommGroup Z] [Module k Z] {B : End k Y}
    {C : End k Z} {P : Y →ₗ[k] Z} (hP : ∀ y, C (P y) = P (B y)) {y : Y}
    (hy : y ∈ B.maxGenEigenspace 0) : P y ∈ C.maxGenEigenspace 0 := by
  have h1 : ∀ n y, (C ^ n) (P y) = P ((B ^ n) y) := fun n => by
    induction n with
    | zero => exact fun y => rfl
    | succ n ih => exact fun y => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, hP, ih]
  rw [End.mem_maxGenEigenspace] at hy ⊢
  obtain ⟨n, hn⟩ := hy
  refine ⟨n, ?_⟩
  rw [zero_smul, sub_zero] at hn ⊢
  rw [h1, hn, map_zero]

/-- **The generalised kernel of a sum of operators.** -/
theorem finrank_maxGenEigenspace_eq_sum [FiniteDimensional k Y] {J : Type*} [Fintype J]
    {Z : J → Type*} [∀ j, AddCommGroup (Z j)] [∀ j, Module k (Z j)]
    [∀ j, FiniteDimensional k (Z j)] {P : ∀ j, Y →ₗ[k] Z j} {E : ∀ j, Z j →ₗ[k] Y} {B : End k Y}
    {C : ∀ j, End k (Z j)} (hP : ∀ j y, C j (P j y) = P j (B y))
    (hE : ∀ j z, B (E j z) = E j (C j z)) (hPE : ∀ j z, P j (E j z) = z)
    (hPE' : ∀ i j, i ≠ j → ∀ z, P i (E j z) = 0) (hsum : ∀ y, ∑ j, E j (P j y) = y) :
    finrank k (B.maxGenEigenspace 0) = ∑ j, finrank k ((C j).maxGenEigenspace 0) := by
  let F : B.maxGenEigenspace 0 →ₗ[k] ∀ j, (C j).maxGenEigenspace 0 :=
    LinearMap.pi fun j => (P j).restrict fun y hy => map_mem_maxGenEigenspace (hP j) hy
  rw [← Module.finrank_pi_fintype]
  refine (LinearEquiv.ofBijective F ⟨?_, fun z => ?_⟩).finrank_eq
  · refine (injective_iff_map_eq_zero F).2 fun y hy => Subtype.ext ?_
    rw [← hsum y.1]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : P j y.1 = 0 := congrArg Subtype.val (congrFun hy j)
    rw [h1, map_zero]
  · refine ⟨⟨∑ j, E j (z j).1, Submodule.sum_mem _ fun j _ =>
      map_mem_maxGenEigenspace (hE j) (z j).2⟩, funext fun i => Subtype.ext ?_⟩
    change P i (∑ j, E j (z j).1) = (z i).1
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj => hPE' i j hj.symm _) fun h =>
      absurd (Finset.mem_univ i) h, hPE]

end LaszloTheta
