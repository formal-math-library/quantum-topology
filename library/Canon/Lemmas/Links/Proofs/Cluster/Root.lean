/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.FiniteType.RootLattice
import Canon.Lemmas.RootSystem.RootSum
import Mathlib.LinearAlgebra.RootSystem.OfBilinear

/-!
# Roots of a positive definite symmetrized Cartan matrix

A positive definite symmetrized Cartan matrix `Cluster.PosCartan` is a Cartan datum of finite type,
and its roots, the integer vectors of positive square that divides twice the pairing with each
fundamental weight, are the conjugates of the simple roots under the Weyl group.

Every root is a reflective vector of the root lattice, but a reflective vector need not be a root:
in type `A₁` twice the simple root has the square `8`, which divides twice its pairing `4` with the
simple root.

## Main declarations

* `Published.Links.Root.equivFiniteType`: positive definite symmetrized Cartan matrices are Cartan
  data of finite type.
* `Published.Links.Root.isRoot_iff`: the two descriptions of the roots agree.
* `Published.Links.Root.isReflective_of_isRoot`, `Published.Links.Root.exists_isReflective`: roots
  and reflective vectors.
-/

namespace Published.Links.Root

open Cluster Finset QuantumGroup

variable {ι : Type*} [Fintype ι]

/-- Positive definite symmetrized Cartan matrices are the Cartan data of finite type. -/
def equivFiniteType : PosCartan ι ≃ {C : CartanDatum ι // C.IsFiniteType} where
  toFun M := ⟨⟨M.A, fun i => (M.d i).toNat, M.diag, M.offDiag,
      fun i => by have := M.d_pos i; omega, fun i j => by
        rw [Int.toNat_of_nonneg (M.d_pos i).le, Int.toNat_of_nonneg (M.d_pos j).le, M.symm]⟩,
    fun x hx => by
      refine (M.posDef x hx).trans_eq (sum_congr rfl fun i _ => ?_)
      rw [CartanDatum.toWeight_eq_mulVec, Int.toNat_of_nonneg (M.d_pos i).le]
      rfl⟩
  invFun C := ⟨C.1.cartan, fun i => C.1.d i, C.1.cartan_diag, C.1.cartan_nonpos,
    fun i => by exact_mod_cast C.1.d_pos i, C.1.symm, fun x hx => by
      refine (C.2 x hx).trans_eq (sum_congr rfl fun i _ => ?_)
      rw [CartanDatum.toWeight_eq_mulVec]
      rfl⟩
  left_inv M := by
    obtain ⟨A, d, _, _, hd, _, _⟩ := M
    have : (fun i => ((d i).toNat : ℤ)) = d := funext fun i => Int.toNat_of_nonneg (hd i).le
    simp only [this]
  right_inv C := by simp

variable (M : PosCartan ι)

/-- The weight of a lattice vector is given by the simple coroots. -/
theorem toWeight_apply (v : ι → ℤ) (i : ι) :
    (equivFiniteType M).1.toWeight v i = M.coroot i v := by
  rw [CartanDatum.toWeight_eq_mulVec]
  rfl

/-- The reflections of the root lattice of the Cartan datum are the simple reflections. -/
theorem rootReflection_eq [DecidableEq ι] (i : ι) (v : ι → ℤ) :
    (equivFiniteType M).1.rootReflection i v = M.refl i v := by
  rw [CartanDatum.rootReflection, toWeight_apply]
  rfl

variable {M}

/-- A positive root in the sense of the lattice is conjugate to a simple root. -/
theorem mem_roots_of_isPosVec (n : ℕ) {v : ι → ℤ} (h : M.IsRoot v) (hp : IsPosVec v)
    (hn : ∑ i, v i < n) : v ∈ (equivFiniteType M).1.roots := by
  classical
  induction n generalizing v with
  | zero => exact absurd hn (not_lt.2 (sum_nonneg fun i _ => hp.1 i))
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < M.coroot i v := by
      by_contra! hc
      exact (M.form_self_pos h.ne_zero).not_ge (sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hp.1 i)
          (mul_nonpos_of_nonneg_of_nonpos (M.d_pos i).le (hc i)))
    rcases eq_or_ne v (PosCartan.simpleRoot ι i) with rfl | hv
    · exact CartanDatum.single_mem_roots _ i
    have hs : ∑ p, M.refl i v p = (∑ p, v p) - M.coroot i v := by
      simp [PosCartan.refl_apply, PosCartan.simpleRoot, Pi.single_apply, sum_sub_distrib]
    have := CartanDatum.rootReflection_mem_roots _ i
      (ih (h.refl i) (h.isPosVec_refl hp hv) (by push_cast at hn; omega))
    rwa [rootReflection_eq, PosCartan.refl_refl] at this

variable (M)

/-- The roots `Cluster.PosCartan.IsRoot` of a positive definite symmetrized Cartan matrix are the
roots `QuantumGroup.CartanDatum.roots` of its Cartan datum: a vector of the root lattice whose
square is positive and divides twice its pairing with each fundamental weight is conjugate to a
simple root under the Weyl group, and conversely. -/
theorem isRoot_iff (v : ι → ℤ) : M.IsRoot v ↔ v ∈ (equivFiniteType M).1.roots := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h.isPosVec_or_isNegVec with hp | hn
    · exact mem_roots_of_isPosVec ((∑ i, v i).toNat + 1) h hp (by push_cast; omega)
    · rw [← neg_neg v]
      exact CartanDatum.neg_mem_roots
        (mem_roots_of_isPosVec ((∑ i, (-v) i).toNat + 1) h.neg hn (by push_cast; omega))
  · refine CartanDatum.roots_induction _ M.isRoot_simpleRoot (fun i β _ hβ => ?_) h
    rw [rootReflection_eq]
    exact hβ.refl i

/-- The symmetric bilinear form of the root lattice. -/
def bilin : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ M.form (fun x y z => by simpa using M.add_smul_form x z y 1)
    (fun c x y => by simpa [PosCartan.form] using M.add_smul_form 0 y x c)
    (fun x y z => by simpa using M.form_add_smul x y z 1)
    (fun c x y => by simpa [PosCartan.form] using M.form_add_smul x 0 y c)

variable {M}

/-- A root is a reflective vector of the root lattice. -/
theorem isReflective_of_isRoot {v : ι → ℤ} (h : M.IsRoot v) : (bilin M).IsReflective v :=
  ⟨.of_ne_zero h.1.ne', h.dvd_form⟩

/-- A reflective vector of the root lattice need not be a root: twice the simple root of type
`A₁` is not. -/
theorem exists_isReflective :
    ∃ (M : PosCartan (Fin 1)) (v : Fin 1 → ℤ), (bilin M).IsReflective v ∧ ¬ M.IsRoot v := by
  let M : PosCartan (Fin 1) :=
    { A := !![2]
      d := 1
      diag := by simp
      offDiag := fun i j h => absurd (Subsingleton.elim i j) h
      d_pos := by simp
      symm := by simp
      posDef := fun x hx => by
        have h : 0 < x 0 * x 0 := mul_self_pos.2 fun h => hx (funext fun i => by
          rwa [Subsingleton.elim i 0])
        simpa [mul_left_comm] using h }
  have hM (x y : Fin 1 → ℤ) : M.form x y = 2 * x 0 * y 0 := by
    simp [M, PosCartan.form, PosCartan.coroot]
    ring
  refine ⟨M, fun _ => 2, ⟨.of_ne_zero ?_, fun y => ?_⟩, fun h => ?_⟩
  · simp [bilin, hM]
  · exact ⟨y 0, by simp [bilin, hM]; ring⟩
  · have := h.2 0
    rw [hM] at this
    norm_num [M] at this

end Published.Links.Root
