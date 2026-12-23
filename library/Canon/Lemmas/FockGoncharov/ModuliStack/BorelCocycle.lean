/-
Hilbert's Theorem 90 for the Borel subgroup of PGL_m.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.Conjugation
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Hilbert's Theorem 90 for the Borel subgroup of `PGL_m`

A cocycle with values in the upper triangular matrices of `PGL_m` lifts to `GL_m`, where it is
trivial for every extension of fields.

## Main results

* `FockGoncharov.exists_isUnit_map_includeRight_eq_mul`: Hilbert's Theorem 90 for `GL_n`.
* `FockGoncharov.MatrixAut.exists_map_includeRight_eq_mul`: the same for the Borel subgroup of
  `PGL_m`.
-/

open Matrix
open scoped TensorProduct MatrixGroups
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace FockGoncharov

section

variable {K L n : Type*} [Field K] [Field L] [Algebra K L] [Fintype n] [DecidableEq n]

/-- **Hilbert's Theorem 90** for `GL_n` and any extension `L` of fields of `K`: an invertible matrix
over `L ⊗ L` that satisfies the cocycle condition is `(1 ⊗ b)(b ⊗ 1)⁻¹` for an invertible matrix
`b` over `L`. -/
theorem exists_isUnit_map_includeRight_eq_mul {g : Matrix n n (L ⊗[K] L)} (hg : IsUnit g)
    (h : g.map (Algebra.TensorProduct.map (.id K L) (includeRight : L →ₐ[K] L ⊗[K] L)) =
      g.map (includeRight : L ⊗[K] L →ₐ[K] L ⊗[K] (L ⊗[K] L)) *
        g.map (Algebra.TensorProduct.map (.id K L) (includeLeft : L →ₐ[K] L ⊗[K] L))) :
    ∃ b : Matrix n n L, IsUnit b ∧
      b.map (includeRight : L →ₐ[K] L ⊗[K] L) =
        g * b.map (includeLeft : L →ₐ[K] L ⊗[K] L) := by
  classical
  let r (c : L →ₗ[K] K) (T : Type _) [AddCommGroup T] [Module K T] : L ⊗[K] T →ₗ[K] T :=
    (TensorProduct.lid K T).toLinearMap ∘ₗ c.rTensor T
  have hmul {T : Type _} [CommRing T] [Algebra K T] (c : L →ₗ[K] K) (a : T) (t : L ⊗[K] T) :
      r c T ((1 : L) ⊗ₜ[K] a * t) = a * r c T t := by
    induction t with
    | zero => simp
    | tmul a b => simp [r]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  let s : Set (n → L) := {v | ∀ i, (1 : L) ⊗ₜ[K] v i = ∑ k, g i k * (v k ⊗ₜ[K] (1 : L))}
  have hs (c : L →ₗ[K] K) (j : n) : (fun i => r c L (g i j)) ∈ s := fun i => by
    have hr (f : L →ₐ[K] L ⊗[K] L) (t : L ⊗[K] L) :
        r c (L ⊗[K] L) (Algebra.TensorProduct.map (.id K L) f t) = f (r c L t) := by
      induction t with
      | zero => simp
      | tmul a b => simp [r]
      | add a b ha hb => simp only [map_add, ha, hb]
    have := congrArg (r c (L ⊗[K] L)) (congrFun (congrFun h i) j)
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hr,
      Algebra.TensorProduct.includeRight_apply, hmul] at this
    exact this
  have hspan : Submodule.span L s = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := (Submodule.span L s).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    have h0 : Matrix.vecMul (fun i => (1 : L) ⊗ₜ[K] f fun j => if i = j then 1 else 0) g = 0 := by
      refine funext fun j => (TensorProduct.equivFinsuppOfBasisLeft
        (Module.Basis.ofVectorSpace K L)).injective (Finsupp.ext fun i => ?_)
      have h1 := hle (Submodule.subset_span (hs ((Module.Basis.ofVectorSpace K L).coord i) j))
      rw [LinearMap.mem_ker, f.pi_apply_eq_sum_univ] at h1
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply, Pi.zero_apply, map_zero, Finsupp.zero_apply]
      exact ((map_sum (r _ L) _ _).trans
        (Finset.sum_congr rfl fun x _ => (hmul _ _ _).trans (mul_comm _ _))).trans h1
    refine hf (LinearMap.ext fun v => (f.pi_apply_eq_sum_univ v).trans
      (Finset.sum_eq_zero fun i _ => ?_))
    have h1 := Matrix.vecMul_injective_of_isUnit hg (h0.trans (Matrix.zero_vecMul g).symm)
    rw [Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap K L).injective
      ((congrFun h1 i).trans (map_zero _).symm), smul_zero]
  obtain ⟨f, hfs, -, hf⟩ := Submodule.exists_fun_fin_finrank_span_eq L s
  let e : n ≃ Fin (Module.finrank L (Submodule.span L s)) := Fintype.equivFinOfCardEq
    (by rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card])
  exact ⟨.of fun i j => f (e j) i,
    Matrix.linearIndependent_cols_iff_isUnit.1 (hf.comp e e.injective),
    Matrix.ext fun i j => hfs (e j) i⟩

end

namespace MatrixAut

variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]

section

variable [NeZero m] {e : MatrixAut m R}

/-- An automorphism that keeps the upper triangular matrices fixes the first column of the first
diagonal matrix unit. -/
theorem apply_single_mul_single (he : e ∈ borel m R) :
    e (single 0 0 1) * single 0 0 1 = single 0 0 (1 : R) := by
  have ht (l : Fin m) : (e (single 0 l (1 : R))).IsUpperTriangular := (he _).2 fun i j hij =>
    single_apply_of_row_ne (Fin.pos_iff_ne_zero.1 ((Fin.zero_le j).trans_lt hij)).symm _ _ _
  have hmul (l l' : Fin m) : (e (single 0 l 1) * e (single 0 l' 1)) 0 0 =
      e (single 0 l (1 : R)) 0 0 * e (single 0 l' 1) 0 0 := by
    rw [mul_apply]
    refine Finset.sum_eq_single 0 (fun k _ hk => ?_) (by simp)
    rw [ht l' (Fin.pos_iff_ne_zero.2 hk), mul_zero]
  have h1 (l : Fin m) (hl : l ≠ 0) : e (single 0 l 1) * single 0 0 1 = 0 := by
    have h0 : e (single 0 l (1 : R)) 0 0 = 0 := by
      have := hmul 0 l
      rwa [← map_mul, single_mul_single_same, mul_one, mul_comm, ← hmul l 0, ← map_mul,
        single_mul_single_of_ne _ _ _ _ hl, map_zero] at this
    rw [mul_single_eq_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · rw [hk, h0, zero_smul]
    · rw [ht l (Fin.pos_iff_ne_zero.2 hk), zero_smul]
  have h2 : single 0 0 1 * e.symm (single 0 0 1) = e.symm (single 0 0 1) := by
    ext l j
    by_cases hl : l = 0
    · rw [hl, single_mul_apply_same, one_mul]
    · have h3 := congrArg e.symm (h1 l hl)
      rw [map_mul, e.symm_apply_apply, map_zero] at h3
      have h4 := congrFun (congrFun h3 0) j
      rw [single_mul_apply_same, one_mul] at h4
      rw [single_mul_apply_of_ne _ _ _ _ _ hl]
      exact h4.symm
  have h3 := congrArg e h2
  rwa [map_mul, e.apply_symm_apply] at h3

/-- The matrix of first columns is multiplicative on the Borel subgroup. -/
theorem columns_mul (he : e ∈ borel m R) (e' : MatrixAut m R) :
    columns (e * e') 0 0 = columns e 0 0 * columns e' 0 0 := by
  ext i j
  have h : (e (e' (single j 0 (1 : R))) * e (single 0 0 1) * single 0 0 1 :
      Matrix (Fin m) (Fin m) R) i 0 = (columns e 0 0 * columns e' 0 0) i j := by
    rw [mul_single_apply_same, mul_one, ← map_mul, mul_single_eq_sum, map_sum, Matrix.sum_apply,
      mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
      rfl
  rw [← h, mul_assoc, apply_single_mul_single he, mul_single_apply_same, mul_one]
  rfl

theorem columns_one : columns (1 : MatrixAut m R) 0 0 = 1 := by
  ext i j
  simp [columns, one_apply, single_apply, eq_comm]

theorem columns_map (f : R →+* S) (e : MatrixAut m R) :
    columns (map f e) 0 0 = (columns e 0 0).map f := by
  ext i j
  have h := congrFun (congrFun (map_apply_map f e (single j 0 1)) i) 0
  rwa [map_single, map_one] at h

end

/-- **Hilbert's Theorem 90** for the Borel subgroup of `PGL_m` and any extension `L` of fields of
`K`: a cocycle of upper triangular type over `L ⊗ L` is trivial in `PGL_m`. -/
theorem exists_map_includeRight_eq_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    {c : MatrixAut m (L ⊗[K] L)} (hc : c ∈ borel m (L ⊗[K] L))
    (h : map (Algebra.TensorProduct.map (.id K L)
        (includeRight : L →ₐ[K] L ⊗[K] L)).toRingHom c =
      map (includeRight : L ⊗[K] L →ₐ[K] L ⊗[K] (L ⊗[K] L)).toRingHom c *
        map (Algebra.TensorProduct.map (.id K L)
          (includeLeft : L →ₐ[K] L ⊗[K] L)).toRingHom c) :
    ∃ b : MatrixAut m L, map (includeRight : L →ₐ[K] L ⊗[K] L).toRingHom b =
      c * map (includeLeft : L →ₐ[K] L ⊗[K] L).toRingHom b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, AlgEquiv.ext fun _ => Subsingleton.elim _ _⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hu : columns c 0 0 * columns c⁻¹ 0 0 = 1 := by
    rw [← columns_mul hc, mul_inv_cancel, columns_one]
  let g : GL (Fin m) (L ⊗[K] L) := ⟨columns c 0 0, columns c⁻¹ 0 0, hu, mul_eq_one_comm.1 hu⟩
  have h1 := congrArg (columns · 0 0) h
  rw [columns_mul (map_mem_borel _ hc), columns_map, columns_map, columns_map] at h1
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := exists_isUnit_map_includeRight_eq_mul (K := K) g.isUnit h1
  refine ⟨conj b, ?_⟩
  rw [map_conj, map_conj, eq_conj_of_mul_eq (e := c) (g := g) (mul_columns c 0 0), ← map_mul]
  exact congrArg conj (Units.ext hb)

end MatrixAut

end FockGoncharov
