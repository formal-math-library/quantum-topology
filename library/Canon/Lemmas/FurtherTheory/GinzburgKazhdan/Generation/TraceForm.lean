/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.Lie.DualCharacter
import Mathlib.LinearAlgebra.Lagrange

/-!
# Invariant forms from traces

Let a subalgebra `p` of a Lie algebra act on a space and preserve the image of an idempotent `P`.
The trace of `P` times a product of operators is an invariant form on `p`.  For a graded space it
depends on the parts of degree zero alone.

## Main statements

* `exists_traceForm`: the invariant form.
* `trace_mul_add_pow`: operators of positive degree do not change the traces of powers.
* `exists_spectral_projection`: the projection on an eigenspace.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

section Eigenspaces

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If eigenvectors from given subspaces span the space, they span every eigenspace. -/
theorem eigenspace_le_iSup {T : End K V} {W : ι → Submodule K V} {c : ι → K}
    (hW : ∀ i, W i ≤ T.eigenspace (c i)) (htop : ⨆ i, W i = ⊤) (a : K) :
    T.eigenspace a ≤ ⨆ (i) (_ : c i = a), W i := by
  intro x hx
  have hle : (⊤ : Submodule K V) ≤
      (⨆ (i) (_ : c i = a), W i) ⊔ ⨆ (a') (_ : a' ≠ a), T.eigenspace a' := by
    rw [← htop]
    refine iSup_le fun i => ?_
    by_cases h : c i = a
    · exact (le_iSup₂ (f := fun i (_ : c i = a) => W i) i h).trans le_sup_left
    · exact ((hW i).trans (le_iSup₂ (f := fun a' (_ : a' ≠ a) => T.eigenspace a') (c i) h)).trans
        le_sup_right
  obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 (hle (Submodule.mem_top (x := x)))
  have hua : u ∈ T.eigenspace a :=
    (iSup₂_le (a := T.eigenspace a) fun i (h : c i = a) => h ▸ hW i) hu
  rw [Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep a) u'
    ((Submodule.add_mem_iff_right _ hua).1 hx) hu', add_zero]
  exact hu

end Eigenspaces

section Form

variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]

/-- Let a subalgebra act on a space and preserve the image of an idempotent.  The trace of products
on this image is an invariant form on the subalgebra. -/
theorem exists_traceForm (p : LieSubalgebra K L) {B : L →ₗ[K] End K V}
    (hB : ∀ z ∈ p, ∀ y ∈ p, B ⁅z, y⁆ = B z * B y - B y * B z) {P : End K V} (hP : P * P = P)
    (hPB : ∀ z ∈ p, P * B z * P = B z * P) (n : ℕ) :
    ∃ φ : MultilinearMap K (fun _ : Fin n => L) K,
      (∀ z ∈ p, ∀ y : Fin n → L, (∀ i, y i ∈ p) → ∑ i, φ (Function.update y i ⁅z, y i⁆) = 0) ∧
      ∀ y, (φ fun _ => y) = LinearMap.trace K V (P * B y ^ n) := by
  let φ : MultilinearMap K (fun _ : Fin n => L) K :=
    (LinearMap.trace K V ∘ₗ LinearMap.mulLeft K P).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin K n (End K V)).compLinearMap fun _ => B)
  have hφ : ∀ y, φ y = LinearMap.trace K V (P * (List.ofFn fun i => B (y i)).prod) := fun y => rfl
  refine ⟨φ, fun z hz y hy => ?_, fun y => ?_⟩
  · have h1 : ∀ i, (fun j => B (Function.update y i ⁅z, y i⁆ j)) =
        Function.update (fun j => B (y j)) i ⁅B z, B (y i)⁆ := fun i => by
      funext j
      rw [LieRing.of_associative_ring_bracket, ← hB z hz _ (hy i)]
      exact Function.apply_update (fun _ => B) y i _ j
    have h0 := (LieHom.id : End K V →ₗ⁅K⁆ End K V).sum_prod_ofFn_update (B z) fun j => B (y j)
    simp only [LieHom.id_apply] at h0
    simp only [hφ, h1]
    rw [← map_sum, ← Finset.mul_sum, h0]
    set Y := (List.ofFn fun i => B (y i)).prod with hY
    have hYP : P * Y * P = Y * P := by
      refine List.prod_induction (fun X => P * X * P = X * P) (fun X X' h h' => ?_)
        (by rw [mul_one, hP, one_mul]) fun X hX => ?_
      · calc P * (X * X') * P = P * X * (X' * P) := by simp only [mul_assoc]
          _ = P * X * P * (X' * P) := by rw [← h']; simp only [← mul_assoc, mul_assoc _ P P, hP]
          _ = X * (P * X' * P) := by rw [h]; simp only [mul_assoc]
          _ = X * X' * P := by rw [h', mul_assoc]
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
        exact hPB _ (hy i)
    have h2 : LinearMap.trace K V (P * (B z * Y)) = LinearMap.trace K V (B z * P * Y) := by
      rw [LinearMap.trace_mul_comm, mul_assoc, ← hYP, ← mul_assoc, ← mul_assoc,
        LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc, hPB z hz]
    have h3 : LinearMap.trace K V (P * (Y * B z)) = LinearMap.trace K V (B z * P * Y) := by
      rw [LinearMap.trace_mul_comm, mul_assoc, LinearMap.trace_mul_comm]
    rw [mul_sub, map_sub, h2, h3, sub_self]
  · rw [hφ, List.ofFn_const, List.prod_replicate]

end Form

section Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The product of operators adds their degrees. -/
theorem gradedPart_mul_le {D : End K V} {S T U : Set ℤ} (h : ∀ m ∈ S, ∀ n ∈ T, m + n ∈ U) :
    gradedPart (K := K) D S * gradedPart (K := K) D T ≤ gradedPart (K := K) D U := by
  simp only [gradedPart, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun n hn => iSup₂_le fun m hm => (Submodule.mul_le.2 fun X hX Y hY => ?_).trans
    (le_iSup₂ (f := fun k (_ : k ∈ U) => (ad K (End K V) D).eigenspace ((k : ℤ) : K)) (m + n)
      (h m hm n hn))
  rw [End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket] at hX hY ⊢
  rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← hX, ← mul_smul_comm, ← hY]
  noncomm_ring

/-- Operators of positive degree have trace zero. -/
theorem trace_eq_zero_of_mem_gradedPart [CharZero K] {D X : End K V}
    (hX : X ∈ gradedPart (K := K) D {n | 0 < n}) : LinearMap.trace K V X = 0 := by
  suffices gradedPart (K := K) D {n | 0 < n} ≤ LinearMap.ker (LinearMap.trace K V) from this hX
  refine iSup₂_le fun n (hn : 0 < n) X hX => ?_
  rw [End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket] at hX
  have h := congrArg (LinearMap.trace K V) hX
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (Int.cast_ne_zero.2 hn.ne')

/-- Adding an operator of positive degree does not change the traces of the powers of an operator of
degree zero. -/
theorem trace_mul_add_pow [CharZero K] {D P X Y : End K V} (hP : P ∈ gradedPart (K := K) D {0})
    (hX : X ∈ gradedPart (K := K) D {0}) (hY : Y ∈ gradedPart (K := K) D {n | 0 < n}) (n : ℕ) :
    LinearMap.trace K V (P * (X + Y) ^ n) = LinearMap.trace K V (P * X ^ n) := by
  have hzero : gradedPart (K := K) D {0} * gradedPart (K := K) D {n | 0 < n} ≤
      gradedPart (K := K) D {n | 0 < n} :=
    gradedPart_mul_le (by rintro _ rfl n hn; rwa [zero_add])
  suffices h : P * (X + Y) ^ n - P * X ^ n ∈ gradedPart (K := K) D {n | 0 < n} by
    rw [← sub_eq_zero, ← map_sub, trace_eq_zero_of_mem_gradedPart h]
  rw [← mul_sub]
  refine hzero (Submodule.mul_mem_mul hP ?_)
  have hX' : ∀ n : ℕ, X ^ n ∈ gradedPart (K := K) D {0} := fun n => by
    induction n with
    | zero =>
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem rfl ?_)
      rw [pow_zero, End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket, mul_one,
        one_mul, sub_self, Int.cast_zero, zero_smul]
    | succ n ih =>
      rw [pow_succ]
      exact gradedPart_mul_le (by rintro _ rfl _ rfl; rfl) (Submodule.mul_mem_mul ih hX)
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (X + Y) ^ (n + 1) - X ^ (n + 1) =
        ((X + Y) ^ n - X ^ n) * X + ((X + Y) ^ n - X ^ n) * Y + X ^ n * Y := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [h]
    refine add_mem (add_mem ?_ ?_) (hzero (Submodule.mul_mem_mul (hX' n) hY))
    · exact gradedPart_mul_le (by rintro n hn _ rfl; rwa [add_zero]) (Submodule.mul_mem_mul ih hX)
    · exact gradedPart_mul_le (fun _ hm _ hn => add_pos (α := ℤ) hm hn)
        (Submodule.mul_mem_mul ih hY)

/-- The spectral projection of an operator on an eigenspace is a polynomial in it. -/
theorem exists_spectral_projection [FiniteDimensional K V] (T : End K V) (c : K) :
    ∃ q : Polynomial K, (∀ v, T v = c • v → Polynomial.aeval T q v = v) ∧
      ∀ a ≠ c, ∀ v, T v = a • v → Polynomial.aeval T q v = 0 := by
  classical
  set s := insert c T.finite_hasEigenvalue.toFinset with hs
  refine ⟨Lagrange.basis s id c, fun v hv => ?_, fun a ha v hv => ?_⟩
  · rw [End.aeval_apply_of_mem_apply_eq_smul hv]
    exact (congrArg (· • v) (Lagrange.eval_basis_self Function.injective_id.injOn
      (Finset.mem_insert_self c _))).trans (one_smul K v)
  · rcases eq_or_ne v 0 with rfl | hv0
    · exact map_zero _
    have hmem : a ∈ s := Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2
      (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 hv, hv0⟩))
    rw [End.aeval_apply_of_mem_apply_eq_smul hv]
    exact (congrArg (· • v) (Lagrange.eval_basis_of_ne (v := id) ha.symm hmem)).trans
      (zero_smul K v)

/-- The parabolic subalgebra of `θ` preserves the highest eigenspace of `θ`. -/
theorem apply_mem_eigenspace {L : Type*} [LieRing L] [LieAlgebra K L] {ρ : L →ₗ⁅K⁆ End K V} {θ : L}
    {c : K} (hc : ∀ m : ℤ, 0 < m → (ρ θ).eigenspace (c + m) = ⊥) {v : V}
    (hv : v ∈ (ρ θ).eigenspace c) {x : L} (hx : x ∈ parabolic (K := K) θ) :
    ρ x v ∈ (ρ θ).eigenspace c := by
  suffices (parabolic (K := K) θ).toSubmodule ≤
      ((ρ θ).eigenspace c).comap ((ρ : L →ₗ[K] End K V).flip v) from this hx
  refine iSup₂_le fun m (hm : 0 ≤ m) x hx => ?_
  have h1 : ρ ⁅θ, x⁆ = ρ θ * ρ x - ρ x * ρ θ := LieHom.map_lie _ _ _
  rw [show ⁅θ, x⁆ = (m : K) • x from End.mem_eigenspace_iff.1 hx, map_smul] at h1
  have h2 : ρ x v ∈ (ρ θ).eigenspace (c + m) := by
    have h2 := LinearMap.congr_fun h1 v
    rw [LinearMap.smul_apply, LinearMap.sub_apply, End.mul_apply, End.mul_apply,
      End.mem_eigenspace_iff.1 hv, map_smul, eq_sub_iff_add_eq] at h2
    rw [End.mem_eigenspace_iff, ← h2, add_comm c, add_smul]
  change ρ x v ∈ (ρ θ).eigenspace c
  rcases hm.eq_or_lt with rfl | hm
  · rwa [Int.cast_zero, add_zero] at h2
  · rw [hc m hm, Submodule.mem_bot] at h2
    rw [h2]
    exact zero_mem _

end Operators

end FurtherTheory.GinzburgKazhdan.Generation
