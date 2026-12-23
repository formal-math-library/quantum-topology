/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CharacterTwist
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The parts of a class for a central element that acts trivially

A central element of a group that acts trivially on an algebra decomposes each equivariant
idempotent over the algebra by its generalized eigenspaces.  This gives the part of a class for a
set of eigenvalues.  Multiplication by a character moves the eigenvalues, so it fixes no class
but zero if the character has infinite order at the central element.

## Main definitions

* `KTheory.spectralPart`: the projection on the generalized eigenspaces with given eigenvalues.
* `KTheory.partClass`: the part of a class for given eigenvalues.

## Main results

* `KTheory.spectralPart_mul`: the projections commute with intertwiners.
* `KTheory.partClass_twistClass`: the parts of a class times a character.
* `KTheory.eq_zero_of_twistClass_eq`: a class fixed by a character of infinite order is zero.
-/

noncomputable section

open Matrix Module

namespace KTheory

section Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The generalized eigenspaces of a complex matrix. -/
abbrev genSpace (T : Matrix ι ι ℂ) : ℂ → Submodule ℂ (ι → ℂ) :=
  End.maxGenEigenspace (toLin' T)

/-- The generalized eigenspaces of a matrix with eigenvalues in a set and those with the other
eigenvalues are complements. -/
theorem isCompl_iSup_maxGenEigenspace (Λ : Set ℂ) (T : Matrix ι ι ℂ) :
    IsCompl (⨆ μ ∈ Λ, genSpace T μ)
      (⨆ μ ∈ Λᶜ, genSpace T μ) := by
  refine ⟨(End.independent_maxGenEigenspace (toLin' T)).disjoint_biSup_biSup disjoint_compl_right,
    codisjoint_iff.2 ?_⟩
  rw [← iSup_union, Set.union_compl_self, iSup_univ]
  exact (End.iSup_maxGenEigenspace_eq_top (toLin' T))

/-- The projection on the generalized eigenspaces of a matrix with eigenvalues in a set, along the
others. -/
def spectralPart (Λ : Set ℂ) (T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (Submodule.projection _ _ (isCompl_iSup_maxGenEigenspace Λ T))

variable {Λ : Set ℂ} {T : Matrix ι ι ℂ} {T' : Matrix κ κ ℂ}

/-- The projection fixes the generalized eigenspaces with eigenvalues in the set. -/
theorem spectralPart_mulVec_of_mem {μ : ℂ} (hμ : μ ∈ Λ) {v : ι → ℂ}
    (hv : v ∈ genSpace T μ) : spectralPart Λ T *ᵥ v = v := by
  rw [spectralPart, ← toLin'_apply, toLin'_toMatrix']
  exact Submodule.projection_apply_left (isCompl_iSup_maxGenEigenspace Λ T)
    ⟨v, Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hv)⟩

/-- The projection kills the other generalized eigenspaces. -/
theorem spectralPart_mulVec_of_notMem {μ : ℂ} (hμ : μ ∉ Λ) {v : ι → ℂ}
    (hv : v ∈ genSpace T μ) : spectralPart Λ T *ᵥ v = 0 := by
  rw [spectralPart, ← toLin'_apply, toLin'_toMatrix']
  exact Submodule.projection_apply_right (isCompl_iSup_maxGenEigenspace Λ T)
    ⟨v, Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hv)⟩

omit [Fintype κ] [DecidableEq κ] in
/-- Matrices that agree on the generalized eigenspaces are equal. -/
theorem ext_maxGenEigenspace {A B : Matrix κ ι ℂ} (T : Matrix ι ι ℂ)
    (h : ∀ μ, ∀ v ∈ genSpace T μ, A *ᵥ v = B *ᵥ v) : A = B := by
  refine toLin'.injective (LinearMap.ext fun v => ?_)
  have hv : v ∈ ⨆ μ, genSpace T μ :=
    (End.iSup_maxGenEigenspace_eq_top (toLin' T)) ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv => exact h μ v hv
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

/-- **The projection commutes with intertwiners.** -/
theorem spectralPart_mul {u : Matrix κ ι ℂ} (hu : T' * u = u * T) :
    spectralPart Λ T' * u = u * spectralPart Λ T := by
  refine ext_maxGenEigenspace T fun μ v hv => ?_
  have hv' : u *ᵥ v ∈ genSpace T' μ := by
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace (toLin' T) μ v).1 hv
    refine (End.mem_maxGenEigenspace (toLin' T') μ _).2 ⟨k, ?_⟩
    have hc : ∀ (k : ℕ) (v : ι → ℂ), ((toLin' T' - μ • 1) ^ k) (u *ᵥ v) =
        u *ᵥ (((toLin' T - μ • 1) ^ k) v) := fun k => by
      induction k with
      | zero => exact fun v => rfl
      | succ k ih =>
        intro v
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
        congr 1
        simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hu]
    rw [hc, hk, mulVec_zero]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases hμ : μ ∈ Λ
  · rw [spectralPart_mulVec_of_mem hμ hv, spectralPart_mulVec_of_mem hμ hv']
  · rw [spectralPart_mulVec_of_notMem hμ hv, spectralPart_mulVec_of_notMem hμ hv', mulVec_zero]

/-- The projection is idempotent. -/
theorem isIdempotentElem_spectralPart (Λ : Set ℂ) (T : Matrix ι ι ℂ) :
    IsIdempotentElem (spectralPart Λ T) :=
  ext_maxGenEigenspace T fun μ v hv => by
    rw [← mulVec_mulVec]
    by_cases hμ : μ ∈ Λ
    · rw [spectralPart_mulVec_of_mem hμ hv, spectralPart_mulVec_of_mem hμ hv]
    · rw [spectralPart_mulVec_of_notMem hμ hv, mulVec_zero]

/-- The projection is the identity if the set contains all eigenvalues. -/
theorem spectralPart_eq_one (h : ∀ μ ∉ Λ, genSpace T μ = ⊥) :
    spectralPart Λ T = 1 :=
  ext_maxGenEigenspace T fun μ v hv => by
    rw [one_mulVec]
    by_cases hμ : μ ∈ Λ
    · exact spectralPart_mulVec_of_mem hμ hv
    · rw [h μ hμ, Submodule.mem_bot] at hv
      rw [hv, mulVec_zero]

/-- The projection is zero if the set contains no eigenvalue. -/
theorem spectralPart_eq_zero (h : ∀ μ ∈ Λ, genSpace T μ = ⊥) :
    spectralPart Λ T = 0 :=
  ext_maxGenEigenspace T fun μ v hv => by
    rw [zero_mulVec]
    by_cases hμ : μ ∈ Λ
    · rw [h μ hμ, Submodule.mem_bot] at hv
      rw [hv, mulVec_zero]
    · exact spectralPart_mulVec_of_notMem hμ hv

/-- The projection of a multiple of a matrix. -/
theorem spectralPart_smul (c : ℂ) :
    spectralPart Λ (c • T) = spectralPart ((c * ·) ⁻¹' Λ) T := by
  refine ext_maxGenEigenspace T fun μ v hv => ?_
  have hv' : v ∈ genSpace (c • T) (c * μ) := by
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace (toLin' T) μ v).1 hv
    refine (End.mem_maxGenEigenspace (toLin' (c • T)) _ _).2 ⟨k, ?_⟩
    have h : (toLin' (c • T) - (c * μ) • 1 : End ℂ (ι → ℂ)) = c • (toLin' T - μ • 1) := by
      rw [smul_sub, smul_smul, map_smul]
    rw [h, smul_pow, LinearMap.smul_apply, hk, smul_zero]
  by_cases hμ : c * μ ∈ Λ
  · rw [spectralPart_mulVec_of_mem hμ hv', spectralPart_mulVec_of_mem (Λ := (c * ·) ⁻¹' Λ) hμ hv]
  · rw [spectralPart_mulVec_of_notMem hμ hv',
      spectralPart_mulVec_of_notMem (Λ := (c * ·) ⁻¹' Λ) hμ hv]

/-- The projection of a matrix with renamed indices. -/
theorem spectralPart_submatrix (e : κ ≃ ι) :
    spectralPart Λ (T.submatrix e e) = (spectralPart Λ T).submatrix e e := by
  have h := spectralPart_mul (Λ := Λ) (T := T) (T' := T.submatrix e e)
    (u := (1 : Matrix ι ι ℂ).submatrix e (Equiv.refl ι)) (by
      rw [mul_submatrix_one, one_submatrix_mul, submatrix_submatrix]
      exact Matrix.ext fun i j => by simp)
  rw [mul_submatrix_one, one_submatrix_mul] at h
  exact Matrix.ext fun i j => by simpa using congrFun (congrFun h i) (e j)

/-- The projection of a block diagonal matrix. -/
theorem spectralPart_fromBlocks :
    spectralPart Λ (fromBlocks T 0 0 T') =
      fromBlocks (spectralPart Λ T) 0 0 (spectralPart Λ T') := by
  have hl := spectralPart_mul (Λ := Λ) (T := T) (T' := fromBlocks T 0 0 T')
    (u := fromRows (1 : Matrix ι ι ℂ) 0) (by rw [fromBlocks_mul_fromRows, fromRows_mul]; simp)
  have hr := spectralPart_mul (Λ := Λ) (T := T') (T' := fromBlocks T 0 0 T')
    (u := fromRows (0 : Matrix ι κ ℂ) 1) (by rw [fromBlocks_mul_fromRows, fromRows_mul]; simp)
  rw [← fromBlocks_toBlocks (spectralPart Λ (fromBlocks T 0 0 T'))] at hl hr ⊢
  rw [fromRows_mul, fromBlocks_mul_fromRows] at hl hr
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
    zero_add] at hl hr
  obtain ⟨hl₁, hl₂⟩ := fromRows_inj hl
  obtain ⟨hr₁, hr₂⟩ := fromRows_inj hr
  rw [hl₁, hl₂, hr₁, hr₂]

/-- The projection commutes with intertwiners over any algebra. -/
theorem map_spectralPart_mul {R : Type*} [Ring R] [Algebra ℂ R] {u : Matrix κ ι R}
    (hu : T'.map (algebraMap ℂ R) * u = u * T.map (algebraMap ℂ R)) :
    (spectralPart Λ T').map (algebraMap ℂ R) * u = u * (spectralPart Λ T).map (algebraMap ℂ R) := by
  have hl : ∀ (l : R →ₗ[ℂ] ℂ) (M : Matrix κ κ ℂ), (M.map (algebraMap ℂ R) * u).map l =
      M * u.map l := fun l M => by
    ext i j
    simp [Matrix.mul_apply, ← Algebra.smul_def]
  have hr : ∀ (l : R →ₗ[ℂ] ℂ) (M : Matrix ι ι ℂ), (u * M.map (algebraMap ℂ R)).map l =
      u.map l * M := fun l M => by
    ext i j
    simp [Matrix.mul_apply, ← Algebra.commutes, ← Algebra.smul_def, mul_comm]
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  have h := spectralPart_mul (Λ := Λ) (T := T) (T' := T') (u := u.map l) (by
    rw [← hl, hu, hr])
  rw [← hl, ← hr] at h
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun h i) j

end Matrix

section Classes

variable {G : Type*} [Group G] {R : Type*} [Ring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)} {z : G}

/-- Intertwiners commute with the projections for a central element that acts trivially. -/
theorem Intertwines.spectralPart {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {u : Matrix κ ι R}
    (hu : Intertwines σ π ρ u) (hσ : ∀ r, σ z r = r) (Λ : Set ℂ) :
    (KTheory.spectralPart Λ (π z)).map (algebraMap ℂ R) * u =
      u * (KTheory.spectralPart Λ (ρ z)).map (algebraMap ℂ R) :=
  map_spectralPart_mul (by
    have h := hu z
    rwa [show u.map (σ z) = u from Matrix.ext fun i j => hσ _] at h)

/-- The projections for a central element are intertwiners. -/
theorem intertwines_spectralPart {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ)
    (hz : ∀ g, g * z = z * g) (Λ : Set ℂ) :
    Intertwines σ ρ ρ ((KTheory.spectralPart Λ (ρ z)).map (algebraMap ℂ R)) :=
  intertwines_map_algebraMap fun g =>
    (spectralPart_mul (by rw [← map_mul, ← map_mul, hz])).symm

/-- The parts of equivalent idempotents for a central element are equivalent. -/
theorem IdemEquiv.spectralPart {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {e : Matrix ι ι R}
    {f : Matrix κ κ R} (h : IdemEquiv σ ρ e π f) (hz : ∀ g, g * z = z * g)
    (hσ : ∀ r, σ z r = r) (Λ : Set ℂ) :
    IdemEquiv σ ρ (e * (KTheory.spectralPart Λ (ρ z)).map (algebraMap ℂ R)) π
      (f * (KTheory.spectralPart Λ (π z)).map (algebraMap ℂ R)) := by
  obtain ⟨u, v, rfl, rfl, hu, hv⟩ := h
  refine ⟨u * (KTheory.spectralPart Λ (ρ z)).map (algebraMap ℂ R),
    v * (KTheory.spectralPart Λ (π z)).map (algebraMap ℂ R), ?_, ?_,
    hu.mul (intertwines_spectralPart ρ hz Λ), hv.mul (intertwines_spectralPart π hz Λ)⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu.spectralPart hσ, Matrix.mul_assoc u,
      ← Matrix.map_mul, (isIdempotentElem_spectralPart _ _).eq, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ v, hv.spectralPart hσ, Matrix.mul_assoc v,
      ← Matrix.map_mul, (isIdempotentElem_spectralPart _ _).eq, Matrix.mul_assoc]

variable [TopologicalSpace G] (hz : ∀ g, g * z = z * g) (hσ : ∀ r, σ z r = r) (Λ : Set ℂ)

/-- The part of an equivariant idempotent on which a central element has given eigenvalues. -/
def partIdempotent (P : EquivariantIdempotent σ) : EquivariantIdempotent σ where
  rank := P.rank
  rep := P.rep
  continuous_rep := P.continuous_rep
  matrix := P.matrix * (spectralPart Λ (P.rep z)).map (algebraMap ℂ R)
  isIdempotentElem := by
    have h := Intertwines.spectralPart (ρ := P.rep) (π := P.rep) P.equivariant hσ Λ
    rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc _ P.matrix, h, Matrix.mul_assoc,
      ← Matrix.map_mul, (isIdempotentElem_spectralPart _ _).eq, ← Matrix.mul_assoc,
      P.isIdempotentElem.eq]
  equivariant := Intertwines.mul (ρ := P.rep) (π := P.rep) (θ := P.rep) P.equivariant
    (intertwines_spectralPart P.rep hz Λ)

/-- The part of a class on which a central element has given eigenvalues. -/
def partClass : equivariantK0 σ →+ equivariantK0 σ :=
  equivariantK0.lift (fun P => equivariantK0.of (partIdempotent hz hσ Λ P))
    (fun P Q h => equivariantK0.of_eq_of_equivalent
      (IdemEquiv.spectralPart (ρ := P.rep) (π := Q.rep) h hz hσ Λ))
    (fun P Q => by
      rw [← equivariantK0.of_sum]
      have h : spectralPart Λ ((P.sum Q).rep z) = reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (spectralPart Λ (P.rep z)) 0 0 (spectralPart Λ (Q.rep z))) := by
        change spectralPart Λ ((fromBlocks (P.rep z) 0 0 (Q.rep z)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) = _
        rw [spectralPart_submatrix, spectralPart_fromBlocks]
        rfl
      refine congrArg equivariantK0.of ?_
      simp only [partIdempotent, h]
      simp only [EquivariantIdempotent.sum]
      congr 1
      simp only [reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      refine (submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _).trans ?_
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add])

/-- The part of the class of an idempotent. -/
@[simp]
theorem partClass_of (P : EquivariantIdempotent σ) :
    partClass hz hσ Λ (equivariantK0.of P) = equivariantK0.of (partIdempotent hz hσ Λ P) :=
  equivariantK0.lift_of _ _ _ P

/-- The part of a class times a character. -/
theorem partClass_twistClass {ν : G →* ℂ} (hν : Continuous ν) (x : equivariantK0 σ) :
    partClass hz hσ Λ (twistClass hν x) =
      twistClass hν (partClass hz hσ ((ν z * ·) ⁻¹' Λ) x) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (partClass hz hσ Λ).comp (twistClass hν))
    (ψ := (twistClass hν).comp (partClass hz hσ ((ν z * ·) ⁻¹' Λ))) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, twistClass_of, partClass_of]
  refine congrArg equivariantK0.of ?_
  simp only [partIdempotent, twistIdempotent]
  congr 1
  exact congrArg (fun M => P.matrix * Matrix.map M (algebraMap ℂ R)) (spectralPart_smul _)

omit [TopologicalSpace G] in
/-- An element of a group has no eigenvalue zero. -/
theorem genSpace_zero_eq_bot {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ)
    (z : G) : genSpace (ρ z) 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace (toLin' (ρ z)) 0 v).1 hv
  rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← map_pow] at hk
  rw [← one_mulVec v, ← map_one ρ, ← inv_mul_cancel (z ^ k), map_mul, ← mulVec_mulVec, hk,
    mulVec_zero]

include hz hσ in
/-- **A class that does not change when it is multiplied by a character is zero**, if the character
has infinite order at a central element that acts trivially. -/
theorem eq_zero_of_twistClass_eq {ν : G →* ℂ} (hν : Continuous ν)
    (hroot : ∀ n : ℕ, 0 < n → ν z ^ n ≠ 1) {x : equivariantK0 σ} (hx : twistClass hν x = x) :
    x = 0 := by
  obtain ⟨P, Q, hPQ⟩ := exists_eq_of_sub_of x
  -- the eigenvalues that occur
  let S : Set ℂ := {μ | genSpace (P.rep z) μ ≠ ⊥} ∪ {μ | genSpace (Q.rep z) μ ≠ ⊥}
  have hS : S.Finite := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (End.independent_maxGenEigenspace (toLin' (P.rep z)))).union
      (WellFoundedGT.finite_ne_bot_of_iSupIndep
        (End.independent_maxGenEigenspace (toLin' (Q.rep z))))
  have hS0 : (0 : ℂ) ∉ S := fun h => h.elim (fun h => h (genSpace_zero_eq_bot P.rep z))
    fun h => h (genSpace_zero_eq_bot Q.rep z)
  have hν0 : ν z ≠ 0 := fun h => by
    have := map_mul ν z z⁻¹
    rw [mul_inv_cancel, map_one, h, zero_mul] at this
    exact one_ne_zero this
  -- a power of the character moves them away
  have hsub : ∀ p ∈ S ×ˢ S, {N : ℕ | ν z ^ N * p.1 = p.2}.Subsingleton := by
    rintro p hp N hN M hM
    have key : ∀ {N M : ℕ}, N ≤ M → ν z ^ N * p.1 = p.2 → ν z ^ M * p.1 = p.2 → N = M := by
      intro N M hNM hN hM
      by_contra hne
      refine hroot (M - N) (by omega) ?_
      have h1 : ν z ^ N * p.1 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hν0) fun h => hS0 (h ▸ hp.1)
      refine mul_right_cancel₀ h1 ?_
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNM, hM, hN, one_mul]
    exact (le_total N M).elim (fun h => key h hN hM) fun h => (key h hM hN).symm
  obtain ⟨N, hN⟩ := ((hS.prod hS).biUnion fun p hp => (hsub p hp).finite).exists_notMem
  have hN' : ∀ μ ∈ S, ν z ^ N * μ ∉ S := fun μ hμ h =>
    hN (Set.mem_biUnion (x := (μ, ν z ^ N * μ)) ⟨hμ, h⟩ rfl)
  have hiter : ∀ (N : ℕ) (Λ : Set ℂ), partClass hz hσ Λ x =
      (twistClass hν)^[N] (partClass hz hσ ((ν z ^ N * ·) ⁻¹' Λ) x) := fun N => by
    induction N with
    | zero => intro Λ; simp
    | succ N ih =>
      intro Λ
      rw [Function.iterate_succ_apply', ← hx, partClass_twistClass, hx, ih, ← Set.preimage_comp]
      congr 4
      funext μ
      simp [pow_succ', mul_assoc]
  have h1 : partClass hz hσ S x = x := by
    have key : ∀ P : EquivariantIdempotent σ, (∀ μ ∉ S, genSpace (P.rep z) μ = ⊥) →
        partClass hz hσ S (equivariantK0.of P) = equivariantK0.of P := fun P h => by
      rw [partClass_of]
      refine congrArg equivariantK0.of ?_
      simp only [partIdempotent, spectralPart_eq_one h, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.mul_one]
    rw [hPQ, map_sub, key P fun μ hμ => not_not.1 fun h => hμ (Or.inl h),
      key Q fun μ hμ => not_not.1 fun h => hμ (Or.inr h)]
  have h0 : partClass hz hσ ((ν z ^ N * ·) ⁻¹' S) x = 0 := by
    have key : ∀ P : EquivariantIdempotent σ, (∀ μ, genSpace (P.rep z) μ ≠ ⊥ → μ ∈ S) →
        partClass hz hσ ((ν z ^ N * ·) ⁻¹' S) (equivariantK0.of P) = 0 := fun P h => by
      rw [partClass_of]
      refine equivariantK0.of_eq_zero_of_matrix_eq_zero _ ?_
      have h2 : spectralPart ((ν z ^ N * ·) ⁻¹' S) (P.rep z) = 0 :=
        spectralPart_eq_zero fun μ hμ => not_not.1 fun h' => hN' μ (h μ h') hμ
      change P.matrix * _ = 0
      rw [h2, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
    rw [hPQ, map_sub, key P fun μ => Or.inl, key Q fun μ => Or.inr, sub_zero]
  rw [← h1, hiter N, h0, Function.iterate_fixed (map_zero _)]

end Classes

end KTheory
