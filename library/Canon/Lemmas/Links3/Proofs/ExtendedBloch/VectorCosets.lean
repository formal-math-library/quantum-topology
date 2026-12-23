import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Lemmas.Ptolemy.GenericTuple
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Vectors up to sign as cosets

A nonzero vector of the plane up to sign is the first column of a matrix in `SL(2, ℂ)`. This matrix
is unique in `PSL(2, ℂ)` up to the upper unitriangular matrices. So the vectors up to sign are the
cosets of the group of these matrices.

## Main definitions and results

* `Published3.Links.VectorCosets.unipotent`: the upper unitriangular matrices in `PSL(2, ℂ)`.
* `Published3.Links.VectorCosets.coset`: the coset of a vector.
* `Published3.Links.VectorCosets.coset_eq_coe_iff`: it is the coset of the matrices with this first
  column.
-/

noncomputable section

open DecoratedSimplex
open scoped MatrixGroups

namespace Published3.Links.VectorCosets

/-- The central elements of `SL(2, ℂ)`. -/
theorem mem_center_iff {A : SL(2, ℂ)} : A ∈ Subgroup.center SL(2, ℂ) ↔ A = 1 ∨ A = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hA⟩
    rw [Fintype.card_fin, sq, mul_self_eq_one_iff] at hr
    refine hr.imp (fun h => ?_) fun h => ?_ <;> subst h <;> refine Subtype.ext (hA.symm.trans ?_)
    · exact map_one _
    · exact (map_neg _ _).trans (congrArg _ (map_one _))
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow _, map_one _⟩
    · exact ⟨-1, by simp, (map_neg _ _).trans (congrArg _ (map_one _))⟩

/-- The group of the upper unitriangular matrices in `PSL(2, ℂ)`. -/
def unipotent : Subgroup PSL(2, ℂ) :=
  (Ptolemy.unipotentSubgroup 2).map (QuotientGroup.mk' _)

/-- The matrices that are upper unitriangular up to sign. -/
theorem coe_mem_unipotent_iff {A : SL(2, ℂ)} :
    (A : PSL(2, ℂ)) ∈ unipotent ↔ SignedVec.cusp A = SignedVec.cusp 1 := by
  have hu : ∀ u : SL(2, ℂ), u ∈ Ptolemy.unipotentSubgroup 2 ↔ u 0 0 = 1 ∧ u 1 0 = 0 := fun u => by
    rw [Ptolemy.mem_unipotentSubgroup_iff]
    constructor
    · intro h
      exact ⟨h 0 two_pos 0 le_rfl, h 0 two_pos 1 zero_le_one⟩
    · rintro ⟨h0, h1⟩ j hj r hr
      have hd := u.det_coe
      rw [Matrix.det_fin_two, h0, h1, one_mul, mul_zero, sub_zero] at hd
      interval_cases j <;> fin_cases r
      exacts [h0, h1, absurd hr (by decide), hd]
  have hA : SignedVec.cusp A = SignedVec.cusp 1 ↔
      A ∈ Ptolemy.unipotentSubgroup 2 ∨ -A ∈ Ptolemy.unipotentSubgroup 2 := by
    rw [SignedVec.cusp, SignedVec.cusp, one_smul, smul_mk, SignedVec.mk_eq_mk, hu, hu]
    simp [act, Prod.ext_iff, neg_eq_iff_eq_neg]
  rw [hA, unipotent, Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, h⟩
    rcases mem_center_iff.1 (QuotientGroup.eq.1 h) with h | h
    · exact .inl (inv_mul_eq_one.1 h ▸ hu)
    · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at h
      exact .inr (by rwa [h, neg_neg])
  · rintro (h | h)
    · exact ⟨A, h, rfl⟩
    · exact ⟨-A, h, QuotientGroup.eq.2 (mem_center_iff.2 (.inr (by simp)))⟩

/-- Two matrices have the same coset if and only if their first columns agree up to sign. -/
theorem coe_eq_coe_iff {A B : SL(2, ℂ)} :
    ((A : PSL(2, ℂ)) : PSL(2, ℂ) ⧸ unipotent) = (B : PSL(2, ℂ)) ↔
      SignedVec.cusp A = SignedVec.cusp B := by
  rw [QuotientGroup.eq, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, coe_mem_unipotent_iff,
    SignedVec.cusp, SignedVec.cusp, SignedVec.cusp, SignedVec.cusp, mul_smul, inv_smul_eq_iff,
    one_smul]
  exact eq_comm

/-- Every vector up to sign is the first column of a matrix. -/
theorem exists_cusp_eq (u : SignedVec) : ∃ A, SignedVec.cusp A = u := by
  obtain ⟨⟨x, y⟩, hv, rfl⟩ : ∃ v hv, SignedVec.mk v hv = u := ⟨u.rep, u.rep_ne_zero, u.mk_rep⟩
  have hxy : IsCoprime x y := by
    rcases eq_or_ne x 0 with rfl | hx
    · have hy : y ≠ 0 := fun h => hv (by rw [h]; rfl)
      exact ⟨0, y⁻¹, by simp [hy]⟩
    · exact ⟨x⁻¹, 0, by simp [hx]⟩
  obtain ⟨A, rfl, rfl⟩ := hxy.exists_SL2_col 0
  refine ⟨A, (smul_mk A _ _).trans ?_⟩
  simp [act]

/-- The coset of a vector up to sign: that of the matrices with this first column. -/
def coset (u : SignedVec) : PSL(2, ℂ) ⧸ unipotent :=
  ((exists_cusp_eq u).choose : PSL(2, ℂ))

/-- The coset of a vector is that of the matrices with this first column. -/
theorem coset_eq_coe_iff {u : SignedVec} {A : SL(2, ℂ)} :
    coset u = (A : PSL(2, ℂ)) ↔ u = SignedVec.cusp A := by
  rw [coset, coe_eq_coe_iff, (exists_cusp_eq u).choose_spec]

/-- The coset of the first column. -/
theorem coset_cusp (A : SL(2, ℂ)) : coset (SignedVec.cusp A) = (A : PSL(2, ℂ)) :=
  coset_eq_coe_iff.2 rfl

/-- The vectors up to sign are the cosets. -/
theorem coset_bijective : Function.Bijective coset := by
  constructor
  · intro u v h
    obtain ⟨A, rfl⟩ := exists_cusp_eq v
    rwa [coset_cusp, coset_eq_coe_iff] at h
  · rintro ⟨⟨A⟩⟩
    exact ⟨_, coset_cusp A⟩

/-- The group acts on vectors and cosets in the same way. -/
theorem coset_smul (A : SL(2, ℂ)) (u : SignedVec) :
    coset (A • u) = (A : PSL(2, ℂ)) • coset u := by
  obtain ⟨B, rfl⟩ := exists_cusp_eq u
  rw [coset_cusp, SignedVec.cusp, ← mul_smul]
  exact coset_cusp (A * B)

end Published3.Links.VectorCosets
