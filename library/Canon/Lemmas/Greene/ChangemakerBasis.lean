/-
The standard basis of a changemaker lattice and its Gram determinant.
-/
import Canon.Lemmas.Greene.ChangemakerLattice
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The standard basis of a changemaker lattice

The standard vectors of indices `1, …, n` form a basis of the lattice orthogonal to a changemaker,
and the determinant of their Gram matrix is the norm of the changemaker (Greene, Lemma 3.10).

## Main results

* `Greene.IsChangemaker.standardBasis`: the standard basis.
* `Greene.IsChangemaker.det_gram_standardBasis`: its Gram determinant is `σ ⬝ᵥ σ`.
-/

open Finset Matrix

namespace Greene

namespace IsChangemaker

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The standard vectors of indices `1, …, n`, indexed by `Fin n`. -/
def standardFamily (h : IsChangemaker σ) (i : Fin n) : perp σ :=
  h.standard (Fin.succ_ne_zero i)

/-- The ambient coordinates of the standard family. -/
theorem standardFamily_coe (h : IsChangemaker σ) (i : Fin n) :
    (h.standardFamily i : Fin (n + 1) → ℤ) = standardVector σ i.succ := rfl

/-- The standard vectors are linearly independent. -/
theorem linearIndependent_standardFamily (h : IsChangemaker σ) :
    LinearIndependent ℤ h.standardFamily := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  have hne' : (univ.filter fun i => c i ≠ 0).Nonempty := ⟨i₀, by simpa using hi₀⟩
  set i := (univ.filter fun i => c i ≠ 0).max' hne' with hi
  have hci : c i ≠ 0 := (mem_filter.1 (max'_mem _ hne')).2
  have e := congrFun (congrArg Subtype.val hc) i.succ
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, standardFamily_coe, ZeroMemClass.coe_zero, Pi.zero_apply] at e
  rw [sum_eq_single i, standardVector_self] at e
  · omega
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · rw [standardVector_of_gt (Fin.succ_lt_succ_iff.2 hlt), mul_zero]
    · have : c l = 0 := by
        by_contra hcl
        exact absurd (le_max' _ l (mem_filter.2 ⟨mem_univ l, hcl⟩)) (not_le.2 hgt)
      rw [this, zero_mul]
  · simp

/-- A vector of the lattice that vanishes from the index `m` on lies in the span of the standard
family. -/
theorem mem_span_of_forall_eq_zero (h : IsChangemaker σ) :
    ∀ (m : ℕ) (z : perp σ), (∀ l : Fin (n + 1), m ≤ l → (z : Fin (n + 1) → ℤ) l = 0) →
      z ∈ Submodule.span ℤ (Set.range h.standardFamily)
  | 0, z, hz => by
    rw [show z = 0 from Subtype.ext (funext fun l => hz l (Nat.zero_le _))]
    exact Submodule.zero_mem _
  | m + 1, z, hz => by
    by_cases hm : m < n + 1
    · let l : Fin (n + 1) := ⟨m, hm⟩
      by_cases hl : l = 0
      · have hm0 : m = 0 := by simpa [l] using congrArg Fin.val hl
        suffices z = 0 by rw [this]; exact Submodule.zero_mem _
        refine Subtype.ext (funext fun i => ?_)
        by_cases hi : i = 0
        · have e : ∑ x, (z : Fin (n + 1) → ℤ) x * σ x = 0 := z.2
          rw [sum_eq_single (0 : Fin (n + 1)) (fun x _ hx => by
            rw [hz x (by have := Fin.val_ne_zero_iff.2 hx; omega), zero_mul]) (by simp),
            h.zero_eq, mul_one] at e
          simpa [hi] using e
        · exact hz i (by have := Fin.val_ne_zero_iff.2 hi; omega)
      · obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hl
        have hmem := h.mem_span_of_forall_eq_zero m
          (z + (z : Fin (n + 1) → ℤ) l • h.standardFamily i) fun x hx => by
            rw [Submodule.coe_add, SetLike.val_smul, standardFamily_coe, ← hi, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            by_cases hxl : x = l
            · rw [hxl, standardVector_self]; ring
            · have hlt : l < x := lt_of_le_of_ne (Fin.le_def.2 hx) (Ne.symm hxl)
              rw [hz x (Fin.lt_def.1 hlt), standardVector_of_gt hlt]; ring
        simpa using Submodule.sub_mem _ hmem
          (Submodule.smul_mem _ ((z : Fin (n + 1) → ℤ) l) (Submodule.subset_span ⟨i, rfl⟩))
    · exact h.mem_span_of_forall_eq_zero m z fun l hl => absurd hl (by omega)

/-- The standard basis of a changemaker lattice. -/
noncomputable def standardBasis (h : IsChangemaker σ) : Module.Basis (Fin n) ℤ (perp σ) :=
  Module.Basis.mk h.linearIndependent_standardFamily fun z _ =>
    h.mem_span_of_forall_eq_zero (n + 1) z fun l hl => absurd hl (by omega)

/-- The vectors of the standard basis. -/
@[simp]
theorem standardBasis_apply (h : IsChangemaker σ) (i : Fin n) :
    h.standardBasis i = h.standard (Fin.succ_ne_zero i) := by
  simp [standardBasis, standardFamily]

/-- The Gram determinant of the standard basis is the norm of the changemaker. -/
theorem det_gram_standardBasis (h : IsChangemaker σ) :
    (Matrix.of fun i j => perpForm σ (h.standardBasis i) (h.standardBasis j)).det = σ ⬝ᵥ σ := by
  let G : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => perpForm σ (h.standardBasis i) (h.standardBasis j)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun l => if l = 0 then σ else standardVector σ l
  have hrow : ∀ l, M l = if l = 0 then σ else standardVector σ l := fun _ => rfl
  have hMσ : M *ᵥ σ = Pi.single 0 (σ ⬝ᵥ σ) := by
    funext l
    rw [mulVec, hrow]
    by_cases hl : l = 0
    · simp [hl]
    · simp [hl, h.standardVector_dotProduct hl]
  have hminor : (M.submatrix Fin.succ Fin.succ).det = (-1) ^ n := by
    rw [det_of_isLowerTriangular]
    · simp [M]
    · intro i j hij
      have hlt : i < j := hij
      simp [M, standardVector_of_gt (Fin.succ_lt_succ_iff.2 hlt)]
  have hdetM : M.det = (σ ⬝ᵥ σ) * (-1) ^ n := by
    have e := congrFun (congrArg (M.adjugate *ᵥ ·) hMσ) 0
    simpa [mulVec_mulVec, adjugate_mul, smul_mulVec, h.zero_eq, mulVec_single,
      adjugate_fin_succ_eq_det_submatrix, hminor, mul_comm] using e
  have hblock : (M * Mᵀ).det = (σ ⬝ᵥ σ) * G.det := by
    have hent : ∀ a b, (M * Mᵀ) a b = M a ⬝ᵥ M b := fun a b => by
      simp [mul_apply, dotProduct]
    rw [det_succ_row_zero, Fin.sum_univ_succ, sum_eq_zero (fun i _ => ?_), add_zero]
    · have hsub : (M * Mᵀ).submatrix Fin.succ Fin.succ = G := by
        ext i j
        simp [hent, hrow, G, perpForm_apply, standard]
      simp [hent, hrow, hsub]
    · have : (M * Mᵀ) 0 i.succ = 0 := by
        rw [hent, hrow, hrow, if_pos rfl, if_neg (Fin.succ_ne_zero i), dotProduct_comm,
          h.standardVector_dotProduct (Fin.succ_ne_zero i)]
      simp [this]
  have hpos : 0 < σ ⬝ᵥ σ := sum_pos (fun l _ => mul_pos (h.pos l) (h.pos l)) ⟨0, mem_univ 0⟩
  rw [det_mul, det_transpose, hdetM] at hblock
  change G.det = σ ⬝ᵥ σ
  have hsq : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  refine (mul_left_cancel₀ hpos.ne' ?_).symm
  rw [← hblock]
  linear_combination (σ ⬝ᵥ σ) * (σ ⬝ᵥ σ) * hsq.symm

end IsChangemaker

end Greene
