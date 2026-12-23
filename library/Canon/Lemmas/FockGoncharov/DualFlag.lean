/-
Dual flags and relative positions on representing matrices.
-/
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Dual flags

The dual flag of the class of `g` is the class of any `h` for which `gᵀ h` vanishes above the
antidiagonal.  So every flag has exactly one dual flag, and duality commutes with the action up
to the outer involution.

## Main statements

* `FockGoncharov.isDualFlag_mk_iff`, `FockGoncharov.existsUnique_isDualFlag`.
* `FockGoncharov.IsDualFlag.smul`, `FockGoncharov.IsDualFlag.symm`.
* `FockGoncharov.HasRelativePosition.smul`.
-/

open scoped MatrixGroups
open Matrix HigherTeichmuller

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The matrix of a permutation of the coordinates, as an invertible matrix. -/
def permGL (σ : Equiv.Perm (Fin m)) : GL (Fin m) K where
  val := (1 : Matrix (Fin m) (Fin m) K).submatrix id σ
  inv := (1 : Matrix (Fin m) (Fin m) K).submatrix σ id
  val_inv := by
    rw [Matrix.submatrix_mul_equiv, one_mul, Matrix.submatrix_id_id]
  inv_val := by
    rw [← Matrix.submatrix_mul _ _ σ id σ Function.bijective_id, one_mul, Matrix.submatrix_one_equiv]

theorem mul_permGL (g : GL (Fin m) K) (σ : Equiv.Perm (Fin m)) :
    ((g * permGL σ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      (g : Matrix (Fin m) (Fin m) K).submatrix id σ := by
  ext i j
  simp [permGL, Matrix.mul_apply, Matrix.one_apply]

theorem flagFrame_mk (g : GL (Fin m) K) :
    ∃ b ∈ borelUpper m K,
      flagFrame (g : Flag K m) = ((g * b : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (HigherTeichmuller.borelUpper m K) g
  exact ⟨b, b.2, congrArg (fun x : GL (Fin m) K => (x : Matrix (Fin m) (Fin m) K)ᵀ) hb⟩

theorem mul_apply_eq_zero {A b c : Matrix (Fin m) (Fin m) K} (hb : b.BlockTriangular id)
    (hc : c.BlockTriangular id) (hA : ∀ i j : Fin m, (i : ℕ) + j + 1 < m → A i j = 0) {i j : Fin m}
    (h : (i : ℕ) + j + 1 < m) : (bᵀ * A * c) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge j l with hjl | hlj
  · rw [hc (show id j < id l from hjl), mul_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => ?_, zero_mul]
  rcases lt_or_ge i k with hik | hki
  · rw [transpose_apply, hb (show id i < id k from hik), zero_mul]
  · have h1 : (k : ℕ) ≤ i := hki
    have h2 : (l : ℕ) ≤ j := hlj
    rw [hA k l (by omega), mul_zero]

/-- Duality of the classes of two matrices. -/
theorem isDualFlag_mk_iff (g h : GL (Fin m) K) :
    IsDualFlag (g : Flag K m) h ↔ ∀ i j : Fin m, (i : ℕ) + j + 1 < m →
      ((g : Matrix (Fin m) (Fin m) K)ᵀ * (h : Matrix (Fin m) (Fin m) K)) i j = 0 := by
  obtain ⟨b, hb, hg⟩ := flagFrame_mk g
  obtain ⟨c, hc, hh⟩ := flagFrame_mk h
  set A := (g : Matrix (Fin m) (Fin m) K)ᵀ * (h : Matrix (Fin m) (Fin m) K) with hA
  have key : ∀ i j : Fin m, flagFrame (g : Flag K m) i ⬝ᵥ flagFrame (h : Flag K m) j =
      ((b : Matrix (Fin m) (Fin m) K)ᵀ * A * (c : Matrix (Fin m) (Fin m) K)) i j := by
    intro i j
    rw [hg, hh, hA, show (b : Matrix (Fin m) (Fin m) K)ᵀ *
      ((g : Matrix (Fin m) (Fin m) K)ᵀ * (h : Matrix (Fin m) (Fin m) K)) * c =
      ((g * b : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *
        ((h * c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) by
      simp [transpose_mul, Matrix.mul_assoc]]
    rfl
  simp only [IsDualFlag, key]
  refine ⟨fun H i j hij => ?_, fun H i j hij => mul_apply_eq_zero hb hc H hij⟩
  have := mul_apply_eq_zero ((borelUpper m K).inv_mem hb) ((borelUpper m K).inv_mem hc) H hij
  rwa [show ((b⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *
    ((b : Matrix (Fin m) (Fin m) K)ᵀ * A * (c : Matrix (Fin m) (Fin m) K)) *
      ((c⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = A by
    simp only [Matrix.mul_assoc, Units.mul_inv, mul_one]
    rw [← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, one_mul]] at this

/-- The dual flag of the class of `g` is spanned by the rows of `g⁻¹`, the last first. -/
theorem isDualFlag_contragredientGL (g : GL (Fin m) K) :
    IsDualFlag (g : Flag K m) (contragredientGL g * permGL Fin.revPerm : GL (Fin m) K) := by
  refine (isDualFlag_mk_iff g _).2 fun i j hij => ?_
  rw [mul_permGL]
  have : ((g : Matrix (Fin m) (Fin m) K)ᵀ *
      (contragredientGL g : Matrix (Fin m) (Fin m) K)) = 1 := by
    show (g : Matrix (Fin m) (Fin m) K)ᵀ *
      ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ = 1
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  have he : ∀ k, (g : Matrix (Fin m) (Fin m) K)ᵀ i k * (contragredientGL g :
      Matrix (Fin m) (Fin m) K).submatrix id Fin.revPerm k j =
      (g : Matrix (Fin m) (Fin m) K)ᵀ i k *
        (contragredientGL g : Matrix (Fin m) (Fin m) K) k (Fin.rev j) := fun k => rfl
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => he k, ← Matrix.mul_apply, this,
    Matrix.one_apply_ne]
  intro e
  have := congrArg Fin.val e
  rw [Fin.val_rev] at this
  omega

/-- A flag has at most one dual flag. -/
theorem IsDualFlag.unique {F G G' : Flag K m} (h : IsDualFlag F G) (h' : IsDualFlag F G') :
    G = G' := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    induction G using QuotientGroup.induction_on with
    | H a =>
      induction G' using QuotientGroup.induction_on with
      | H a' =>
        let R : GL (Fin m) K := permGL Fin.revPerm * contragredientGL g⁻¹
        have hR : ∀ c : GL (Fin m) K, IsDualFlag (g : Flag K m) c → R * c ∈ borelUpper m K := by
          intro c hc i j hij
          have := (isDualFlag_mk_iff g c).1 hc (Fin.rev i) j (by
            have : (j : ℕ) < i := hij
            have := i.isLt
            rw [Fin.val_rev]; omega)
          show ((R * c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = 0
          rw [← this]
          simp [R, permGL, contragredientGL, Matrix.mul_apply, Matrix.one_apply,
            Fin.revPerm_apply, ← Fin.rev_eq_iff]
        refine QuotientGroup.eq.2 ?_
        rw [show a⁻¹ * a' = (R * a)⁻¹ * (R * a') by group]
        exact (borelUpper m K).mul_mem ((borelUpper m K).inv_mem (hR a h)) (hR a' h')

/-- Every flag has exactly one dual flag. -/
theorem existsUnique_isDualFlag (F : Flag K m) : ∃! F', IsDualFlag F F' := by
  induction F using QuotientGroup.induction_on with
  | H g => exact ⟨_, isDualFlag_contragredientGL g, fun G hG =>
      hG.unique (isDualFlag_contragredientGL g)⟩

/-- Duality is symmetric. -/
theorem IsDualFlag.symm {F G : Flag K m} (h : IsDualFlag F G) : IsDualFlag G F := fun i j hij => by
  rw [dotProduct_comm]
  exact h j i (by omega)

theorem contragredient_mk (g : GL (Fin m) K) :
    contragredient (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk (contragredientGL g) :=
  rfl

/-- The outer involution is an involution. -/
theorem contragredient_contragredient (A : PGL(m, K)) : contragredient (contragredient A) = A := by
  induction A using ProjGenLinGroup.induction_on with
  | mk g =>
    rw [contragredient_mk, contragredient_mk]
    exact congrArg _ (Units.ext (transpose_transpose _))

/-- Duality carries the action to the contragredient one. -/
theorem IsDualFlag.smul {F G : Flag K m} (h : IsDualFlag F G) (A : PGL(m, K)) :
    IsDualFlag (A • F) (contragredient A • G) := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    induction G using QuotientGroup.induction_on with
    | H a =>
      induction A using ProjGenLinGroup.induction_on with
      | mk u =>
        rw [contragredient_mk]
        refine (isDualFlag_mk_iff (u * g) (contragredientGL u * a)).2 fun i j hij => ?_
        suffices e : ((u : Matrix (Fin m) (Fin m) K) * (g : Matrix (Fin m) (Fin m) K))ᵀ *
            (((u⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * a) =
            (g : Matrix (Fin m) (Fin m) K)ᵀ * a from
          (congrFun (congrFun e i) j).trans ((isDualFlag_mk_iff g a).1 h i j hij)
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin m) (Fin m) K)ᵀ,
          ← transpose_mul, Units.inv_mul, transpose_one, one_mul]

/-- The relative position is invariant under the group. -/
theorem HasRelativePosition.smul {F G : Flag K m} {w : Equiv.Perm (Fin m)}
    (h : HasRelativePosition F G w) (A : PGL(m, K)) : HasRelativePosition (A • F) (A • G) w := by
  obtain ⟨g, a, rfl, rfl, e⟩ := h
  induction A using ProjGenLinGroup.induction_on with
  | mk u =>
    refine ⟨u * g, u * a, rfl, rfl, ?_⟩
    ext i j
    simp [Matrix.mul_apply, e]

/-- A flag has with itself the position `1`. -/
theorem hasRelativePosition_self (F : Flag K m) : HasRelativePosition F F 1 := by
  induction F using QuotientGroup.induction_on with
  | H g => exact ⟨g, g, rfl, rfl, by simp⟩

end FockGoncharov
