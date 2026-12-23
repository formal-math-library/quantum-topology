/-
The Lie algebra of an integer matrix inside a space of complex matrices closed under adjoints.
-/
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.LinearAlgebra.Matrix.PosDef
import Canon.Lemmas.Gauge.Serre

/-!
# Serre's Lie algebras of compact groups are semisimple

Mathlib's `Matrix.ToLieAlgebra ℂ A` makes sense for every integer matrix `A`, and for most of them
it is not semisimple; for `A = 0` it is the algebra of Heisenberg.  If it has an injective map to
complex matrices whose image contains the conjugate transpose of each of its elements, as the
complexified Lie algebra of a compact group does, then it is semisimple.

## Main results

* `Gauge.CompactType.serreH_ne_zero`: a column of zeros gives a quotient of Heisenberg's type.
* `Gauge.CompactType.hasTrivialRadical`: the radical is zero.
-/

open CartanMatrix Matrix

namespace Gauge.CompactType

variable {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- If the column `j` of `A` is zero, then the Lie algebra of `A` maps onto the algebra of
Heisenberg, `H j` to the central element, so that `H j` is not zero. -/
theorem serreH_ne_zero {j : ι} (h : ∀ i, A i j = 0) : serreH A j ≠ 0 := by
  let X : Matrix (Fin 3) (Fin 3) ℂ := single 0 1 1
  let Y : Matrix (Fin 3) (Fin 3) ℂ := single 1 2 1
  let Z : Matrix (Fin 3) (Fin 3) ℂ := single 0 2 1
  have hXY : X * Y = Z ∧ Y * X = 0 := by simp [X, Y, Z]
  have hXZ : X * Z = 0 ∧ Z * X = 0 := by simp [X, Z]
  have hYZ : Y * Z = 0 ∧ Z * Y = 0 := by simp [Y, Z]
  have hit (T : Matrix (Fin 3) (Fin 3) ℂ) (k : ℕ) : (fun z => T * z - z * T)^[k] 0 = 0 :=
    Function.iterate_fixed (by simp) k
  obtain ⟨φ, -, hH, -⟩ := exists_serre_lift A (fun i => if i = j then Z else 0)
    (fun i => if i = j then X else 0) (fun i => if i = j then Y else 0)
    (fun i k => by split_ifs <;> simp)
    (fun i k => by
      by_cases hi : i = j <;> by_cases hk : k = j <;>
        simp [hi, hk, hXY, Ne.symm])
    (fun i k => by
      by_cases hi : i = j <;> by_cases hk : k = j <;> simp [hi, hk, hXZ, h])
    (fun i k => by
      by_cases hi : i = j <;> by_cases hk : k = j <;> simp [hi, hk, hYZ, h])
    (fun i k => by
      have : (if i = j then X else 0) * (if k = j then X else 0) -
          (if k = j then X else 0) * (if i = j then X else 0) = 0 := by split_ifs <;> simp
      rw [this, hit])
    (fun i k => by
      have : (if i = j then Y else 0) * (if k = j then Y else 0) -
          (if k = j then Y else 0) * (if i = j then Y else 0) = 0 := by split_ifs <;> simp
      rw [this, hit])
  intro h0
  have h1 : φ 0 = Z := by rw [← h0, hH, if_pos rfl]
  have h2 := congrFun₂ (h1.symm.trans (map_zero φ)) 0 2
  simp [Z] at h2

/-- If the column `j` of `A` is zero, then `H j` commutes with the whole Lie algebra. -/
theorem serreH_lie {j : ι} (h : ∀ i, A i j = 0) (x : Matrix.ToLieAlgebra ℂ A) :
    ⁅serreH A j, x⁆ = 0 := by
  have hE (i : ι) : ⁅serreE A i, serreE A j⁆ = 0 := by
    have h0 := serreMk_eq_zero_of_mem A (show Relations.adE ℂ A (i, j) ∈ Relations.toSet ℂ A from
      .inl (.inr ⟨(i, j), rfl⟩))
    simpa [Relations.adE, h, serreMk_lie, serreE] using h0
  have hF (i : ι) : ⁅serreF A i, serreF A j⁆ = 0 := by
    have h0 := serreMk_eq_zero_of_mem A (show Relations.adF ℂ A (i, j) ∈ Relations.toSet ℂ A from
      .inr ⟨(i, j), rfl⟩)
    simpa [Relations.adF, h, serreMk_lie, serreF] using h0
  have hEF : ⁅serreE A j, serreF A j⁆ = serreH A j := by rw [serre_lie_E_F, if_pos rfl]
  have hW := serre_eq_top A (LinearMap.ker (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ A) (serreH A j)))
    (fun i => by simp [serre_lie_H_H]) (fun i => ?_) (fun i => ?_) fun x hx y hy => ?_
  · simpa using hW.ge (Submodule.mem_top (x := x))
  · rcases eq_or_ne i j with rfl | hij
    · simp [serre_lie_H_E, h]
    · have h1 : ⁅serreF A j, serreE A i⁆ = 0 := by
        rw [← lie_skew, serre_lie_E_F, if_neg hij, neg_zero]
      have h2 : ⁅serreE A j, serreE A i⁆ = 0 := by rw [← lie_skew, hE, neg_zero]
      simp [← hEF, h1, h2]
  · rcases eq_or_ne i j with rfl | hij
    · simp [serre_lie_H_F, h]
    · have h1 : ⁅serreE A j, serreF A i⁆ = 0 := by rw [serre_lie_E_F, if_neg hij.symm]
      have h2 : ⁅serreF A j, serreF A i⁆ = 0 := by rw [← lie_skew, hF, neg_zero]
      simp [← hEF, h1, h2]
  · simp only [LinearMap.mem_ker, LieAlgebra.ad_apply] at hx hy ⊢
    rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero]

open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
  {φ : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix n n ℂ}
  (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (hinj : Function.Injective φ)
  (hstar : ∀ x, ∃ y, φ y = (φ x)ᴴ)
include hφ hinj hstar

/-- The centre is zero: it is orthogonal to all brackets, and these span the Lie algebra. -/
theorem eq_zero_of_forall_lie_eq_zero {z : Matrix.ToLieAlgebra ℂ A}
    (hz : ∀ x : Matrix.ToLieAlgebra ℂ A, ⁅z, x⁆ = 0) : z = 0 := by
  have horth (c : Matrix.ToLieAlgebra ℂ A) (hc : ∀ x : Matrix.ToLieAlgebra ℂ A, ⁅c, x⁆ = 0)
      (a b : Matrix.ToLieAlgebra ℂ A) : (φ ⁅a, b⁆ * (φ c)ᴴ).trace = 0 := by
    obtain ⟨b', hb'⟩ := hstar b
    have h1 : φ c * φ b' = φ b' * φ c := by rw [← sub_eq_zero, ← hφ, hc, map_zero]
    have h2 : φ b * (φ c)ᴴ = (φ c)ᴴ * φ b := by
      simpa only [conjTranspose_mul, hb', conjTranspose_conjTranspose] using
        congrArg conjTranspose h1
    rw [hφ, sub_mul, trace_sub, mul_assoc, h2, ← mul_assoc, trace_mul_comm _ (φ b), ← mul_assoc,
      sub_self]
  let f : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ :=
    traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (φ z)ᴴ ∘ₗ φ
  have hf (a b : Matrix.ToLieAlgebra ℂ A) : f ⁅a, b⁆ = 0 := horth z hz a b
  have hA (j : ι) : ∃ i, A i j ≠ 0 := by
    by_contra! h
    refine serreH_ne_zero h (hinj ?_)
    rw [map_zero, ← trace_mul_conjTranspose_self_eq_zero_iff]
    have h1 := horth _ (serreH_lie h) (serreE A j) (serreF A j)
    rwa [serre_lie_E_F, if_pos rfl] at h1
  have hW := serre_eq_top A (LinearMap.ker f)
    (fun i => by rw [LinearMap.mem_ker, ← hf (serreE A i) (serreF A i), serre_lie_E_F, if_pos rfl])
    (fun j => by
      obtain ⟨i, hi⟩ := hA j
      have h1 := hf (serreH A i) (serreE A j)
      rw [serre_lie_H_E, map_zsmul, smul_eq_zero] at h1
      exact h1.resolve_left hi)
    (fun j => by
      obtain ⟨i, hi⟩ := hA j
      have h1 := hf (serreH A i) (serreF A j)
      rw [serre_lie_H_F, map_neg, neg_eq_zero, map_zsmul, smul_eq_zero] at h1
      exact h1.resolve_left hi)
    fun x _ y _ => hf x y
  exact hinj ((trace_mul_conjTranspose_self_eq_zero_iff.1
    (hW.ge (Submodule.mem_top (x := z)))).trans (map_zero φ).symm)

/-- **Semisimplicity.**  If the Lie algebra of an integer matrix embeds into complex matrices, with
the commutator as bracket, and its image is closed under conjugate transposes, then its radical is
zero. -/
theorem hasTrivialRadical : LieAlgebra.HasTrivialRadical ℂ (Matrix.ToLieAlgebra ℂ A) := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have hab (w : Matrix.ToLieAlgebra ℂ A) (hw : w ∈ I) : φ x * φ w = φ w * φ x := by
    have h1 := congrArg Subtype.val (trivial_lie_zero I I ⟨x, hx⟩ ⟨w, hw⟩)
    rw [← sub_eq_zero, ← hφ]
    exact (congrArg φ h1).trans (map_zero φ)
  obtain ⟨x', hx'⟩ := hstar x
  have hC := hab _ (lie_mem_right ℂ _ I x' x hx)
  rw [hφ, hx'] at hC
  have hN : IsStarNormal (φ x) := by
    refine ⟨sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)⟩
    rw [star_eq_conjTranspose]
    generalize hCx : (φ x)ᴴ * φ x - φ x * (φ x)ᴴ = C at hC ⊢
    have hCs : Cᴴ = C := by simp [← hCx]
    rw [hCs]
    nth_rw 2 [← hCx]
    rw [mul_sub, trace_sub, ← mul_assoc C (φ x), ← hC, mul_assoc (φ x) C, trace_mul_comm (φ x),
      mul_assoc, sub_self]
  refine eq_zero_of_forall_lie_eq_zero hφ hinj hstar fun y => hinj ?_
  have h1 : (φ x)ᴴ * φ ⁅x, y⁆ = φ ⁅x, y⁆ * (φ x)ᴴ :=
    hN.commute_star_left (hab _ (lie_mem_left ℂ _ I x y hx))
  have h2 : (φ ⁅x, y⁆)ᴴ * φ x = φ x * (φ ⁅x, y⁆)ᴴ := by
    simpa using congrArg conjTranspose h1
  rw [map_zero, ← trace_mul_conjTranspose_self_eq_zero_iff]
  nth_rw 1 [hφ]
  rw [sub_mul, trace_sub, mul_assoc, trace_mul_comm (φ x), mul_assoc, h2, mul_assoc, sub_self]

end Gauge.CompactType
