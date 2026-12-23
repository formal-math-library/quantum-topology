/-
Non-degenerate solutions of gluing equations are algebraic.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field

/-!
# Non-degenerate solutions of monomial equations are algebraic

At a solution of `∏ⱼ zⱼ^(A i j) (1 - 1/zⱼ)^(B i j) = (-1)^(ν i)` the logarithmic derivative of the
equations is the matrix `A diag (1 - 1/z) + B diag (1/z)`.  Where it is invertible the Kähler
differentials of `F(z)` over the base field `F` vanish, so `F(z)` is a separable extension of `F`
and every `zⱼ` is algebraic.

## Main result

* `FurtherTheory.isAlgebraic_of_det_ne_zero`: the coordinates of such a solution are algebraic.
-/

noncomputable section

open Finset Matrix

namespace FurtherTheory

section LogDerivative

variable {F L N : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup N] [Module L N]
  [Module F N] (δ : Derivation F L N)

/-- The logarithmic derivative `x⁻¹ δx`. -/
def dlog (x : L) : N :=
  x⁻¹ • δ x

/-- It turns products of non-zero elements into sums. -/
theorem dlog_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : dlog δ (x * y) = dlog δ x + dlog δ y := by
  rw [dlog, dlog, dlog, δ.leibniz, smul_add, smul_smul, smul_smul, add_comm]
  congr 1 <;> congr 1 <;> field_simp

/-- It turns integral powers into multiples. -/
theorem dlog_zpow {x : L} (hx : x ≠ 0) (n : ℤ) : dlog δ (x ^ n) = n • dlog δ x := by
  rw [dlog, dlog, δ.leibniz_zpow, smul_comm _ n, smul_smul, zpow_sub_one₀ hx, ← mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero n hx), one_mul]

/-- It turns products of families into sums. -/
theorem dlog_prod {α : Type*} (s : Finset α) (f : α → L) (hf : ∀ a ∈ s, f a ≠ 0) :
    dlog δ (∏ a ∈ s, f a) = ∑ a ∈ s, dlog δ (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dlog]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      dlog_mul δ (hf a (mem_insert_self _ _))
        (prod_ne_zero_iff.2 fun b hb => hf b (mem_insert_of_mem hb)),
      ih fun b hb => hf b (mem_insert_of_mem hb)]

end LogDerivative

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L] [Fintype ι] [DecidableEq ι]

/-- **A solution with invertible logarithmic derivative is algebraic.** -/
theorem isAlgebraic_of_det_ne_zero (A B : Matrix ι ι ℤ) (ν : ι → ℤ) (z : ι → L)
    (hz : ∀ j, z j ≠ 0 ∧ z j ≠ 1)
    (he : ∀ i, (∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) = (-1 : L) ^ ν i)
    (hdet : (A.map (Int.cast : ℤ → L) * Matrix.diagonal (fun j => 1 - 1 / z j) +
      B.map (Int.cast : ℤ → L) * Matrix.diagonal (fun j => (z j)⁻¹)).det ≠ 0) (j : ι) :
    IsAlgebraic F (z j) := by
  classical
  let K := IntermediateField.adjoin F (Set.range z)
  let w : ι → K := fun i => ⟨z i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  let δ := KaehlerDifferential.D F K
  let u : ι → K := fun i => 1 - (w i)⁻¹
  have hw : ∀ i, w i ≠ 0 := fun i h => (hz i).1 (congrArg Subtype.val h)
  have hu : ∀ i, u i ≠ 0 := fun i h => (hz i).2 <| by
    have h' : 1 - (z i)⁻¹ = 0 := congrArg Subtype.val h
    exact inv_eq_one.1 (sub_eq_zero.1 h').symm
  let v : ι → Ω[K⁄F] := fun i => ((w i)⁻¹ * (u i)⁻¹) • δ (w i)
  have hdw : ∀ i, dlog δ (w i) = u i • v i := fun i => by
    simp only [v, dlog, smul_smul]
    congr 1
    field_simp [hu i]
  have hdu : ∀ i, dlog δ (u i) = (w i)⁻¹ • v i := fun i => by
    have h1 : δ (u i) = (w i)⁻¹ ^ 2 • δ (w i) := by
      simp [u, map_sub, Derivation.leibniz_inv]
    simp only [v, dlog, h1, smul_smul]
    congr 1
    ring
  let M : Matrix ι ι K := A.map (Int.cast : ℤ → K) * Matrix.diagonal u +
    B.map (Int.cast : ℤ → K) * Matrix.diagonal fun i => (w i)⁻¹
  have hlin : ∀ i, ∑ k, M i k • v k = 0 := fun i => by
    have e : (∏ k, w k ^ A i k * u k ^ B i k) = (-1 : K) ^ ν i := by
      apply (algebraMap K L).injective
      simp only [map_prod, map_mul, map_zpow₀, map_neg, map_one, u, map_sub, map_inv₀]
      simpa [w] using he i
    have e' := congrArg (dlog δ) e
    rw [dlog_prod δ _ _ fun k _ => mul_ne_zero (zpow_ne_zero _ (hw k)) (zpow_ne_zero _ (hu k)),
      dlog_zpow δ (neg_ne_zero.2 one_ne_zero), show dlog δ (-1 : K) = 0 by simp [dlog],
      smul_zero] at e'
    refine Eq.trans (sum_congr rfl fun k _ => ?_) e'
    rw [dlog_mul δ (zpow_ne_zero _ (hw k)) (zpow_ne_zero _ (hu k)), dlog_zpow δ (hw k),
      dlog_zpow δ (hu k), hdw, hdu]
    simp [M, Matrix.add_apply, Matrix.mul_diagonal, add_smul, mul_smul, Int.cast_smul_eq_zsmul]
  have hM : M.det ≠ 0 := fun h => hdet <| by
    have := congrArg (algebraMap K L) h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext a b
    simp [M, Matrix.add_apply, Matrix.mul_diagonal, w, u]
  have hv : ∀ k, v k = 0 := fun k => by
    have h : ∑ i, M.adjugate k i • ∑ l, M i l • v l = M.det • v k := by
      simp_rw [smul_sum, smul_smul]
      rw [sum_comm]
      simp_rw [← sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      simp
    simp only [hlin, smul_zero, sum_const_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hM
  have hδ : ∀ i, δ (w i) = 0 := fun i => by
    have := hdw i
    rw [hv, smul_zero, dlog, smul_eq_zero] at this
    exact this.resolve_left (inv_ne_zero (hw i))
  have hall : ∀ x : K, δ x = 0 := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hδ i
    | algebraMap q => exact δ.map_algebraMap q
    | add x y hx hy h₁ h₂ =>
      rw [show (⟨x + y, add_mem hx hy⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, h₁, h₂, add_zero]
    | inv x hx h₁ =>
      rw [show (⟨x⁻¹, inv_mem hx⟩ : K) = (⟨x, hx⟩ : K)⁻¹ from rfl, δ.leibniz_inv, h₁, smul_zero]
    | mul x y hx hy h₁ h₂ =>
      rw [show (⟨x * y, mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, δ.leibniz, h₁, h₂,
        smul_zero, smul_zero, add_zero]
  have : Algebra.FormallyUnramified F K := ⟨by
    refine ⟨fun a b => ?_⟩
    have hbot : (⊤ : Submodule K Ω[K⁄F]) ≤ ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact hall x
    rw [(Submodule.mem_bot K).1 (hbot (Submodule.mem_top (x := a))),
      (Submodule.mem_bot K).1 (hbot (Submodule.mem_top (x := b)))]⟩
  have : Algebra.EssFiniteType F K :=
    IntermediateField.essFiniteType_iff.2
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range z))
  have := Algebra.FormallyUnramified.isSeparable F K
  exact ((Algebra.IsSeparable.isAlgebraic F K).isAlgebraic (w j)).algHom K.val

end FurtherTheory

end
