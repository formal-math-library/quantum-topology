/-
An edge from a loop.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Large
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopGauss
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ColumnEquations
import Mathlib.Tactic.Group

/-!
# An edge from a loop

Let `A`, `D` be the matrices of a loop and `D = U L` a factorisation.  The corrected factor `S` of
`D` separates the two ends of the loop: `A S` and a multiple of `(A S)⁻¹ (D⁻¹ - 1)` are the matrices
of an arrow between different vertices.
-/

noncomputable section

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

section Units

/-- The exchanges of the inverse matrices. -/
theorem edge_group {G : Type*} [Group G] {r t x₁ x₂ y₁ y₂ : G} (hx : t * x₁ * x₂ = x₂ * x₁ * r)
    (hx' : r * x₂ * x₁ = x₁ * x₂ * t) (hy : y₁ * t⁻¹ * x₂ = r * x₂ * y₁)
    (hy' : y₂ * r⁻¹ * x₁ = t * x₁ * y₂)
    (hyy : y₂ * r⁻¹ * y₁ * t⁻¹ = r⁻¹ * y₁ * t⁻¹ * y₂) :
    r * x₂⁻¹ * x₁⁻¹ = x₁⁻¹ * x₂⁻¹ * t ∧
      r * (x₂⁻¹ * y₂) * x₁⁻¹ = x₁⁻¹ * (x₂⁻¹ * y₂) * r⁻¹ ∧
      x₁⁻¹ * y₁ * x₂⁻¹ * t = t⁻¹ * x₂⁻¹ * (x₁⁻¹ * y₁) ∧
      r * (x₂⁻¹ * y₂) * (x₁⁻¹ * y₁) = x₁⁻¹ * y₁ * (x₂⁻¹ * y₂) * t := by
  have e₁ : r * x₂⁻¹ * x₁⁻¹ = x₁⁻¹ * x₂⁻¹ * t := by
    calc r * x₂⁻¹ * x₁⁻¹ = x₁⁻¹ * x₂⁻¹ * (x₂ * x₁ * r) * x₂⁻¹ * x₁⁻¹ := by group
      _ = x₁⁻¹ * x₂⁻¹ * t := by rw [← hx]; group
  have e₂ : y₂ * x₁⁻¹ = x₁⁻¹ * t⁻¹ * y₂ * r⁻¹ := by
    calc y₂ * x₁⁻¹ = x₁⁻¹ * t⁻¹ * (t * x₁ * y₂) * x₁⁻¹ := by group
      _ = x₁⁻¹ * t⁻¹ * y₂ * r⁻¹ := by rw [← hy']; group
  have e₃ : y₁ * x₂⁻¹ = x₂⁻¹ * r⁻¹ * y₁ * t⁻¹ := by
    calc y₁ * x₂⁻¹ = x₂⁻¹ * r⁻¹ * (r * x₂ * y₁) * x₂⁻¹ := by group
      _ = x₂⁻¹ * r⁻¹ * y₁ * t⁻¹ := by rw [← hy]; group
  refine ⟨e₁, ?_, ?_, ?_⟩
  · calc r * (x₂⁻¹ * y₂) * x₁⁻¹ = r * x₂⁻¹ * (y₂ * x₁⁻¹) := by group
      _ = (r * x₂⁻¹ * x₁⁻¹) * t⁻¹ * y₂ * r⁻¹ := by rw [e₂]; group
      _ = x₁⁻¹ * (x₂⁻¹ * y₂) * r⁻¹ := by rw [e₁]; group
  · calc x₁⁻¹ * y₁ * x₂⁻¹ * t = x₁⁻¹ * (y₁ * x₂⁻¹) * t := by group
      _ = (r * x₂ * x₁)⁻¹ * y₁ := by rw [e₃]; group
      _ = t⁻¹ * x₂⁻¹ * (x₁⁻¹ * y₁) := by rw [hx']; group
  · calc r * (x₂⁻¹ * y₂) * (x₁⁻¹ * y₁) = r * x₂⁻¹ * (y₂ * x₁⁻¹) * y₁ := by group
      _ = (r * x₂⁻¹ * x₁⁻¹) * t⁻¹ * y₂ * r⁻¹ * y₁ := by rw [e₂]; group
      _ = x₁⁻¹ * x₂⁻¹ * (y₂ * r⁻¹ * y₁ * t⁻¹) * t := by rw [e₁]; group
      _ = x₁⁻¹ * (x₂⁻¹ * r⁻¹ * y₁ * t⁻¹) * y₂ * t := by rw [hyy]; group
      _ = x₁⁻¹ * y₁ * (x₂⁻¹ * y₂) * t := by rw [← e₃]; group

/-- The exchange of `x` with itself from that of `x s⁻¹`. -/
theorem loop_group {G : Type*} [Group G] {r t x₁ x₂ s₁ s₂ : G}
    (ha : t * (x₁ * s₁⁻¹) * r * (x₂ * s₂⁻¹) = x₂ * s₂⁻¹ * t * (x₁ * s₁⁻¹) * r)
    (hx : s₁ * x₂ = r * x₂ * s₁) (hx' : s₂ * x₁ = t * x₁ * s₂) (hs : r * s₂ * s₁ = s₁ * s₂ * r) :
    t * x₁ * x₂ = x₂ * x₁ * r := by
  have e₁ : s₁⁻¹ * r * x₂ = x₂ * s₁⁻¹ := by
    calc s₁⁻¹ * r * x₂ = s₁⁻¹ * (r * x₂ * s₁) * s₁⁻¹ := by group
      _ = x₂ * s₁⁻¹ := by rw [← hx]; group
  have e₂ : s₂⁻¹ * t * x₁ = x₁ * s₂⁻¹ := by
    calc s₂⁻¹ * t * x₁ = s₂⁻¹ * (t * x₁ * s₂) * s₂⁻¹ := by group
      _ = x₁ * s₂⁻¹ := by rw [← hx']; group
  calc t * x₁ * x₂ = t * x₁ * (x₂ * s₁⁻¹) * s₂⁻¹ * s₂ * s₁ := by group
    _ = t * (x₁ * s₁⁻¹) * r * (x₂ * s₂⁻¹) * s₂ * s₁ := by rw [← e₁]; group
    _ = x₂ * (s₂⁻¹ * t * x₁) * s₁⁻¹ * (r * s₂ * s₁) := by rw [ha]; group
    _ = x₂ * x₁ * r := by rw [e₂, hs]; group

/-- The relations of an arrow for `x` and `x⁻¹ (y - 1)`. -/
theorem edge_ring {T : Type*} [Ring T] {r t x₁ x₂ y₁ y₂ : Tˣ} {f : T}
    (hx : t * x₁ * x₂ = x₂ * x₁ * r) (hx' : r * x₂ * x₁ = x₁ * x₂ * t)
    (hy : y₁ * t⁻¹ * x₂ = r * x₂ * y₁) (hy' : y₂ * r⁻¹ * x₁ = t * x₁ * y₂)
    (hyy : y₂ * r⁻¹ * y₁ * t⁻¹ = r⁻¹ * y₁ * t⁻¹ * y₂)
    (hf : (t : T) - ↑r⁻¹ = f) (hf' : (r : T) - ↑t⁻¹ = f) (fx : f * x₁ = x₂ * f)
    (fx' : f * x₂ = x₁ * f) (fy : f * y₁ = y₂ * f) :
    (↑x₂⁻¹ * (y₂ - 1) * ↑r⁻¹ * x₁ : T) = x₁ * r * (↑x₂⁻¹ * (y₂ - 1)) + f ∧
      (r * (↑x₂⁻¹ * (y₂ - 1)) * (↑x₁⁻¹ * (y₁ - 1)) : T) =
        ↑x₁⁻¹ * (y₁ - 1) * (↑x₂⁻¹ * (y₂ - 1)) * t := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := edge_group hx hx' hy hy' hyy
  have e₅ : x₁ * r * x₂⁻¹ = x₂⁻¹ * t * x₁ := by
    calc x₁ * r * x₂⁻¹ = x₂⁻¹ * (x₂ * x₁ * r) * x₂⁻¹ := by group
      _ = x₂⁻¹ * t * x₁ := by rw [← hx]; group
  replace e₁ := congrArg Units.val e₁
  replace e₂ := congrArg Units.val e₂
  replace e₃ := congrArg Units.val e₃
  replace e₄ := congrArg Units.val e₄
  replace e₅ := congrArg Units.val e₅
  replace hy' := congrArg Units.val hy'
  simp only [Units.val_mul] at e₁ e₂ e₃ e₄ e₅ hy'
  have k₁ : (↑x₂⁻¹ * t * x₁ : T) = ↑x₂⁻¹ * ↑r⁻¹ * x₁ + f := by
    rw [sub_eq_iff_eq_add'.1 hf, mul_add, add_mul, mul_assoc _ f, fx, Units.inv_mul_cancel_left]
  have k₂ : (f * ↑x₂⁻¹ : T) = ↑x₁⁻¹ * f := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, fx', Units.inv_mul_cancel_left]
  have k₃ : (f * ↑x₁⁻¹ : T) = ↑x₂⁻¹ * f := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, fx, Units.inv_mul_cancel_left]
  constructor
  · calc (↑x₂⁻¹ * (y₂ - 1) * ↑r⁻¹ * x₁ : T)
        = ↑x₂⁻¹ * (y₂ * ↑r⁻¹ * x₁) - ↑x₂⁻¹ * ↑r⁻¹ * x₁ := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
      _ = ↑x₂⁻¹ * t * x₁ * y₂ - (↑x₂⁻¹ * t * x₁ - f) := by
          rw [hy', k₁, add_sub_cancel_right, ← k₁]
          simp only [mul_assoc]
      _ = x₁ * r * (↑x₂⁻¹ * (y₂ - 1)) + f := by
          rw [← e₅, mul_sub, mul_one, mul_sub, ← mul_assoc, sub_sub_eq_add_sub, add_sub_right_comm]
  · have k₄ : f * (↑x₂⁻¹ * (↑x₁⁻¹ * y₁)) = ↑x₁⁻¹ * (↑x₂⁻¹ * y₂) * f := by
      rw [← mul_assoc, k₂, mul_assoc, ← mul_assoc f, k₃, mul_assoc _ f, fy]
      simp only [mul_assoc]
    have k₅ : (r * ↑x₂⁻¹ * (↑x₁⁻¹ * y₁) : T) =
        ↑t⁻¹ * ↑x₂⁻¹ * (↑x₁⁻¹ * y₁) + ↑x₁⁻¹ * (↑x₂⁻¹ * y₂) * f := by
      rw [← k₄, sub_eq_iff_eq_add'.1 hf', add_mul, add_mul, mul_assoc f]
    have k₆ : (↑x₁⁻¹ * (↑x₂⁻¹ * y₂) * t : T) =
        ↑x₁⁻¹ * (↑x₂⁻¹ * y₂) * ↑r⁻¹ + ↑x₁⁻¹ * (↑x₂⁻¹ * y₂) * f := by
      rw [← mul_add, ← sub_eq_iff_eq_add'.1 hf]
    calc (r * (↑x₂⁻¹ * (y₂ - 1)) * (↑x₁⁻¹ * (y₁ - 1)) : T)
        = r * (↑x₂⁻¹ * y₂) * (↑x₁⁻¹ * y₁) - r * (↑x₂⁻¹ * y₂) * ↑x₁⁻¹ -
            r * ↑x₂⁻¹ * (↑x₁⁻¹ * y₁) + r * ↑x₂⁻¹ * ↑x₁⁻¹ := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
          abel
      _ = ↑x₁⁻¹ * y₁ * (↑x₂⁻¹ * y₂) * t - ↑x₁⁻¹ * y₁ * ↑x₂⁻¹ * t -
            ↑x₁⁻¹ * (↑x₂⁻¹ * y₂) * t + ↑x₁⁻¹ * ↑x₂⁻¹ * t := by
          rw [e₁, e₂, e₃, e₄, k₅, k₆]
          abel
      _ = ↑x₁⁻¹ * (y₁ - 1) * (↑x₂⁻¹ * (y₂ - 1)) * t := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
          abel

end Units

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}
  {A A' D D' S S' : Matrix (Fin N) (Fin N) B}

/-- **An edge from a loop.** -/
theorem isEdgePair_of_loop (h : IsLoopPair q A D) (hA : A * A' = 1) (hA' : A' * A = 1)
    (hD : D * D' = 1) (hD' : D' * D = 1) (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S')
    (hx : legOne S N * legTwo N (A * S) = rMat q N * legTwo N (A * S) * legOne S N)
    (hφ : rMat21 q N * legOne D N * rMat q N * legTwo N (A * S) = legTwo N (A * S) * legOne D N)
    (hc : (q : k) - ↑q⁻¹ ≠ 0) :
    IsEdgePair q (A * S) (((q : k) - ↑q⁻¹)⁻¹ • (S' * A' * (D' - 1))) := by
  set X := A * S with hX
  set X' := S' * A'
  have hXX' : X * X' = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hS.t_mul, Matrix.one_mul, hA]
  have hX'X : X' * X = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A', hA', Matrix.one_mul, hS.t'_mul]
  have inv₁ : ∀ {P P' : Matrix (Fin N) (Fin N) B}, P * P' = 1 → legOne P N * legOne P' N = 1 :=
    fun h => by rw [kronecker_one_mul, h, one_kronecker_one]
  have inv₂ : ∀ {P P' : Matrix (Fin N) (Fin N) B}, P * P' = 1 → legTwo N P * legTwo N P' = 1 :=
    fun h => by rw [one_kronecker_mul, h, one_kronecker_one]
  let r : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨rMat q N, rMat q⁻¹ N, rMat_mul_inv q N, rMat_inv_mul q N⟩
  let t : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨rMat21 q N, rMat21 q⁻¹ N, rMat21_mul_inv q N, rMat21_inv_mul q N⟩
  let x₁ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legOne X N, legOne X' N, inv₁ hXX', inv₁ hX'X⟩
  let x₂ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legTwo N X, legTwo N X', inv₂ hXX', inv₂ hX'X⟩
  let y₁ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legOne D' N, legOne D N, inv₁ hD', inv₁ hD⟩
  let y₂ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legTwo N D', legTwo N D, inv₂ hD', inv₂ hD⟩
  let s₁ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legOne S N, legOne S' N, inv₁ hS.t_mul, inv₁ hS.t'_mul⟩
  let s₂ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨legTwo N S, legTwo N S', inv₂ hS.t_mul, inv₂ hS.t'_mul⟩
  have hXS : X * S' = A := by rw [Matrix.mul_assoc, hS.t_mul, Matrix.mul_one]
  have a₁ : legOne X N * legOne S' N = legOne A N := by rw [kronecker_one_mul, hXS]
  have a₂ : legTwo N X * legTwo N S' = legTwo N A := by rw [one_kronecker_mul, hXS]
  -- the relations and their flips
  have haa : t * (x₁ * s₁⁻¹) * r * (x₂ * s₂⁻¹) = x₂ * s₂⁻¹ * t * (x₁ * s₁⁻¹) * r :=
    Units.ext (show rMat21 q N * (legOne X N * legOne S' N) * rMat q N *
      (legTwo N X * legTwo N S') = legTwo N X * legTwo N S' * rMat21 q N *
        (legOne X N * legOne S' N) * rMat q N by rw [a₁, a₂]; exact h.aa)
  have haa' : r * (x₂ * s₂⁻¹) * t * (x₁ * s₁⁻¹) = x₁ * s₁⁻¹ * r * (x₂ * s₂⁻¹) * t := by
    have e : rMat q N * legTwo N A * rMat21 q N * legOne A N =
        legOne A N * rMat q N * legTwo N A * rMat21 q N := by
      have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) h.aa
      simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
        submatrix_submatrix, Prod.swap_swap_eq, submatrix_id_id] using e
    rw [← a₁, ← a₂] at e
    exact Units.ext e
  have hsx : s₁ * x₂ = r * x₂ * s₁ := Units.ext hx
  have hsx' : s₂ * x₁ = t * x₁ * s₂ := by
    have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) hx
    simp only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] at e
    exact Units.ext e
  have hss : r * s₂ * s₁ = s₁ * s₂ * r := Units.ext hS.exch
  have hss' : t * s₁ * s₂ = s₂ * s₁ * t := by
    have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) hS.exch
    simp only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] at e
    exact Units.ext e
  have hxx := loop_group haa hsx hsx' hss
  have hxx' := loop_group haa' hsx' hsx hss'
  have hyx : t * y₁⁻¹ * r * x₂ = x₂ * y₁⁻¹ := Units.ext hφ
  have hyx' : r * y₂⁻¹ * t * x₁ = x₁ * y₂⁻¹ := by
    have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) hφ
    simp only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      submatrix_submatrix, Prod.swap_swap_eq, submatrix_id_id] at e
    exact Units.ext e
  have hyy : t * y₁⁻¹ * r * y₂⁻¹ = y₂⁻¹ * t * y₁⁻¹ * r := Units.ext h.dd
  have hy : y₁ * t⁻¹ * x₂ = r * x₂ * y₁ := by
    calc y₁ * t⁻¹ * x₂ = y₁ * t⁻¹ * (x₂ * y₁⁻¹) * y₁ := by group
      _ = r * x₂ * y₁ := by rw [← hyx]; group
  have hy' : y₂ * r⁻¹ * x₁ = t * x₁ * y₂ := by
    calc y₂ * r⁻¹ * x₁ = y₂ * r⁻¹ * (x₁ * y₂⁻¹) * y₂ := by group
      _ = t * x₁ * y₂ := by rw [← hyx']; group
  have hyy' : y₂ * r⁻¹ * y₁ * t⁻¹ = r⁻¹ * y₁ * t⁻¹ * y₂ := by
    simpa [mul_assoc] using congrArg Inv.inv hyy
  set c : k := (q : k) - ↑q⁻¹
  have fl : ∀ P : Matrix (Fin N) (Fin N) B,
      (c • flipMat B N N) * legOne P N = legTwo N P * (c • flipMat B N N) ∧
        (c • flipMat B N N) * legTwo N P = legOne P N * (c • flipMat B N N) := fun P => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← legTwo_mul_flipMat,
      ← legOne_mul_flipMat]
    exact ⟨rfl, rfl⟩
  obtain ⟨e₁, e₂⟩ := edge_ring (f := c • flipMat B N N) hxx hxx' hy hy' hyy'
    (sub_eq_of_eq_add' (rMat21_eq_inv_add_flip q N))
    (sub_eq_of_eq_add' (rMat_eq_inv_add_flip q N)) (fl X).1 (fl X).2 (fl D').1
  have d₁ : legOne (c⁻¹ • (X' * (D' - 1))) N = c⁻¹ • (legOne X' N * (legOne D' N - 1)) := by
    have e : legOne (D' - 1) N = legOne D' N - 1 := eq_sub_of_add_eq (by
      rw [← one_kronecker_one, ← Matrix.add_kronecker, sub_add_cancel])
    rw [← e, kronecker_one_mul]
    exact Matrix.smul_kronecker _ _ _
  have d₂ : legTwo N (c⁻¹ • (X' * (D' - 1))) = c⁻¹ • (legTwo N X' * (legTwo N D' - 1)) := by
    have e : legTwo N (D' - 1) = legTwo N D' - 1 := eq_sub_of_add_eq (by
      rw [← one_kronecker_one, ← Matrix.kronecker_add, sub_add_cancel])
    rw [← e, one_kronecker_mul]
    exact Matrix.kronecker_smul _ _ _
  refine ⟨congrArg Units.val hxx', ?_, ?_⟩
  · change rMat q N * legTwo N (c⁻¹ • (X' * (D' - 1))) * legOne (c⁻¹ • (X' * (D' - 1))) N =
      legOne (c⁻¹ • (X' * (D' - 1))) N * legTwo N (c⁻¹ • (X' * (D' - 1))) * rMat21 q N
    rw [d₁, d₂]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (c⁻¹ • c⁻¹ • ·) e₂
  · change legTwo N (c⁻¹ • (X' * (D' - 1))) * rMat q⁻¹ N * legOne X N =
      legOne X N * rMat q N * legTwo N (c⁻¹ • (X' * (D' - 1))) + flipMat B N N
    rw [d₂]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    exact (congrArg (c⁻¹ • ·) e₁).trans (by rw [smul_add, inv_smul_smul₀ hc]; rfl)

/-- The edge of a loop and its moment matrices. -/
theorem exists_isEdgePair_of_loop {U U' L L' : Matrix (Fin N) (Fin N) B}
    (hUL : IsUpperLower D U U' L L') {s : ℕ} (hq : q ^ (2 * s + 1) = 1) (hc : (q : k) - ↑q⁻¹ ≠ 0)
    (h : IsLoopPair q A D) (hA : A * A' = 1) (hA' : A' * A = 1) (hD : D * D' = 1)
    (hD' : D' * D = 1) : ∃ X Y, IsEdgePair q X Y ∧ 1 + ((q : k) - ↑q⁻¹) • (X * Y) = D' ∧
      1 + ((q : k) - ↑q⁻¹) • (Y * X) =
        Matrix.diagonal (fun i => U' i i ^ s) * U' * (D * A' * D' * A) * lowerFactor U L' s := by
  have hS := exch_lowerFactor hUL hq h.dd
  have hφ := lowerFactor_cross_self hUL hq h.dd
  set S := lowerFactor U L' s
  set S' := Matrix.diagonal (fun i => U' i i ^ s) * L
  have e : legTwo N S * legOne D N =
      rMat21 q N * legOne D N * rMat21 q⁻¹ N * legTwo N S := by
    have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) hφ
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] using e
  have hda : rMat21 q N * legOne D N * rMat q N * legTwo N (A * S) =
      legTwo N (A * S) * legOne D N := by
    have l : legTwo N (A * S) = legTwo N A * legTwo N S := (one_kronecker_mul A S).symm
    have hda : rMat21 q N * legOne D N * rMat q N * legTwo N A =
        legTwo N A * rMat21 q N * legOne D N * rMat21 q⁻¹ N := h.da
    rw [l, ← Matrix.mul_assoc, hda, Matrix.mul_assoc (legTwo N A) (legTwo N S), e]
    simp only [Matrix.mul_assoc]
  set c : k := (q : k) - ↑q⁻¹
  have hX : A * S * (S' * A') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hS.t_mul, Matrix.one_mul, hA]
  have hX' : S' * A' * (A * S) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A', hA', Matrix.one_mul, hS.t'_mul]
  have hSD : S' * D' = Matrix.diagonal (fun i => U' i i ^ s) * U' := by
    have e : D * (L' * U') = 1 := by
      rw [hUL.eq_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, hUL.mul_lower', Matrix.one_mul,
        hUL.mul_upper']
    have e' : D' = L' * U' := by
      rw [← Matrix.mul_one D', ← e, ← Matrix.mul_assoc, hD', Matrix.one_mul]
    rw [e', Matrix.mul_assoc, ← Matrix.mul_assoc L, hUL.mul_lower', Matrix.one_mul]
  refine ⟨A * S, c⁻¹ • (S' * A' * (D' - 1)), isEdgePair_of_loop h hA hA' hD hD' hS
    (lowerFactor_cross_row hUL hq hda) hda hc, ?_, ?_⟩
  · rw [Matrix.mul_smul, smul_inv_smul₀ hc, ← Matrix.mul_assoc, hX, Matrix.one_mul,
      add_sub_cancel]
  · rw [Matrix.smul_mul, smul_inv_smul₀ hc, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hX',
      add_sub_cancel, ← hSD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D' D, hD', Matrix.one_mul]

/-- **A representation of a loop is large** if the corner blocks of its second matrix and of its
moment matrix are invertible and the representations of an arrow are large. -/
theorem le_finrank_of_loop {k : Type} [Field k] {q : kˣ} {ℓ s : ℕ} (hE : HasLargeEdges ℓ q N N)
    (hq : q ^ (2 * s + 1) = 1) (hc : (q : k) - ↑q⁻¹ ≠ 0) {W : Type} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Nontrivial W] {A D A' D' : Matrix (Fin N) (Fin N) (Module.End k W)}
    (h : IsLoopPair q A D) (hA : A * A' = 1) (hA' : A' * A = 1) (hD : D * D' = 1)
    (hD' : D' * D = 1) (hD₀ : HasCorners D) (hμ : HasCorners (D * A' * D' * A)) :
    ℓ ^ (N * N) ≤ Module.finrank k W := by
  obtain ⟨U, U', L, L', hUL⟩ := hD₀.exists_isUpperLower
  obtain ⟨X, Y, hXY, hD₁, hD₂⟩ := exists_isEdgePair_of_loop hUL hq hc h hA hA' hD hD'
  refine hE W X Y D hXY (by rw [hD₁, hD']) (by rw [hD₁, hD]) hD₀ ?_
  have hS := exch_lowerFactor hUL hq h.dd
  obtain ⟨d, d'⟩ := lowerFactor_mul_inv hUL s
  rw [hD₂]
  refine hμ.mul_mul ((Matrix.blockTriangular_diagonal _).mul hUL.upper')
    (hUL.upper.mul (Matrix.blockTriangular_diagonal fun i => U i i ^ s)) ?_ ?_
    (hUL.lower'.mul (Matrix.blockTriangular_diagonal _))
    ((Matrix.blockTriangular_diagonal _).mul hUL.lower) hS.t_mul hS.t'_mul
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U', hUL.upper'_mul, Matrix.one_mul, d']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), d, Matrix.one_mul, hUL.mul_upper']

end FurtherTheory.QuiverAzumaya

end
