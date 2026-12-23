/-
A twist of the two matrices of a loop.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ColumnEquations
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentCoefficient
import Mathlib.Tactic.Group

/-!
# A twist of the matrices of a loop

If `A` and `D` are the matrices of a loop, then so are `A` and `D A⁻¹`.  The matrix `C` of `ℓ`-th
powers of `D A⁻¹` is that of `D` times the inverse of that of `A`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Kronecker

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius ShortProofs.QuiverMoment

/-- The relations of the twisted matrices, in a monoid that holds both legs. -/
theorem twist_monoid {M : Type*} [Monoid M] (r t a₁ a₂ : Mˣ) {d₁ d₂ : M}
    (haa : (r * a₂ * t * a₁ : M) = a₁ * r * a₂ * t)
    (hdd : t * d₁ * r * d₂ = d₂ * t * d₁ * r)
    (hda : t * d₁ * r * a₂ = a₂ * t * d₁ * ↑t⁻¹)
    (hda' : r * d₂ * t * a₁ = a₁ * r * d₂ * ↑r⁻¹) :
    t * (d₁ * ↑a₁⁻¹) * r * (d₂ * ↑a₂⁻¹) = d₂ * ↑a₂⁻¹ * t * (d₁ * ↑a₁⁻¹) * r ∧
      t * (d₁ * ↑a₁⁻¹) * r * a₂ = a₂ * t * (d₁ * ↑a₁⁻¹) * ↑t⁻¹ := by
  have e₁ : (↑a₁⁻¹ * r * a₂ : M) = r * a₂ * t * ↑a₁⁻¹ * ↑t⁻¹ := by
    rw [← Units.mul_left_inj t, ← Units.mul_left_inj a₁, ← Units.mul_right_inj a₁]
    simp [mul_assoc] at haa ⊢
    exact haa
  have e₂ : (↑a₁⁻¹ * r * d₂ : M) = r * d₂ * ↑r⁻¹ * ↑a₁⁻¹ * ↑t⁻¹ := by
    rw [← Units.mul_left_inj t, ← Units.mul_left_inj a₁, ← Units.mul_right_inj a₁]
    simp [mul_assoc] at hda' ⊢
    exact hda'
  have e₃ : (↑a₂⁻¹ * t * d₁ : M) = t * d₁ * ↑t⁻¹ * ↑a₂⁻¹ * ↑r⁻¹ := by
    rw [← Units.mul_left_inj r, ← Units.mul_left_inj a₂, ← Units.mul_right_inj a₂]
    simp [mul_assoc] at hda ⊢
    exact hda
  have e₄ : (↑a₁⁻¹ * ↑t⁻¹ * ↑a₂⁻¹ : M) = ↑t⁻¹ * ↑a₂⁻¹ * ↑r⁻¹ * ↑a₁⁻¹ * r := by
    have h : r * a₂ * t * a₁ = a₁ * r * a₂ * t := Units.ext haa
    have h' : a₂ * t * a₁ = r⁻¹ * a₁ * r * a₂ * t := by
      rw [mul_assoc r⁻¹, mul_assoc r⁻¹, mul_assoc r⁻¹, ← h]
      group
    have e : a₁⁻¹ * t⁻¹ * a₂⁻¹ = t⁻¹ * a₂⁻¹ * r⁻¹ * a₁⁻¹ * r := by
      simpa [mul_assoc] using congrArg Inv.inv h'
    exact congrArg Units.val e
  constructor
  · calc t * (d₁ * ↑a₁⁻¹) * r * (d₂ * ↑a₂⁻¹) = t * d₁ * (↑a₁⁻¹ * r * d₂) * ↑a₂⁻¹ := by
          simp only [mul_assoc]
      _ = (t * d₁ * r * d₂) * ↑r⁻¹ * (↑a₁⁻¹ * ↑t⁻¹ * ↑a₂⁻¹) := by
          rw [e₂]; simp only [mul_assoc]
      _ = d₂ * (t * d₁ * ↑t⁻¹ * ↑a₂⁻¹ * ↑r⁻¹) * ↑a₁⁻¹ * r := by
          rw [hdd, e₄]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by
          rw [← e₃]; simp only [mul_assoc]
  · calc t * (d₁ * ↑a₁⁻¹) * r * a₂ = t * d₁ * (↑a₁⁻¹ * r * a₂) := by simp only [mul_assoc]
      _ = (t * d₁ * r * a₂) * t * ↑a₁⁻¹ * ↑t⁻¹ := by rw [e₁]; simp only [mul_assoc]
      _ = _ := by rw [hda]; simp [mul_assoc]

section Twist

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}
  {A A' D : Matrix (Fin N) (Fin N) B}

/-- The images of the matrices of a loop are the matrices of a loop. -/
theorem isLoopPair_map {C : Type*} [Ring C] [Algebra k C] (h : IsLoopPair q A D) (f : B →ₐ[k] C) :
    IsLoopPair q (A.map f) (D.map f) :=
  (loopRelation_map_iff f).1 fun a b r => congrArg f ((loopRelation_forall q A D).2 h a b r)

/-- **A twist of the matrices of a loop.** -/
theorem isLoopPair_mul_inv (h : IsLoopPair q A D) (h₁ : A * A' = 1) (h₂ : A' * A = 1) :
    IsLoopPair q A (D * A') := by
  let r : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨rMat q N, rMat q⁻¹ N, rMat_mul_inv q N, rMat_inv_mul q N⟩
  let t : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ :=
    ⟨rMat21 q N, rMat21 q⁻¹ N, rMat21_mul_inv q N, rMat21_inv_mul q N⟩
  let a₁ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ := ⟨legOne A N, legOne A' N,
    by rw [kronecker_one_mul, h₁, one_kronecker_one],
    by rw [kronecker_one_mul, h₂, one_kronecker_one]⟩
  let a₂ : (Matrix (Fin N × Fin N) (Fin N × Fin N) B)ˣ := ⟨legTwo N A, legTwo N A',
    by rw [one_kronecker_mul, h₁, one_kronecker_one],
    by rw [one_kronecker_mul, h₂, one_kronecker_one]⟩
  have l₁ : legOne D N * (a₁⁻¹).val = legOne (D * A') N := kronecker_one_mul D A'
  have l₂ : legTwo N D * (a₂⁻¹).val = legTwo N (D * A') := one_kronecker_mul D A'
  have hda' : rMat q N * legTwo N D * rMat21 q N * legOne A N =
      legOne A N * rMat q N * legTwo N D * rMat q⁻¹ N := by
    have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) h.da
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      submatrix_submatrix, Prod.swap_swap_eq, submatrix_id_id] using e
  have haa' : rMat q N * legTwo N A * rMat21 q N * legOne A N =
      legOne A N * rMat q N * legTwo N A * rMat21 q N := by
    have e := congrArg (fun M => M.submatrix Prod.swap Prod.swap) h.aa
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      submatrix_submatrix, Prod.swap_swap_eq, submatrix_id_id] using e
  obtain ⟨e₁, e₂⟩ := twist_monoid r t a₁ a₂ (d₁ := legOne D N) (d₂ := legTwo N D) haa' h.dd h.da
    hda'
  rw [l₁] at e₁ e₂
  rw [l₂] at e₁
  exact ⟨h.aa, e₁, e₂⟩

end Twist

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N ℓ : ℕ}

/-- **The matrix of `ℓ`-th powers of the twisted matrix.** -/
theorem map_reflectionCoeff_twist (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (fA fD fX : ReflectionAlgebra q N →ₐ[k] B)
    (h : IsLoopPair q ((reflGen q N).map fA) ((reflGen q N).map fD))
    (hX : (reflGen q N).map fX = (reflGen q N).map fD * (reflInv q N).map fA) :
    (reflectionCoeff q N ℓ).map fX =
      (reflectionCoeff q N ℓ).map fD * (reflectionCoeffInv q N ℓ).map fA := by
  obtain ⟨GA, hGA, hvA⟩ := exists_model_hom fA true
  obtain ⟨GD, hGD, hvD⟩ := exists_model_hom fD true
  obtain ⟨GX, hGX, hvX⟩ := exists_model_hom fX true
  obtain ⟨-, hg₁, hg₂⟩ := isReflection_reflGen (N := N) q
  set A := (reflGen q N).map fA
  set A' := (reflInv q N).map fA
  set D := (reflGen q N).map fD
  have hA₁ : A * A' = 1 := by rw [← Matrix.map_mul, hg₁, map_one_matrix]
  have hA₂ : A' * A = 1 := by rw [← Matrix.map_mul, hg₂, map_one_matrix]
  set z := modelGen q N B
  set MA := modelMat (q := q) true A
  set MA' := modelMat (q := q) true A'
  set MD := modelMat (q := q) true D
  have hT := (exch_planePsi (q := q) (N := N) true true (Or.inl rfl)).map (opPlane q N B)
  have hP : IsLoopPair q MA MD := (isLoopPair_map h (opBase q N B)).gauge hT
    (commute_map_opBase_opPlane A _) (commute_map_opBase_opPlane D _)
  have cA : IsCross q true z MA := isCross_model true A
  have cD : IsCross q true z MD := isCross_model true D
  have a₁ : MA * MA' = 1 := modelMat_true_mul hA₁
  have a₂ : MA' * MA = 1 := modelMat_true_mul hA₂
  have pP : IsPlane q (z * MD) := isPlane_mul_of_cross_true isPlane_modelGen hP.dd cD
  have cAP : IsCross q false (z * MD) MA := loop_cross_left hP cA
  have pP' : IsPlane q (z * MD * MA') := isPlane_mul_inv pP hP.aa cAP a₁ a₂
  have cAP' : IsCross q false (z * MD * MA') MA := cross_false_mul_inv hP.aa cAP a₁ a₂
  have eP := map_pow_row_mul hq hℓ hℓ1 isPlane_modelGen GD hGD cD
  have eP' := map_pow_row_mul hq hℓ hℓ1 pP' GA hGA cAP'
  have eX := map_pow_row_mul hq hℓ hℓ1 isPlane_modelGen GX hGX (isCross_model true _)
  rw [hX, ← modelMat_mul_modelMat, ← Matrix.mul_assoc] at eX
  rw [Matrix.mul_assoc (z * MD), a₂, Matrix.mul_one] at eP'
  have hC : (reflectionCoeff q N ℓ).map GA * (reflectionCoeffInv q N ℓ).map GA = 1 := by
    rw [← Matrix.map_mul, reflectionCoeff_mul_inv hq hℓ hℓ1, map_one_matrix]
  have hrow : (z * MD * MA').map (· ^ ℓ) =
      powerRow q N ℓ B * (reflectionCoeff q N ℓ).map GD * (reflectionCoeffInv q N ℓ).map GA := by
    rw [powerRow, ← eP, eP', Matrix.mul_assoc _ ((reflectionCoeff q N ℓ).map GA), hC,
      Matrix.mul_one]
  rw [eX, Matrix.mul_assoc] at hrow
  exact (actsBy_map hvX _).eq_of_row_eq (show ℓ ≠ 0 by omega)
    ((actsBy_map hvD _).mul (actsBy_map hvA _)) hrow

end FurtherTheory.QuiverAzumaya
