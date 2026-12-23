/-
The values of the pairing on products of coordinates of three-space.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PairingAlgebra
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The pairing on products of coordinates

With the standard basis `e` of three-space, the pairing of a two-form `ℓ` on pairs with the form
`dx_d`, with `dx_(i+1) ∧ dx_(i+2)`, and with the volume form times `ζ` reads the component of
bidegree `(0,2)`, `(1,1)` and `(2,0)` of `ℓ`.

## Main results

* `Gauge.AxelrodSinger.kernelPairing_coordOne`, `Gauge.AxelrodSinger.kernelPairing_coordTwo`,
  `Gauge.AxelrodSinger.kernelPairing_coordThree`.
* `Gauge.AxelrodSinger.extDeriv_smul_coordWedge`: the derivative of a function times a product.

This file contains lemmas and auxiliary definitions only.
-/

open Module
open scoped ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

/-- The coordinates of three-space. -/
def coordinate (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord i)

theorem coordinate_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : coordinate i x = x i := by
  simp [coordinate]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {M : Type*} [TopologicalSpace M]
  {P : PrincipalBundle G M}
  (ℓ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
  (p q : P.E) (ξ ζ : E)

/-- The standard basis is the one of the coordinates. -/
theorem basisFun_eq_single :
    ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = fun i => EuclideanSpace.single i (1 : ℝ) := by
  funext i
  simp

/-- The pairing with `dx_d ⊗ ζ` reads the component of bidegree `(0,2)`. -/
theorem kernelPairing_coordOne (d : Fin 3) :
    kernelPairing (fun _ _ => ℓ) (fun _ => scalarTimes (coordWedge ![coordinate d]) ζ) p q ξ
        ![] (fun i => EuclideanSpace.single i 1) =
      ℓ ![(0, EuclideanSpace.single (d + 1) 1), (0, EuclideanSpace.single (d + 2) 1)] ξ ζ := by
  obtain ⟨τ, h0, h1, h2, hs⟩ : ∃ τ : Equiv.Perm (Fin 3), τ 0 = d + 1 ∧ τ 1 = d + 2 ∧ τ 2 = d ∧
      Equiv.Perm.sign τ = 1 := by
    revert d; decide
  have key := kernelPairing_coordWedge (L := fun _ _ => ℓ)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (k := 0) rfl τ ![d]
    (fun j => by fin_cases j; exact h2) p q ξ ζ ![]
    (fun _ => scalarTimes (coordWedge ![coordinate d]) ζ)
    (by congr 2; funext j; fin_cases j; rfl)
  rw [basisFun_eq_single, hs] at key
  rw [key]
  simp only [Units.val_one, Int.cast_one, one_mul]
  congr 3
  funext i
  fin_cases i <;> simp [Fin.append, Fin.addCases, Fin.castLT, ← h0, ← h1]

/-- The pairing with `dx_(i+1) ∧ dx_(i+2) ⊗ ζ` reads the component of bidegree `(1,1)`. -/
theorem kernelPairing_coordTwo (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    kernelPairing (fun _ _ => ℓ)
        (fun _ => scalarTimes (coordWedge ![coordinate (i + 1), coordinate (i + 2)]) ζ) p q ξ
        ![x] (fun j => EuclideanSpace.single j 1) =
      -ℓ ![(x, 0), (0, EuclideanSpace.single i 1)] ξ ζ := by
  obtain ⟨τ, h0, h1, h2, h3, hs⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 3 ∧ τ 1 = i.castSucc ∧
      τ 2 = (i + 1).castSucc ∧ τ 3 = (i + 2).castSucc ∧ Equiv.Perm.sign τ = -1 := by
    revert i; decide
  have key := kernelPairing_coordWedge (L := fun _ _ => ℓ)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (k := 1) rfl τ ![i + 1, i + 2]
    (fun j => by fin_cases j <;> [exact h2; exact h3]) p q ξ ζ ![x]
    (fun _ => scalarTimes (coordWedge ![coordinate (i + 1), coordinate (i + 2)]) ζ)
    (by congr 2; funext j; fin_cases j <;> rfl)
  rw [basisFun_eq_single, hs] at key
  rw [key]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  congr 4
  funext j
  fin_cases j <;> simp [Fin.append, Fin.addCases, h0, h1]

/-- The pairing with the volume form times `ζ` reads the component of bidegree `(2,0)`. -/
theorem kernelPairing_coordThree (x y : EuclideanSpace ℝ (Fin 3)) :
    kernelPairing (fun _ _ => ℓ) (fun _ => scalarTimes (coordWedge coordinate) ζ) p q ξ
        ![x, y] (fun j => EuclideanSpace.single j 1) = ℓ ![(x, 0), (y, 0)] ξ ζ := by
  have key := kernelPairing_coordWedge (L := fun _ _ => ℓ)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (k := 2) rfl (Equiv.addRight (3 : Fin 5)) id
    (by decide) p q ξ ζ ![x, y] (fun _ => scalarTimes (coordWedge coordinate) ζ) rfl
  rw [basisFun_eq_single,
    show Equiv.Perm.sign (Equiv.addRight (3 : Fin 5)) = 1 by decide] at key
  rw [key]
  simp only [Units.val_one, Int.cast_one, one_mul]
  congr 3
  funext j
  fin_cases j <;> rfl

/-- A product of coordinates with a repeated factor is zero. -/
theorem coordWedge_eq_zero {m : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {i j : Fin m}
    (hij : i ≠ j) (h : c i = c j) : coordWedge c = 0 := by
  ext a
  exact Matrix.det_zero_of_column_eq hij fun l => by simp [h]

/-- The product of all three coordinates in cyclic order. -/
theorem coordWedge_cyclic (i : Fin 3) :
    coordWedge ![coordinate i, coordinate (i + 1), coordinate (i + 2)] = coordWedge coordinate := by
  ext a
  rw [coordWedge_apply, coordWedge_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  fin_cases i <;> simp <;> ring

/-- A sum of scalar coefficients. -/
theorem scalarTimes_sum {ι : Type*} (S : Finset ι) {k : ℕ}
    (w : ι → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) :
    scalarTimes (∑ j ∈ S, w j) ζ = ∑ j ∈ S, scalarTimes (w j) ζ := by
  ext a
  simp [scalarTimes_apply, Finset.sum_smul]

/-- A multiple of a scalar coefficient moves to the vector. -/
theorem scalarTimes_smul (r : ℝ) {k : ℕ} (w : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) :
    scalarTimes (r • w) ζ = scalarTimes w (r • ζ) := by
  ext a
  simp [scalarTimes_apply, smul_smul, mul_comm]

/-- The derivative of a function times a product of coordinates. -/
theorem extDeriv_smul_coordWedge {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f z) {m : ℕ}
    (c : Fin m → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    _root_.extDeriv (fun z => f z • coordWedge c) z =
      ∑ j : Fin 3, fderiv ℝ f z (EuclideanSpace.single j 1) •
        coordWedge (Fin.cons (coordinate j) c) := by
  ext v
  rw [_root_.extDeriv_apply (hf.smul_const _), ContinuousAlternatingMap.sum_apply]
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3), fderiv ℝ f z x =
      ∑ j : Fin 3, coordinate j x * fderiv ℝ f z (EuclideanSpace.single j 1) := fun x => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr x]
    simp [map_sum, coordinate_apply]
  have hval : ∀ i, fderiv ℝ (fun y => (f y • coordWedge c) (i.removeNth v)) z (v i) =
      (∑ j : Fin 3, coordinate j (v i) * fderiv ℝ f z (EuclideanSpace.single j 1)) *
        coordWedge c (i.removeNth v) := fun i => by
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [fderiv_mul_const hf, ← hx]
    simp [mul_comm]
  simp only [hval, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, coordWedge_apply, Matrix.det_succ_column_zero,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : (Matrix.of fun i j_1 => (Fin.cons (coordinate j) c : Fin (m + 1) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) j_1 (v i)).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => c b (i.removeNth v a) := by
    ext a b
    simp [Fin.removeNth]
  rw [hsub, coordWedge_apply]
  simp [zsmul_eq_mul]
  ring

end Gauge.AxelrodSinger

end
