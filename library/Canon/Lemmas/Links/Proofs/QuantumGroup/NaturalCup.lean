/-
The invariant vector of the square of the natural module of quantum `sl₂` and the cup of the
fundamental tilting module.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Kauffman
import Canon.Published.QuantumGroup.TiltingCupCap

/-!
# The cup of the natural module of quantum `sl₂`

The two-dimensional module of quantum `sl₂` is described twice: as the space `k²` with an action of
Lusztig's form at the parameter `ζ`, and as the fundamental tilting module, given by the matrices of
the divided powers.  The squares of the two are one module, and the invariant vectors chosen in it
differ by the unit `ζ`; the invariant functionals differ by its inverse.

## Main results

* `Published.Links.NaturalCup.naturalCupVector_eq`: the comparison of the invariant vectors.
* `Published.Links.NaturalCup.naturalCapMap_eq`: the comparison of the invariant functionals.
* `Published.Links.NaturalCup.toMatrix_divE`, `Published.Links.NaturalCup.toMatrix_divF`,
  `Published.Links.NaturalCup.toMatrix_K`: the divided powers and `K` act on the two squares by the
  same matrices.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open Canon Canon.NaturalModule Canon.LusztigSpecialisation Published.QuantumGroup
open Published.QuantumGroup.fundamentalTilting (matE matF matK matKinv divPow)
open scoped Matrix

namespace Published.Links.NaturalCup

variable {k : Type} [Field k]

/-- The basis `vᵢ ⊗ vⱼ` of the square of the natural module. -/
def squareBasis (k : Type) [Field k] :
    Module.Basis (Fin 2 × Fin 2) k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  (Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))

/-- The coordinates of a product of two vectors. -/
theorem squareBasis_repr_tmul (x y : Fin 2 → k) (p : Fin 2 × Fin 2) :
    (squareBasis k).repr (x ⊗ₜ y) p = x p.1 * y p.2 := by
  obtain ⟨i, j⟩ := p
  simp [squareBasis, mul_comm]

/-- The basis vectors. -/
theorem squareBasis_apply (i j : Fin 2) :
    squareBasis k (i, j) = Pi.single i 1 ⊗ₜ Pi.single j 1 := by
  simp [squareBasis]

variable (ζ : kˣ)

/-- The vector to which the cup of the fundamental tilting module sends `1`. -/
def cupVector : (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  ∑ p : Fin 2 × Fin 2, (fundamentalTilting.cup ζ).hom.1.1 p () • squareBasis k p

/-- **`Canon.NaturalModule.naturalCupVector` is `ζ` times the invariant vector of
`Published.QuantumGroup.fundamentalTilting.cup`**, for every field and every unit `ζ` of it. -/
theorem naturalCupVector_eq : naturalCupVector ζ = (ζ : k) • cupVector ζ := by
  have h : ∀ p : Fin 2 × Fin 2, (fundamentalTilting.cup ζ).hom.1.1 p () =
      (!![0, -1; (ζ : k)⁻¹, 0] : Matrix (Fin 2) (Fin 2) k) p.1 p.2 := fun p => rfl
  have h0 : (vPos : Fin 2 → k) = Pi.single 0 1 := by ext i; fin_cases i <;> simp
  have h1 : (vNeg : Fin 2 → k) = Pi.single 1 1 := by ext i; fin_cases i <;> simp
  simp only [cupVector, naturalCupVector, h, Fintype.sum_prod_type, Fin.sum_univ_two,
    squareBasis_apply, h0, h1, smul_add, smul_smul]
  simp [neg_smul (ζ : k) ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))]

/-- The functional `Canon.NaturalModule.naturalCapMap` is `ζ⁻¹` times the functional of
`Published.QuantumGroup.fundamentalTilting.cap`. -/
theorem naturalCapMap_eq (p : Fin 2 × Fin 2) :
    naturalCapMap ζ (squareBasis k p) =
      (ζ : k)⁻¹ * (fundamentalTilting.cap ζ).hom.1.1 () p := by
  have h : (fundamentalTilting.cap ζ).hom.1.1 () p =
      (!![0, (ζ : k); -1, 0] : Matrix (Fin 2) (Fin 2) k) p.1 p.2 := rfl
  obtain ⟨i, j⟩ := p
  rw [h, squareBasis_apply]
  fin_cases i <;> fin_cases j <;>
    simp [naturalCapMap, naturalFormMatrixAt, Matrix.toLinearMap₂'_apply']

/-- The powers of the matrix of `K`. -/
theorem matK_pow (n : ℕ) : matK ζ ^ n = !![(ζ : k) ^ n, 0; 0, ((ζ : k) ^ n)⁻¹] := by
  rw [Matrix.diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The powers of the matrix of `K⁻¹`. -/
theorem matKinv_pow (n : ℕ) : matKinv ζ ^ n = !![((ζ : k) ^ n)⁻¹, 0; 0, (ζ : k) ^ n] := by
  rw [Matrix.diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The relation of the powers of `K` with the divided powers of `E`. -/
theorem matK_pow_mul_divPow (a b : ℕ) :
    ((ζ ^ (-((a : ℤ) * b)) : kˣ) : k) • (matK ζ ^ a * divPow (matE k) b) =
      (ζ : k) ^ (a * b) • (divPow (matE k) b * matK ζ ^ a) := by
  rw [matK_pow]
  rcases b with _ | _ | b
  · simp [divPow]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [divPow]
  · simp [divPow]

variable [CharZero k]

/-- The divided powers of `E` act on the natural module by those of the fundamental module. -/
theorem naturalSpecialisation_E (r : ℕ) :
    naturalSpecialisation ζ (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.dividedE _ 0 r)) =
      divPow (matE k) r := by
  ext i j
  have h := congrFun (action_E ζ (x := lusztigForm.dividedE _ 0 r) rfl (Pi.single j 1)) i
  rw [NaturalModule.smul_eq, Matrix.mulVec_single_one] at h
  refine h.trans ?_
  rcases r with _ | _ | r
  · simp [divPow, Matrix.one_apply, Pi.single_apply]
  · fin_cases i <;> fin_cases j <;> simp [divPow]
  · simp [divPow]

/-- The divided powers of `F` act on the natural module by those of the fundamental module. -/
theorem naturalSpecialisation_F (r : ℕ) :
    naturalSpecialisation ζ (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.dividedF _ 0 r)) =
      divPow (matF k) r := by
  ext i j
  have h := congrFun (action_F ζ (x := lusztigForm.dividedF _ 0 r) rfl (Pi.single j 1)) i
  rw [NaturalModule.smul_eq, Matrix.mulVec_single_one] at h
  refine h.trans ?_
  rcases r with _ | _ | r
  · simp [divPow, Matrix.one_apply, Pi.single_apply]
  · fin_cases i <;> fin_cases j <;> simp [divPow]
  · simp [divPow]

/-- The powers of `K` act on the natural module by those of the fundamental module. -/
theorem naturalSpecialisation_K (n : ℕ) :
    naturalSpecialisation ζ (ofForm (CartanDatum.typeA 1) ζ
        (lusztigForm.K _ (Finsupp.single 0 (n : ℤ)))) = matK ζ ^ n := by
  rw [natural_K, matK_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The powers of `K⁻¹` act on the natural module by those of the fundamental module. -/
theorem naturalSpecialisation_Kinv (n : ℕ) :
    naturalSpecialisation ζ (ofForm (CartanDatum.typeA 1) ζ
        (lusztigForm.K _ (Finsupp.single 0 (-(n : ℤ))))) = matKinv ζ ^ n := by
  rw [natural_K, matKinv_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The divided powers of `E` on the square of the natural module. -/
theorem squareAction_E_tmul (r : ℕ) (x y : Fin 2 → k) :
    squareAction ζ (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.dividedE _ 0 r)) (x ⊗ₜ y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (ζ : k) ^ (p.1 * p.2) •
        ((divPow (matE k) p.1 *ᵥ x) ⊗ₜ[k] ((divPow (matE k) p.2 * matK ζ ^ p.1) *ᵥ y)) := by
  refine (LinearMap.congr_fun (action_square ζ _) (x ⊗ₜ y)).symm.trans ?_
  refine (tensorAction_dividedE 0 r (naturalModuleObject ζ) (naturalModuleObject ζ) x y).trans ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 ha)
  rw [show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one, Nat.add_sub_cancel_left, Nat.cast_add,
    add_sub_cancel_left]
  have h : (((ζ ^ (-((a : ℤ) * b)) : kˣ) : k) •
      ((naturalSpecialisation ζ (ofForm _ ζ (lusztigForm.dividedE _ 0 a)) *ᵥ x) ⊗ₜ[k]
        (naturalSpecialisation ζ (ofForm _ ζ (lusztigForm.K _ (Finsupp.single 0 (a : ℤ)) *
          lusztigForm.dividedE _ 0 b)) *ᵥ y)) : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (ζ : k) ^ (a * b) • ((divPow (matE k) a *ᵥ x) ⊗ₜ[k]
        ((divPow (matE k) b * matK ζ ^ a) *ᵥ y)) := by
    rw [map_mul, map_mul, naturalSpecialisation_E, naturalSpecialisation_E,
      naturalSpecialisation_K, ← tmul_smul, ← tmul_smul, ← Matrix.smul_mulVec,
      ← Matrix.smul_mulVec, matK_pow_mul_divPow]
  exact h

/-- The divided powers of `F` on the square of the natural module. -/
theorem squareAction_F_tmul (r : ℕ) (x y : Fin 2 → k) :
    squareAction ζ (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.dividedF _ 0 r)) (x ⊗ₜ y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (ζ : k) ^ (p.1 * p.2) •
        (((divPow (matF k) p.1 * matKinv ζ ^ p.2) *ᵥ x) ⊗ₜ[k] (divPow (matF k) p.2 *ᵥ y)) := by
  refine (LinearMap.congr_fun (action_square ζ _) (x ⊗ₜ y)).symm.trans ?_
  refine (smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum (lusztigForm.comul_dividedF 0 r))
    (naturalModuleObject ζ) (naturalModuleObject ζ) x y).trans ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 ha)
  rw [show (CartanDatum.typeA 1).d 0 = 1 from rfl, Nat.add_sub_cancel_left, Nat.cast_add,
    add_sub_cancel_left, ofForm_smul, evalLaurent_T, Nat.cast_one, one_mul, map_smul]
  have h : ((((ζ ^ ((a : ℤ) * b) : kˣ) : k) • (naturalSpecialisation ζ
      (ofForm _ ζ (lusztigForm.dividedF _ 0 a * lusztigForm.K _ (Finsupp.single 0 (-(b : ℤ))))) *ᵥ
        x)) ⊗ₜ[k] (naturalSpecialisation ζ (ofForm _ ζ (lusztigForm.dividedF _ 0 b)) *ᵥ y) :
          (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (ζ : k) ^ (a * b) • (((divPow (matF k) a * matKinv ζ ^ b) *ᵥ x) ⊗ₜ[k]
        (divPow (matF k) b *ᵥ y)) := by
    rw [map_mul, map_mul, naturalSpecialisation_F, naturalSpecialisation_F,
      naturalSpecialisation_Kinv, ← smul_tmul', ← Nat.cast_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
  exact h

/-- The element `K` on the square of the natural module. -/
theorem squareAction_K_tmul (x y : Fin 2 → k) :
    squareAction ζ (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.K _ (Finsupp.single 0 1)))
      (x ⊗ₜ y) = (matK ζ *ᵥ x) ⊗ₜ[k] (matK ζ *ᵥ y) := by
  have hK : naturalSpecialisation ζ (ofForm (CartanDatum.typeA 1) ζ
      (lusztigForm.K _ (Finsupp.single 0 1))) = matK ζ := by
    simpa using naturalSpecialisation_K ζ 1
  refine (LinearMap.congr_fun (action_square ζ _) (x ⊗ₜ y)).symm.trans ?_
  refine (smul_tmul_of_comul_eq_sum (S := {()}) (a := fun _ => ofForm _ ζ _)
    (b := fun _ => ofForm _ ζ _) (by
      rw [Finset.sum_singleton]
      exact (isGroupLikeElem_ofForm (lusztigForm.isGroupLikeElem_K _ _)).comul_eq_tmul_self)
    (naturalModuleObject ζ) (naturalModuleObject ζ) x y).trans ?_
  rw [Finset.sum_singleton]
  exact congrArg₂ (fun A B : Matrix (Fin 2) (Fin 2) k => (A *ᵥ x) ⊗ₜ[k] (B *ᵥ y)) hK hK

/-- The divided powers of `E` act on the two squares by the same matrices. -/
theorem toMatrix_divE (r : ℕ) :
    LinearMap.toMatrix (squareBasis k) (squareBasis k) (squareAction ζ
        (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.dividedE _ 0 r))) =
      (fundamentalTilting ζ ⊗ fundamentalTilting ζ).obj.divE r := by
  change _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (ζ : k) ^ (p.1 * p.2) •
    Matrix.kronecker (divPow (matE k) p.1) (divPow (matE k) p.2 * matK ζ ^ p.1)
  refine Matrix.ext fun p p' => ?_
  rw [LinearMap.toMatrix_apply, squareBasis_apply, squareAction_E_tmul, map_sum,
    Finsupp.finsetSum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Finsupp.smul_apply, squareBasis_repr_tmul, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one]
  rfl

/-- The divided powers of `F` act on the two squares by the same matrices. -/
theorem toMatrix_divF (r : ℕ) :
    LinearMap.toMatrix (squareBasis k) (squareBasis k) (squareAction ζ
        (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.dividedF _ 0 r))) =
      (fundamentalTilting ζ ⊗ fundamentalTilting ζ).obj.divF r := by
  change _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, (ζ : k) ^ (p.1 * p.2) •
    Matrix.kronecker (divPow (matF k) p.1 * matKinv ζ ^ p.2) (divPow (matF k) p.2)
  refine Matrix.ext fun p p' => ?_
  rw [LinearMap.toMatrix_apply, squareBasis_apply, squareAction_F_tmul, map_sum,
    Finsupp.finsetSum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Finsupp.smul_apply, squareBasis_repr_tmul, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one]
  rfl

/-- The element `K` acts on the two squares by the same matrix. -/
theorem toMatrix_K :
    LinearMap.toMatrix (squareBasis k) (squareBasis k) (squareAction ζ
        (ofForm (CartanDatum.typeA 1) ζ (lusztigForm.K _ (Finsupp.single 0 1)))) =
      (fundamentalTilting ζ ⊗ fundamentalTilting ζ).obj.obj.K := by
  refine Eq.trans (b := Matrix.kronecker (matK ζ) (matK ζ)) (Matrix.ext fun p p' => ?_)
    (QuantumSl2.WeightModuleB.tensorObj_K (QuantumSl2.stdModule ζ) (QuantumSl2.stdModule ζ)).symm
  rw [LinearMap.toMatrix_apply, squareBasis_apply, squareAction_K_tmul, squareBasis_repr_tmul,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

end Published.Links.NaturalCup
