/-
The value of a loop in the seven-dimensional module of `U_q(g_2)`.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.FurtherNotions.G2Fundamental.Irreducible
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.QuantumGroup.RankTwoFundamental
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Loops in the seven-dimensional module

Exchanging the arguments of an invariant pairing of the seven-dimensional module with itself
multiplies its values on weight vectors by powers of `q`.  So the pairing has the same value on its
copairing whatever its normalisation, the value of a loop in the G2 spider.

## Main results

* `FurtherNotions.G2Fundamental.pairingForm_swap`.
* `FurtherNotions.G2Fundamental.coevaluation_evaluation_eq`.
-/

namespace FurtherNotions.G2Fundamental

open CategoryTheory MonoidalCategory Matrix QuantumGroup
open scoped TensorProduct

variable {K : Type} [Field K] {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

variable (b : QuantumGroup.G2Fundamental.V q ⊗ QuantumGroup.G2Fundamental.V q ⟶
    𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))))

/-- A pairing of the seven-dimensional module as a bilinear form. -/
noncomputable def pairingForm : (Fin 7 → K) →ₗ[K] (Fin 7 → K) →ₗ[K] K :=
  TensorProduct.curry (M := Fin 7 → K) (N := Fin 7 → K) b.1

/-- The action of `E i` on the seven-dimensional module. -/
theorem rho_E (c : Fin 2) (x : Fin 7 → K) :
    (QuantumGroup.G2Fundamental.V q).ρ (Uq.E K q _ c) x = QuantumGroup.G2Fundamental.e q c *ᵥ x :=
  LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 7))
    (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ c)) x

/-- The action of `K i` on the seven-dimensional module. -/
theorem rho_K (c : Fin 2) (x : Fin 7 → K) :
    (QuantumGroup.G2Fundamental.V q).ρ (Uq.K K q _ (Finsupp.single c 1)) x =
      weightTorus CartanDatum.typeG2 q QuantumGroup.G2Fundamental.weight c *ᵥ x :=
  LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 7))
    (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ c)) x

/-- A pairing is invariant under `E i`. -/
theorem pairingForm_E (c : Fin 2) (x y : Fin 7 → K) :
    pairingForm b (QuantumGroup.G2Fundamental.e q c *ᵥ x)
        (weightTorus CartanDatum.typeG2 q QuantumGroup.G2Fundamental.weight c *ᵥ y) +
      pairingForm b x (QuantumGroup.G2Fundamental.e q c *ᵥ y) = 0 := by
  have h := LinearMap.congr_fun (b.2 (Uq.E K q _ c)) (x ⊗ₜ[K] y)
  have hE := LinearMap.congr_fun (Hopf.tensorRep_of_comul_eq (QuantumGroup.G2Fundamental.V q).ρ
    (QuantumGroup.G2Fundamental.V q).ρ (Uq.comul_E (k := K) (q := q)
      (R := RootDatum.rootLattice CartanDatum.typeG2) c)) (x ⊗ₜ[K] y)
  have h0 : Coalgebra.counit (R := K) (Uq.E K q (RootDatum.rootLattice CartanDatum.typeG2) c) = 0 :=
    Uq.counit_E c
  rw [← rho_E, ← rho_E, ← rho_K]
  refine (b.1.map_add _ _).symm.trans ((congrArg b.1 hE.symm).trans (h.trans ?_))
  exact (congrArg (· * b.1 (x ⊗ₜ[K] y)) h0).trans (zero_mul _)

/-- A pairing is invariant under `K i`. -/
theorem pairingForm_K (c : Fin 2) (x y : Fin 7 → K) :
    pairingForm b (weightTorus CartanDatum.typeG2 q QuantumGroup.G2Fundamental.weight c *ᵥ x)
        (weightTorus CartanDatum.typeG2 q QuantumGroup.G2Fundamental.weight c *ᵥ y) =
      pairingForm b x y := by
  have h := LinearMap.congr_fun (b.2 (Uq.K K q _ (Finsupp.single c 1))) (x ⊗ₜ[K] y)
  have hg : IsGroupLikeElem K
      (Uq.K K q (RootDatum.rootLattice CartanDatum.typeG2) (Finsupp.single c 1)) :=
    ⟨Uq.counit_K _, Uq.comul_K _⟩
  have hK := LinearMap.congr_fun (Hopf.tensorRep_of_isGroupLikeElem
    (QuantumGroup.G2Fundamental.V q).ρ (QuantumGroup.G2Fundamental.V q).ρ hg) (x ⊗ₜ[K] y)
  rw [← rho_K, ← rho_K]
  refine (congrArg b.1 hK.symm).trans (h.trans ?_)
  exact (congrArg (· * b.1 (x ⊗ₜ[K] y)) hg.counit_eq_one).trans (one_mul _)

omit hq in
/-- The torus acts on a basis vector by a power of `q`. -/
theorem weightTorus_single (c : Fin 2) (i : Fin 7) :
    weightTorus CartanDatum.typeG2 q QuantumGroup.G2Fundamental.weight c *ᵥ
        (Pi.single i 1 : Fin 7 → K) =
      (((q ^ CartanDatum.typeG2.d c) ^ QuantumGroup.G2Fundamental.weight i c : Kˣ) : K) •
        (Pi.single i 1 : Fin 7 → K) := by
  rw [weightTorus, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- A pairing vanishes on vectors whose weights are not opposite. -/
theorem pairingForm_eq_zero {i j : Fin 7} (h : (i : ℕ) + j ≠ 6) :
    pairingForm b (Pi.single i 1) (Pi.single j 1) = 0 := by
  have hw : ∀ i j : Fin 7, (i : ℕ) + j ≠ 6 → ∃ c : Fin 2,
      QuantumGroup.G2Fundamental.weight i c + QuantumGroup.G2Fundamental.weight j c ≠ 0 := by
    decide
  obtain ⟨c, hc⟩ := hw i j h
  have h1 := pairingForm_K b c (Pi.single i 1) (Pi.single j 1)
  rw [weightTorus_single, weightTorus_single, LinearMap.map_smul₂, map_smul, smul_smul,
    ← Units.val_mul, ← zpow_add, ← sub_eq_zero, smul_eq_mul, ← sub_one_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
  have h3 := Units.ext (sub_eq_zero.1 h2 : _ = ((1 : Kˣ) : K))
  rw [← zpow_natCast, ← zpow_mul, ← pow_natAbs_eq_one] at h3
  refine hq.out _ (Int.natAbs_ne_zero.2 (mul_ne_zero ?_ hc)) h3
  exact Int.natCast_ne_zero.2 (CartanDatum.typeG2.d_pos c).ne'

omit hq in
/-- The raising matrix of the short root on basis vectors. -/
theorem e_zero_single (i : Fin 7) :
    QuantumGroup.G2Fundamental.e q 0 *ᵥ (Pi.single i 1 : Fin 7 → K) =
      ![0, Pi.single 0 1, 0, qInt q 2 • Pi.single 2 1, Pi.single 3 1, 0, Pi.single 5 1] i := by
  ext k
  rw [Matrix.mulVec_single_one]
  fin_cases i <;> fin_cases k <;> simp [QuantumGroup.G2Fundamental.e]

omit hq in
/-- The raising matrix of the long root on basis vectors. -/
theorem e_one_single (i : Fin 7) :
    QuantumGroup.G2Fundamental.e q 1 *ᵥ (Pi.single i 1 : Fin 7 → K) =
      ![0, 0, Pi.single 1 1, 0, 0, Pi.single 4 1, 0] i := by
  ext k
  rw [Matrix.mulVec_single_one]
  fin_cases i <;> fin_cases k <;> simp [QuantumGroup.G2Fundamental.e]

/-- Exchanging the arguments of a pairing multiplies its values by powers of `q`. -/
theorem pairingForm_swap (i j : Fin 7) :
    pairingForm b (Pi.single j 1) (Pi.single i 1) =
      ((q ^ (![-10, -8, -2, 0, 2, 8, 10] i : ℤ) : Kˣ) : K) *
        pairingForm b (Pi.single i 1) (Pi.single j 1) := by
  by_cases hij : (i : ℕ) + j = 6
  swap
  · rw [pairingForm_eq_zero b hij, pairingForm_eq_zero b (by omega), mul_zero]
  have h1 := pairingForm_E b 0 (Pi.single 1 1) (Pi.single 6 1)
  have h2 := pairingForm_E b 1 (Pi.single 2 1) (Pi.single 5 1)
  have h3 := pairingForm_E b 0 (Pi.single 3 1) (Pi.single 4 1)
  have h4 := pairingForm_E b 0 (Pi.single 4 1) (Pi.single 3 1)
  have h5 := pairingForm_E b 1 (Pi.single 5 1) (Pi.single 2 1)
  have h6 := pairingForm_E b 0 (Pi.single 6 1) (Pi.single 1 1)
  rw [weightTorus_single, e_zero_single, e_zero_single] at h1 h3 h4 h6
  rw [weightTorus_single, e_one_single, e_one_single] at h2 h5
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have h7 : qInt q 2 * ((pairingForm b (Pi.single 4 1)) (Pi.single 2 1) -
      ((q : K) ^ 2)⁻¹ * (pairingForm b (Pi.single 2 1)) (Pi.single 4 1)) = 0 := by
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val, map_smul,
      CartanDatum.typeG2, cons_val_zero, pow_one, QuantumGroup.G2Fundamental.weight, Int.reduceNeg,
      cons_val', cons_val_fin_one, cons_val_one, zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, LinearMap.smul_apply, smul_eq_mul, pow_zero, Units.val_one,
      one_smul] at h3 h4
    linear_combination h4 - h3
  have h7 := sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left
    (by simpa using qInt_two_ne_zero q one_ne_zero))
  simp only [cons_val_one, cons_val_zero, CartanDatum.typeG2, pow_one,
    QuantumGroup.G2Fundamental.weight, cons_val', cons_val_fin_one, cons_val, zpow_neg, zpow_ofNat,
    Units.val_inv_eq_inv_val, map_smul, smul_eq_mul, Units.val_pow_eq_pow_val, Nat.succ_eq_add_one,
    Nat.reduceAdd, Fin.isValue, Int.reduceNeg] at h1 h2 h5 h6
  have h2 := eq_neg_of_add_eq_zero_right h2
  have h1 := eq_neg_of_add_eq_zero_right h1
  have h5 := eq_neg_of_add_eq_zero_right h5
  have h6 := eq_neg_of_add_eq_zero_right h6
  rw [h7, h2, h1] at h5
  rw [h5] at h6
  rw [h2, h1] at h7
  rw [h1] at h2
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [h1, h2, h5, h6, h7, zpow_neg] <;> field_simp

/-- The value of a pairing on the copairing inverse to it, if exchanging the arguments multiplies
the values on basis vectors by `r`. -/
theorem lift_copairing_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : (ι → K) →ₗ[K] (ι → K) →ₗ[K] K) (r : ι → K)
    (h : ∀ i j, B (Pi.single j 1) (Pi.single i 1) = r i * B (Pi.single i 1) (Pi.single j 1))
    {T : (ι → K) ⊗[K] (ι → K)}
    (hT : ∀ x, TensorProduct.lid K (ι → K) ((B x).rTensor (ι → K) T) = x) :
    TensorProduct.lift B T = ∑ i, r i := by
  have hB : TensorProduct.lift B = ∑ i, r i • (LinearMap.proj i : (ι → K) →ₗ[K] K) ∘ₗ
      (TensorProduct.lid K (ι → K)).toLinearMap ∘ₗ (B (Pi.single i 1)).rTensor (ι → K) := by
    ext j l
    simp [Pi.single_apply, h l j]
  simp [hB, hT]

/-- A loop in the seven-dimensional module has the same value for all pairings. -/
theorem coevaluation_evaluation_eq
    [ExactPairing (QuantumGroup.G2Fundamental.V q) (QuantumGroup.G2Fundamental.V q)] :
    η_ (QuantumGroup.G2Fundamental.V q) (QuantumGroup.G2Fundamental.V q) ≫ ε_ _ _ =
      (∑ i : Fin 7, ((q ^ (![-10, -8, -2, 0, 2, 8, 10] i : ℤ) : Kˣ) : K)) • 𝟙 _ := by
  let V := QuantumGroup.G2Fundamental.V q
  have hT (x : Fin 7 → K) : TensorProduct.lid K (Fin 7 → K)
      ((pairingForm (ε_ V V) x).rTensor (Fin 7 → K) ((η_ V V).1 1)) = x := by
    have h := congrArg (TensorProduct.lid K (Fin 7 → K)) (LinearMap.congr_fun (congrArg Subtype.val
      (ExactPairing.coevaluation_evaluation V V)) (x ⊗ₜ[K] (1 : K)))
    have hx : (pairingForm (ε_ V V) x).rTensor (Fin 7 → K) =
        ((ε_ V V).1.rTensor (Fin 7 → K)) ∘ₗ
          (TensorProduct.assoc K (Fin 7 → K) (Fin 7 → K) (Fin 7 → K)).symm.toLinearMap ∘ₗ
            TensorProduct.mk K _ _ x :=
      TensorProduct.ext' fun _ _ => rfl
    refine (congrArg (TensorProduct.lid K (Fin 7 → K)) (LinearMap.congr_fun hx _)).trans
      (h.trans ?_)
    exact (one_smul K _).trans (one_smul K x)
  refine Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_)
  have h := lift_copairing_eq_sum (pairingForm (ε_ V V)) _ (pairingForm_swap (ε_ V V)) hT
  refine Eq.trans ?_ (h.trans (mul_one _).symm)
  have hl : (ε_ V V).1 = TensorProduct.lift (pairingForm (ε_ V V)) :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun hl _

end FurtherNotions.G2Fundamental
