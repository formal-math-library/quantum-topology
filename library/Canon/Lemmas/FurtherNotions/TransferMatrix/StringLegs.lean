/-
The quasi-R-matrix on a Kirillov–Reshetikhin module of quantum affine sl(2).
-/
import Canon.Lemmas.FurtherTheory.QuantumAffine.NodeZeroSlTwo
import Canon.Lemmas.FurtherNotions.TransferMatrix.Legs
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# Legs on a string of `sl(2)`

The module `W_{N,q^{1-2N}}` has a basis `w_0, …, w_N` on which `e_1` lowers and `e_0` raises the
index.  The relations of the legs with `e_0` and `e_1` connect neighbours, and show that the first
diagonal leg commutes with `e_0` when the next leg is a multiple of `e_0`.

## Main statements

* `FurtherNotions.TransferMatrix.IsString`: the vectors `w_j` and their forms.
* `FurtherNotions.TransferMatrix.string_relation_none`, `string_relation_some`: the relations.
* `FurtherNotions.TransferMatrix.commute_top_leg`: the first diagonal leg.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Transfer
open QuantumGroup.CartanDatum (slTwo)

namespace FurtherNotions.TransferMatrix

/-- `q + q⁻¹` does not vanish. -/
theorem add_inv_ne_zero {q : ℂˣ} (hq : ¬ IsOfFinOrder q) : (q : ℂ) + (q : ℂ)⁻¹ ≠ 0 := fun h => by
  have h0 := q.ne_zero
  have h1 : (q : ℂ) ^ 2 = -1 := by
    field_simp at h
    linear_combination h
  refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext ?_⟩)
  rw [Units.val_pow_eq_pow_val, show (q : ℂ) ^ 4 = ((q : ℂ) ^ 2) ^ 2 by ring, h1]
  norm_num

/-- The algebra behind `commute_top_leg`. -/
theorem commute_of_relations {R : Type*} [Ring R] [Algebra ℂ R] {A E F x₁ y₁ y₂ z u : R}
    {Q M a₀ a₁ δ : ℂ} (hQ : Q ≠ 0) (hM : M ≠ 0) (hQ2 : Q + Q⁻¹ ≠ 0)
    (ha₀ : a₀ * (Q - Q⁻¹) = M - M⁻¹) (ha₁ : a₁ * (Q - Q⁻¹) = (Q + Q⁻¹) * (M / Q - Q / M))
    (hQ1 : Q - Q⁻¹ ≠ 0)
    (hx : x₁ = δ • F) (hH : F * (E * F - Q ^ 2 • (F * E)) = (E * F - Q ^ 2 • (F * E)) * F)
    (r₁ : (Q ^ 2 / M) • y₁ + M • (A * F) = M⁻¹ • (F * A))
    (r₂ : (Q ^ 2 / M) • y₂ + (M / Q ^ 2) • (x₁ * F) = M⁻¹ • (F * x₁))
    (r₃ : a₀ • A + (Q ^ 2 / M) • (x₁ * E) = a₀ • z + M • (E * x₁))
    (r₄ : a₁ • y₁ + (Q ^ 4 / M) • (y₂ * E) = a₀ • u + M • (E * y₂))
    (r₅ : (Q ^ 2 / M) • a₀ • u + (M / Q ^ 2) • ((a₀ • z) * F) =
      (a₀ * (Q ^ 2 / M)) • y₁ + (Q ^ 2 / M) • (F * (a₀ • z))) : Commute A F := by
  subst hx
  have e₁ : (Q ^ 2 / M) • y₁ = M⁻¹ • (F * A) - M • (A * F) := eq_sub_iff_add_eq.2 r₁
  have e₂ : (Q ^ 2 / M) • y₂ = (δ * (M⁻¹ - M / Q ^ 2)) • (F * F) := by
    simp only [smul_mul_assoc, mul_smul_comm] at r₂
    linear_combination (norm := module) r₂
  have e₃ : a₀ • z = a₀ • A + (δ * (Q ^ 2 / M)) • (F * E) - (δ * M) • (E * F) := by
    simp only [smul_mul_assoc, mul_smul_comm] at r₃
    linear_combination (norm := module) -r₃
  have e₄ : a₁ • (Q ^ 2 / M) • y₁ + (Q ^ 4 / M) • (((Q ^ 2 / M) • y₂) * E) =
      (Q ^ 2 / M) • a₀ • u + M • (E * ((Q ^ 2 / M) • y₂)) := by
    simp only [smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) (Q ^ 2 / M) • r₄
  rw [mul_smul a₀, e₁, e₃] at r₅
  rw [e₁, e₂] at e₄
  have e₆ : -(Q ^ 2) • (F * (F * E)) + (1 + Q ^ 2) • (F * (E * F)) - E * (F * F) = 0 := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at hH
    linear_combination (norm := module) hH
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, mul_add, mul_sub, add_mul, sub_mul] at r₅ e₄
  have b₀ : a₀ = (M - M⁻¹) / (Q - Q⁻¹) := eq_div_of_mul_eq hQ1 ha₀
  have b₁ : a₁ = (Q + Q⁻¹) * (M / Q - Q / M) / (Q - Q⁻¹) := eq_div_of_mul_eq hQ1 ha₁
  have hQ3 : Q ^ 2 - 1 ≠ 0 := fun h => hQ1 (by field_simp; linear_combination h)
  have key : (Q + Q⁻¹) • (A * F - F * A) = 0 := by
    subst b₀ b₁
    linear_combination (norm := skip) e₄ + r₅ - δ • e₆
    match_scalars <;> field_simp <;> ring
  exact sub_eq_zero.1 ((smul_eq_zero.1 key).resolve_left hQ2)

section string

variable {q : ℂˣ} {e₀ : borel slTwo q} {f₀ : QuantumLoop slTwo q}
  {Θ : (Option (Fin 1) → ℕ) → borel slTwo q ⊗[ℂ] QuantumLoop slTwo q}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel slTwo q) V]
  [IsScalarTower ℂ (borel slTwo q) V] {W : TypeOneModule slTwo q}

/-- The coefficient of `e_1` from `w_{j+1}` to `w_j` on the module of highest weight `N`. -/
noncomputable def stringCoeff (q : ℂˣ) (N : ℕ) (j : ℕ) : ℂ :=
  qInt q (j + 1) * qInt q (N - j)

/-- Vectors `w_j` and forms `ψ_j` of the module `W_{N,q^{1-2N}}` of `sl(2)`, `0` for `j > N`, with
`e_1 w_{j+1} = [j+1] [N-j] w_j` and `e_0 w_j = q^{2-N} w_{j+1}`. -/
structure IsString (e₀ : borel slTwo q) (N : ℕ) (w : ℕ → W) (ψ : ℕ → W →ₗ[ℂ] ℂ) : Prop where
  k (s : ℤˣ) (j : ℕ) : W.loopEnd (Borel.k slTwo q s 0) (w j) =
    (q : ℂ) ^ ((s : ℤ) * (N - 2 * j)) • w j
  e_zero : W.loopEnd (Borel.e slTwo q 0) (w 0) = 0
  e_succ (j : ℕ) : W.loopEnd (Borel.e slTwo q 0) (w (j + 1)) = stringCoeff q N j • w j
  eZero (j : ℕ) : W.loopEnd e₀ (w j) = (q : ℂ) ^ (2 - N : ℤ) • w (j + 1)
  coord_k (s : ℤˣ) (j : ℕ) : ψ j ∘ₗ W.loopEnd (Borel.k slTwo q s 0) =
    (q : ℂ) ^ ((s : ℤ) * (N - 2 * j)) • ψ j
  coord_e (j : ℕ) : ψ j ∘ₗ W.loopEnd (Borel.e slTwo q 0) = stringCoeff q N j • ψ (j + 1)
  coord_eZero_zero : ψ 0 ∘ₗ W.loopEnd e₀ = 0
  coord_eZero (j : ℕ) : stringCoeff q N j • (ψ (j + 1) ∘ₗ W.loopEnd e₀) =
    (stringCoeff q N j * (q : ℂ) ^ (2 - N : ℤ)) • ψ j

variable {N : ℕ} {w : ℕ → W} {ψ : ℕ → W →ₗ[ℂ] ℂ} (hw : IsString e₀ N w ψ) (hq : ¬ IsOfFinOrder q)
  (hΘ : IsRaisingIntertwiner slTwo q e₀ f₀ Θ) {E F : End ℂ V}
  (hE : Algebra.lsmul ℂ ℂ V (Borel.e slTwo q 0) = E) (hF : Algebra.lsmul ℂ ℂ V e₀ = F)

include hw hq hΘ

include hF in
/-- The relations of the legs with `e_0`. -/
theorem string_relation_none (m i j : ℕ) :
    (q : ℂ) ^ (2 - N : ℤ) • leg (thetaMode V W Θ (m + 1)) (ψ 0) (w (j + 1)) +
        (q : ℂ) ^ (N - 2 * j : ℤ) • (leg (thetaMode V W Θ m) (ψ 0) (w j) * F) =
      (q : ℂ) ^ (-N : ℤ) • (F * leg (thetaMode V W Θ m) (ψ 0) (w j)) ∧
    stringCoeff q N i • ((q : ℂ) ^ (2 - N : ℤ) •
          leg (thetaMode V W Θ (m + 1)) (ψ (i + 1)) (w (j + 1)) +
        (q : ℂ) ^ (N - 2 * j : ℤ) • (leg (thetaMode V W Θ m) (ψ (i + 1)) (w j) * F)) =
      stringCoeff q N i • ((q : ℂ) ^ (2 - N : ℤ) • leg (thetaMode V W Θ (m + 1)) (ψ i) (w j) +
        (q : ℂ) ^ (2 * (i + 1) - N : ℤ) • (F * leg (thetaMode V W Θ m) (ψ (i + 1)) (w j))) := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have k0 : (Borel.kZero slTwo q 1 : QuantumLoop slTwo q) = Borel.k slTwo q (-1) 0 :=
    FurtherTheory.SlTwoNode.kZero_one
  have k0' : (Borel.kZero slTwo q (-1) : QuantumLoop slTwo q) = Borel.k slTwo q 1 0 :=
    FurtherTheory.SlTwoNode.kZero_neg_one
  have h (i : ℕ) := leg_relation_none (V := V) hC hq hΘ m (ψ i) (w j)
  simp only [k0, k0', hw.eZero, hw.k, hw.coord_k, map_smul, LinearMap.smul_apply, hF,
    smul_mul_assoc, mul_smul_comm, Units.val_one, one_mul, Units.val_neg, neg_one_mul] at h
  refine ⟨?_, ?_⟩
  · simpa [hw.coord_eZero_zero] using h 0
  · have h1 := congrArg (fun φ => leg (thetaMode V W Θ (m + 1)) φ (w j)) (hw.coord_eZero i)
    simp only [map_smul, LinearMap.smul_apply, mul_smul] at h1
    rw [h, smul_add, smul_add, h1, neg_sub]
    push_cast
    rfl

include hE in
/-- The relation of the legs with `e_1`. -/
theorem string_relation_some (m i j : ℕ) :
    leg (thetaMode V W Θ m) (ψ i) (W.loopEnd (Borel.e slTwo q 0) (w j)) +
        (q : ℂ) ^ (2 * j - N : ℤ) • (leg (thetaMode V W Θ m) (ψ i) (w j) * E) =
      stringCoeff q N i • leg (thetaMode V W Θ m) (ψ (i + 1)) (w j) +
        (q : ℂ) ^ (N - 2 * i : ℤ) • (E * leg (thetaMode V W Θ m) (ψ i) (w j)) := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have h := leg_relation_some (V := V) hC hq hΘ 0 m (ψ i) (w j)
  simpa only [hw.k, hw.coord_k, hw.coord_e, map_smul, LinearMap.smul_apply, hE, smul_mul_assoc,
    mul_smul_comm, Units.val_one, one_mul, Units.val_neg, neg_one_mul, neg_sub] using h

include hE hF in
/-- The first diagonal leg commutes with `e_0` when its neighbour is a multiple of `e_0`. -/
theorem commute_top_leg {m : ℕ} {δ : ℂ} (hδ : leg (thetaMode V W Θ m) (ψ 0) (w 1) = δ • F)
    (hH : F * (E * F - (q : ℂ) ^ 2 • (F * E)) = (E * F - (q : ℂ) ^ 2 • (F * E)) * F) :
    Commute (leg (thetaMode V W Θ m) (ψ 0) (w 0)) F := by
  have hQ := q.ne_zero
  have hQ1 : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    simpa using FurtherTheory.SlTwoNode.sub_inv_ne_zero hq
  have r1 := (string_relation_none (V := V) hw hq hΘ hF m 0 0).1
  have r2 := (string_relation_none (V := V) hw hq hΘ hF m 0 1).1
  have r3 := string_relation_some (V := V) hw hq hΘ hE m 0 1
  have r4 := string_relation_some (V := V) hw hq hΘ hE (m + 1) 0 2
  have r5 := (string_relation_none (V := V) hw hq hΘ hF m 0 1).2
  rw [hw.e_succ 0] at r3
  rw [hw.e_succ 1] at r4
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, sub_zero, zero_add, mul_one,
    zpow_sub₀ hQ, zpow_neg, zpow_natCast, zpow_ofNat, map_smul, one_add_one_eq_two,
    show (2 * 2 : ℤ) = 4 from rfl] at r1 r2 r3 r4 r5
  refine commute_of_relations hQ (pow_ne_zero N hQ) ?_ ?_ ?_ hQ1 hδ hH r1 r2 r3 r4 ?_
  · exact add_inv_ne_zero hq
  · have h := sub_inv_mul_qInt q N
    simp only [Units.val_inv_eq_inv_val, zpow_neg, zpow_natCast] at h
    simp [stringCoeff, mul_comm, h]
  · have h := sub_inv_mul_qInt q (N - 1)
    simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, neg_sub, zpow_sub₀ hQ,
      zpow_natCast, zpow_one] at h
    rw [stringCoeff, Nat.cast_one, one_add_one_eq_two, qInt_two, ← h, Units.val_inv_eq_inv_val]
    ring
  · rw [smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) r5

end string

end FurtherNotions.TransferMatrix
