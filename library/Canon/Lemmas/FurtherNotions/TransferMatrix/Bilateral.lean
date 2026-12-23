/-
A module over the Borel algebra of quantum affine sl(2) with weights in all directions.
-/
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterTop
import Canon.Lemmas.FurtherNotions.TransferMatrix.LadderSlTwo
import Canon.Lemmas.FurtherNotions.TransferMatrix.StringLegs

/-!
# The bilateral module for `sl(2)`

The Borel algebra acts on a space with a basis `b_j`, `j ∈ ℤ`, on which `e_0` is injective.  The
vectors with `j < 0` span a copy of `L^+_{1,1}`.  As `e_0` is injective, a first diagonal leg of the
quasi-R-matrix is a scalar, which can be read at one vector.

## Main statements

* `FurtherNotions.TransferMatrix.exists_bilateralRep`: the module.
* `FurtherNotions.TransferMatrix.leg_bilateral`: the first diagonal leg is a scalar.
* `FurtherNotions.TransferMatrix.exists_prefundamental_map`: the map from `L^+_{1,1}`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Transfer
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.TransferMatrix

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {e₀ : borel slTwo q} {f₀ : QuantumLoop slTwo q}

include hq

/-- The Borel algebra acts on a space with a basis `b_j`, `j ∈ ℤ`, that contains `L^+_{1,1}` with
quotient `R^+_{1,1}`. -/
theorem exists_bilateralRep (hp : IsNodeZeroPair slTwo q e₀ f₀) :
    ∃ φ : borel slTwo q →ₐ[ℂ] Module.End ℂ (ℤ →₀ ℂ), ∀ j : ℤ,
      (∀ s : ℤˣ, φ (Borel.k _ q s 0) (Finsupp.single j 1) =
        ((q ^ (2 * s * j) : ℂˣ) : ℂ) • Finsupp.single j 1) ∧
      φ (Borel.e _ q 0) (Finsupp.single j 1) =
        (((q : ℂ) ^ 2)⁻¹ * stepValue q j) • Finsupp.single (j + 1) 1 ∧
      φ e₀ (Finsupp.single j 1) = ((q : ℂ) ^ 2) • Finsupp.single (j - 1) 1 := by
  have h := q.ne_zero
  exact exists_ladderRep hq hp id (· + 1) (· - 1) _ _ (fun j => ⟨rfl, add_sub_cancel_right j 1⟩)
    (fun j => .inr ⟨rfl, sub_add_cancel j 1⟩) (fun j => by simp only [id]; field_simp)
    (fun j => by simp only [id]; field_simp)

/-- A weighted difference of two successive eigenvalues. -/
theorem stepValue_sub_mul (j : ℤ) : ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) *
    (stepValue q j - ((q : ℂ) ^ 2)⁻¹ * stepValue q (j - 1)) = 1 := by
  have h0 := q.ne_zero
  have h1 := sub_inv_ne_zero_of_not_isOfFinOrder hq
  have h2 : ((q ^ (-1 - 2 * (j - 1)) : ℂˣ) : ℂ) =
      (q : ℂ) ^ 2 * ((q ^ (-1 - 2 * j) : ℂˣ) : ℂ) := by
    rw [show -1 - 2 * (j - 1) = 2 + (-1 - 2 * j) by ring, zpow_add, Units.val_mul]
    norm_cast
  have h3 : ((q : ℂ) ^ 2)⁻¹ * ((q : ℂ) - (q : ℂ) ^ 2 * ((q ^ (-1 - 2 * j) : ℂˣ) : ℂ)) =
      (q : ℂ)⁻¹ - ((q ^ (-1 - 2 * j) : ℂˣ) : ℂ) := by
    field_simp
  rw [stepValue, stepValue, h2, Units.val_inv_eq_inv_val, ← mul_div_assoc, h3, ← sub_div,
    mul_div_assoc', div_eq_one_iff_eq (pow_ne_zero 2 h1)]
  ring

section bilateral

variable {Θ : (Option (Fin 1) → ℕ) → borel slTwo q ⊗[ℂ] QuantumLoop slTwo q}
  (hΘ : IsRaisingIntertwiner slTwo q e₀ f₀ Θ)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel slTwo q) V]
  [IsScalarTower ℂ (borel slTwo q) V] {W : TypeOneModule slTwo q} {N : ℕ} {w : ℕ → W}
  {ψ : ℕ → W →ₗ[ℂ] ℂ} (hw : IsString e₀ N w ψ) (b : Basis ℤ ℂ V)
  (hbe : ∀ j, Borel.e slTwo q 0 • b j = (((q : ℂ) ^ 2)⁻¹ * stepValue q j) • b (j + 1))
  (hbf : ∀ j, e₀ • b j = ((q : ℂ) ^ 2) • b (j - 1))

include hΘ hw hbe hbf in
/-- On the bilateral module the first diagonal leg is a scalar. -/
theorem leg_bilateral {f : ℕ → ℂ}
    (hf : ∀ m, leg (thetaMode V W Θ m) (ψ 0) (w 0) (b (-1)) = f m • b (-1)) (m : ℕ) :
    leg (thetaMode V W Θ m) (ψ 0) (w 0) = f m • (1 : End ℂ V) := by
  have hQ := q.ne_zero
  have hq2 := pow_ne_zero 2 hQ
  set E := Algebra.lsmul ℂ ℂ V (Borel.e slTwo q 0) with hE
  set F := Algebra.lsmul ℂ ℂ V e₀ with hF
  have hEb (j) : E (b j) = (((q : ℂ) ^ 2)⁻¹ * stepValue q j) • b (j + 1) := hbe j
  have hFb (j) : F (b j) = ((q : ℂ) ^ 2) • b (j - 1) := hbf j
  -- an operator that commutes with `F` is determined by one value
  have key (A : End ℂ V) (hA : Commute A F) {c : ℂ} (hc : A (b (-1)) = c • b (-1)) :
      A = c • (1 : End ℂ V) := by
    have hinj : Function.Injective F := by
      have hG : b.constr ℂ (fun j => ((q : ℂ) ^ 2)⁻¹ • b (j + 1)) ∘ₗ F = LinearMap.id :=
        b.ext fun j => by simp [hFb, hq2]
      exact LinearMap.injective_of_comp_eq_id _ _ hG
    have hFA (x) : F (A x) = A (F x) := (LinearMap.congr_fun hA.eq x).symm
    refine b.ext fun j => ?_
    rw [LinearMap.smul_apply, Module.End.one_apply]
    induction j using Int.inductionOn' (b := -1) with
    | zero => exact hc
    | succ j _ ih =>
      refine hinj ?_
      rw [hFA, map_smul, hFb, add_sub_cancel_right, map_smul, ih, smul_comm]
    | pred j _ ih =>
      refine smul_right_injective V hq2 ?_
      dsimp only
      rw [← map_smul, ← hFb, ← hFA, ih, map_smul, hFb, smul_comm]
  have hH : E * F - (q : ℂ) ^ 2 • (F * E) =
      (-(q : ℂ) ^ 2 * ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ))⁻¹) • (1 : End ℂ V) := b.ext fun j => by
    have h1 : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := FurtherTheory.SlTwoNode.sub_inv_ne_zero hq
    have h2 := eq_inv_of_mul_eq_one_right (stepValue_sub_mul hq j)
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hEb, hFb, map_smul,
      smul_smul, add_sub_cancel_right, sub_add_cancel, ← sub_smul, Module.End.one_apply]
    rw [← h2]
    congr 1
    field_simp
    ring
  have hcomm {m : ℕ} {δ : ℂ} (hδ : leg (thetaMode V W Θ m) (ψ 0) (w 1) = δ • F) :
      leg (thetaMode V W Θ m) (ψ 0) (w 0) = f m • (1 : End ℂ V) :=
    key _ (commute_top_leg hw hq hΘ hE.symm hF.symm hδ (by simp [hH])) (hf m)
  induction m with
  | zero =>
    refine hcomm (δ := 0) ?_
    have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
    have h := leg_relation_zero (V := V) hC hq hΘ (ψ 0) (w 0)
    rw [hw.eZero, hw.coord_eZero_zero, map_smul, map_zero, LinearMap.zero_apply] at h
    rw [(smul_eq_zero.1 h).resolve_left (zpow_ne_zero _ hQ), zero_smul]
  | succ m ih =>
    have h := (string_relation_none (V := V) hw hq hΘ hF.symm m 0 0).1
    rw [ih] at h
    refine hcomm
      (δ := ((q : ℂ) ^ (2 - N : ℤ))⁻¹ * (((q : ℂ) ^ (-N : ℤ) - (q : ℂ) ^ (N : ℤ)) * f m)) ?_
    rw [mul_smul, eq_inv_smul_iff₀ (zpow_ne_zero _ hQ)]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Nat.cast_zero, mul_zero,
      sub_zero, zero_add] at h
    linear_combination (norm := module) h

end bilateral

section anchor

open GarsideBaxter.SlTwo RepModule

variable (he₀ : (e₀ : QuantumLoop slTwo q) =
    toLoop _ q (k slTwo q (-1) 0 * x slTwo q (-1) 0 1))

/-- The coefficient of `e_1` on `L^+_{1,1}`. -/
theorem raiseCoeff_eq (n : ℕ) : GarsideBaxter.SlTwo.raiseCoeff q 0 n =
    ((q : ℂ) ^ 2)⁻¹ * stepValue q (-1 - (n + 1 : ℕ)) := by
  have hqq : qPow slTwo q 0 = q := FurtherTheory.SlTwoNode.qPow_eq
  have h1 := sub_inv_ne_zero_of_not_isOfFinOrder hq
  have h0 := q.ne_zero
  have h2 := sub_inv_mul_qInt q ((n : ℤ) + 1)
  have h3 : ((q ^ (-1 - 2 * (-1 - ((n + 1 : ℕ) : ℤ))) : ℂˣ) : ℂ) = (q : ℂ) ^ (2 * n + 3) := by
    rw [show -1 - 2 * (-1 - ((n + 1 : ℕ) : ℤ)) = ((2 * n + 3 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val]
  rw [stepValue, GarsideBaxter.SlTwo.raiseCoeff, hqq, h3]
  simp only [Units.val_inv_eq_inv_val] at h2 ⊢
  rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h2 ⊢
  simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h2 ⊢
  refine mul_left_cancel₀ (pow_ne_zero 2 h1) ?_
  have h4 : ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 *
      (qInt q (n + 1 : ℕ) * (0 ^ 2 * ((q : ℂ) ^ n)⁻¹ - (q : ℂ) ^ n) * ((q : ℂ) - (q : ℂ)⁻¹)⁻¹) =
        -(((q : ℂ) - (q : ℂ)⁻¹) * qInt q (n + 1 : ℕ) * (q : ℂ) ^ n) := by
    field_simp
    ring
  have h5 (a b : ℂ) :
      ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 * (a * (b / ((q : ℂ) - (q : ℂ)⁻¹) ^ 2)) = a * b := by
    rw [mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero 2 h1)]
  rw [h4, h5, h2]
  field_simp
  ring

include he₀ in
/-- The module `L^+_{1,1}` maps to the bilateral module. -/
theorem exists_prefundamental_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel slTwo q) V] [IsScalarTower ℂ (borel slTwo q) V]
    (b : Basis ℤ ℂ V)
    (hbe : ∀ j, Borel.e slTwo q 0 • b j =
      (((q : ℂ) ^ 2)⁻¹ * stepValue q j) • b (j + 1))
    (hbf : ∀ j, e₀ • b j = ((q : ℂ) ^ 2) • b (j - 1)) :
    ∃ f : cat (prefundamentalRep hq 1) →ₗ[ℂ] V, f (toCat _ (Finsupp.single 0 1)) = b (-1) ∧
      ∀ o v, f (nodeE slTwo q e₀ o • v) = nodeE slTwo q e₀ o • f v := by
  set ρ := prefundamentalRep hq 1
  set g : (ℕ →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ fun n : ℕ => b (-1 - n) with hg
  have hgs (n) : g (Finsupp.single n 1) = b (-1 - n) := by simp [hg]
  refine ⟨g ∘ₗ (toCat ρ).symm.toLinearMap, by simp [hgs], fun o v => ?_⟩
  obtain ⟨v, rfl⟩ := (toCat ρ).surjective v
  have h1 : ∀ a : borel slTwo q, (∀ n, g (ρ a (Finsupp.single n 1)) = a • b (-1 - n)) →
      g (ρ a v) = a • g v := fun a h => by
    have h2 : g ∘ₗ ρ a = Algebra.lsmul ℂ ℂ V a ∘ₗ g :=
      Finsupp.lhom_ext' fun n => LinearMap.ext_ring (by simpa [hgs] using h n)
    exact LinearMap.congr_fun h2 v
  rw [smul_toCat]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine h1 _ fun n => ?_
  have hqq : qPow slTwo q 0 = q := FurtherTheory.SlTwoNode.qPow_eq
  obtain _ | i := o
  · have h0 := (FurtherTheory.SlTwoNode.toLoop_e (q := q)).symm.trans he₀.symm
    have h3 : toLoop _ q (eZero slTwo q [] 0) ∈ borel slTwo q :=
      Algebra.subset_adjoin (.inr (.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))
    have h4 : e₀ = ((q ^ 2 : ℂˣ) : ℂ) • (⟨_, h3⟩ : borel slTwo q) := Subtype.ext h0.symm
    rw [nodeE, hbf]
    conv_lhs => rw [h4]
    rw [map_smul, prefundamentalRep_eZero, familyOp, LinearMap.smul_apply, Finsupp.lsum_single,
      LinearMap.smul_apply, Finsupp.lsingle_apply, Units.val_one, one_smul, map_smul, hgs]
    congr 2
    push_cast
    ring
  · rw [nodeE, Fin.eq_zero i, hbe, prefundamentalRep_e]
    obtain _ | n := n
    · simp [familyOp, stepValue]
    · rw [familyOp, Finsupp.lsum_single]
      dsimp only
      rw [LinearMap.smul_apply, Finsupp.lsingle_apply, map_smul, hgs, raiseCoeff_eq hq]
      congr 2
      push_cast
      ring

end anchor

end FurtherNotions.TransferMatrix
