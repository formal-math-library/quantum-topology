/-
The transfer coefficients of the positive prefundamental modules on a highest vector.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.Family
import Canon.Lemmas.GarsideBaxter.Transfer.CoproductTop
import Canon.Lemmas.GarsideBaxter.Transfer.ModeRecurrence
import Canon.Lemmas.GarsideBaxter.Transfer.PrefundamentalTop
import Canon.Lemmas.GarsideBaxter.Transfer.TopComponent

/-!
# The scalars of `L^+_{i,a}` at the highest vector

For a simple type 1 module `W` with highest vector `w` and a top vector `v` of `L^+_{i,a}` the
tensor `v ⊗ w` is an eigenvector of the modes of the R-matrix, with eigenvalue series `g`,
`g(0) = 1`.  On `w` the coefficient of the transfer matrix at weight `0` is `g`.  The component
equation of the currents `x^-_{i,r}`, with the recurrence that they satisfy on `w`, gives
`q^{d_i ω_i} g` at weight `-α_i`; at the other `-α_k` there is no weight.

## Main statements

* `GarsideBaxter.Transfer.exists_prefundamentalScalar`: one module `L^+_{i,a}`.
* `GarsideBaxter.Transfer.exists_prefundamentalScalars`: all of them, `g_{i,a}(z) = g_i(a z)`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter.Borel (rootWeight lowerWeight lowerSpace xMinus)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {h : ℂ} (hh : Complex.exp h = q) {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
  {W : TypeOneModule C q} [IsSimpleModule (QuantumAffine C q) W]
  {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (hW : IsHighestMonomial C q W ω top)
  {w : W} (hw0 : w ≠ 0) (hw : w ∈ QuantumAffine.weightSpace C q W ω)
include hC hind hq hh hΘ hW hw0 hw

/-- **The scalars of `L^+_{i,a}` at the highest vector**: the eigenvalue series of `v ⊗ w` and the
transfer coefficients at the weights `0` and `-α_k`. -/
theorem exists_prefundamentalScalar {L : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}
    (hL : QuantumAffine.Borel.IsSimpleOfLWeight C q L
      (QuantumAffine.Borel.prefundamentalLWeight i a 1)) :
    ∃ g : PowerSeries ℂ, PowerSeries.constantCoeff g = 1 ∧
      (∀ v ∈ QuantumAffine.Borel.weightSpace C q L 1, ∀ m,
        thetaMode L W Θ m (v ⊗ₜ w) = PowerSeries.coeff m g • (v ⊗ₜ w)) ∧
      ∀ m, twistedTrace C q Θ h L W m 0 w = PowerSeries.coeff m g • w ∧
        twistedTrace C q Θ h L W m (-C.toWeight (Pi.single i 1)) w =
          (((q ^ ((C.d i : ℤ) * ω i) : ℂˣ) : ℂ) * PowerSeries.coeff m g) • w ∧
        ∀ k ≠ i, twistedTrace C q Θ h L W m (-C.toWeight (Pi.single k 1)) w = 0 := by
  have hLO := Borel.IsSimpleOfLWeight.isCategoryO hC hind hq
    (Baxter.isRationalLWeight_prefundamentalLWeight i a) hL
  -- the weights of the two factors
  have hLroot : ∀ {γ : I → ℤ}, QuantumAffine.Borel.weightSpace C q L (rootWeight C q γ) ≠ ⊥ →
      ∃ n : I → ℕ, γ = -fun j => (n j : ℤ) := fun hne =>
    (exists_eq_rootWeight_of_ne_bot hC hind hq hL hne).imp fun n hn =>
      Borel.rootWeight_injective hC hq hn
  have hLtop : ⨆ y : I → ℤ, QuantumAffine.Borel.weightSpace C q L
      (QuantumAffine.Borel.weightCharacter C q y) = ⊤ := by
    refine eq_top_iff.2 (hLO.1.ge.trans (iSup_le fun μ => ?_))
    by_cases hμ : QuantumAffine.Borel.weightSpace C q L μ = ⊥
    · simp [hμ]
    obtain ⟨n, rfl⟩ := exists_eq_rootWeight_of_ne_bot hC hind hq hL hμ
    exact le_iSup (fun y => QuantumAffine.Borel.weightSpace C q L
      (QuantumAffine.Borel.weightCharacter C q y)) (C.toWeight (-fun j => (n j : ℤ)))
  have hone : QuantumAffine.Borel.weightCharacter C q (0 : I → ℤ) = 1 := by
    ext j
    simp [QuantumAffine.Borel.weightCharacter]
  -- the lines of `v`, of `v' = x^-_{i,1} v` and of `w`
  obtain ⟨v, hv0, -, hv, -⟩ := exists_top hC hind hq hL
  have hvline := weightSpace_one_eq_span hC hind hq hL hv0 hv
  rw [← hone] at hvline
  set v' := xMinus C q L i 1 v
  set y : I → ℤ := -C.toWeight (Pi.single i 1) with hy
  have hlower : ∀ k : I, QuantumAffine.Borel.weightSpace C q L
      (QuantumAffine.Borel.weightCharacter C q (-C.toWeight (Pi.single k 1))) =
        lowerSpace C q L 1 (Pi.single k 1) := fun k => by
    rw [lowerSpace, lowerWeight, one_mul, rootWeight, ← C.toWeight_neg]
    congr 4
    funext j
    simp [Pi.single_apply]
  have hv'line := (hlower i).trans (lowerSpace_single_self hC hind hq hL hv hv0)
  have hv' := hv'line ▸ Submodule.mem_span_singleton_self v'
  have hwline := weightSpace_highest_eq_span hC hind hq hW hw0 hw
  obtain ⟨φ, hφv, hφ⟩ := exists_coord (Borel.iSupIndep_weightSpace C q L) hLO.1 hvline hv0
  obtain ⟨φ', hφv', hφ'⟩ := exists_coord (Borel.iSupIndep_weightSpace C q L) hLO.1 hv'line
    (xMinus_one_top_ne_zero hC hind hq hL hv hv0)
  obtain ⟨ψ, hψw, hψ⟩ := exists_coord
    (QuantumAffine.iSupIndep_weightSpace (C := C) (V := W) (Borel.not_isOfFinOrder_qPow hq))
    W.typeOne.2 hwline hw0
  -- the eigenvalue of `v ⊗ w`
  set g : PowerSeries ℂ :=
    PowerSeries.mk fun m => pairCoord φ ψ (thetaMode L W Θ m (v ⊗ₜ w))
  have heig : ∀ m, thetaMode L W Θ m (v ⊗ₜ w) = PowerSeries.coeff m g • (v ⊗ₜ w) := fun m => by
    rw [PowerSeries.coeff_mk]
    refine thetaMode_tmul_eq_smul (y := 0) (z := ω) hC hq hΘ hφv hvline hψw hwline
      (fun γ hγ hγ' => ?_) m
    rw [zero_add] at hγ
    rw [sub_eq_add_neg, ← C.toWeight_neg] at hγ'
    obtain ⟨n, hn⟩ := hLroot hγ
    obtain ⟨n', hn'⟩ := exists_eq_neg_of_weightSpace_ne_bot hC hW hγ'
    funext j
    have h1 := congrFun hn j
    have h2 := congrFun hn' j
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    omega
  refine ⟨g, ?_, fun u hu m => ?_, fun m => ⟨?_, ?_, fun k hk => ?_⟩⟩
  · rw [PowerSeries.constantCoeff_mk, coord_thetaMode_eq hC hq hΘ hψ (hone ▸ hv) hw,
      show imaginaryDegree C 0 = 0 by funext o; cases o <;> simp [imaginaryDegree], rMatrix_zero hΘ,
      map_one, End.one_apply, pairCoord_tmul, hφv, hψw, one_mul]
  · rw [← hone, hvline, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [← TensorProduct.smul_tmul', map_smul, heig, smul_comm]
  · rw [transferCoefficient_apply_eq hC hq hΘ h (Borel.iSupIndep_weightSpace C q L) hLO.1 hvline
      hφv hφ hwline hψw hψ, ← C.toWeight_zero, exp_weightPairing_toWeight hC hh]
    simp [g]
  · rw [transferCoefficient_apply_eq hC hq hΘ h (Borel.iSupIndep_weightSpace C q L) hLO.1 hv'line
      hφv' hφ' hwline hψw hψ]
    obtain ⟨T, hT⟩ := exists_pairCartan hq hLtop W h
    obtain ⟨Δ, hΔ⟩ := exists_isNodeCoproduct hC hind hq (rMatrix_nodePair hΘ)
    obtain ⟨K, P, N, -, -, -, hPK, hNK, hPN, hphi, hrec⟩ :=
      exists_modeRecurrence hC hind hq hW hw0 hw i
    set β : ℕ → ℂ := fun n => if n = 1 then 1 else 0
    set c : ℕ → ℂ := fun n => PowerSeries.coeff n (Baxter.monomialLWeight C q top i)
    set ξ : ℕ → ℕ × ℕ → L ⊗[ℂ] W := fun _ mn => Borel.phiPlus C q L i mn.1 v ⊗ₜ
      W.loopEnd (toLoop C q (x C q (-1) i ((mn.2 + 1 : ℕ) : ℤ))) w
    have hlow : ∀ n : ℕ, xMinus C q L i ((n + 1 : ℕ) : ℤ) v = β (n + 1) • v' := fun n => by
      rcases n with _ | n
      · simp [β, v']
      · rw [xMinus_top_eq_zero hC hind hq hL hv (by simp only [if_true]; omega)]
        simp [β]
    have hne : (1 : I → ℂˣ) ≠ QuantumAffine.Borel.weightCharacter C q y := fun he => by
      rw [hy, ← C.toWeight_neg, ← Borel.rootWeight_zero (C := C) (q := q)] at he
      simpa using congrFun (Borel.rootWeight_injective hC hq he) i
    have hΦξ : ∀ k mn, pairCoord φ' ψ (ξ k mn) = 0 := fun k mn => by
      rw [pairCoord_tmul, (apply_top hC hind hq hL hv i mn.1).2, map_smul, hφ' 1 hne v hv,
        smul_zero, zero_mul]
    have hTv : T (v ⊗ₜ w) = v ⊗ₜ w := by
      rw [hT 0 ω v (hone ▸ hv) w hw, ← C.toWeight_zero, exp_weightPairing_toWeight hC hh]
      simp
    have h1 := component_equation (Φ := pairCoord φ' ψ) (v := v) (v' := v') (T := T) (Δ := Δ)
      (Θ := Θ) (by rw [pairCoord_tmul, hφv', hψw, one_mul]) (fun m => by rw [hTv, heig])
      (fun k => ⟨toLoop C q (x C q (-1) i ((k + 1 : ℕ) : ℤ)),
        Borel.xMinus_mem_borel hC hind hq i (by omega)⟩) c β
      (fun k => W.loopEnd (toLoop C q (x C q (-1) i ((k + 1 : ℕ) : ℤ))) w) ξ hΦξ
      (fun k => exists_rSeries_intertwines hT hLtop hC hind hq hh hΘ hΔ _)
      (fun k b => ?_) (fun k b => ?_) (s := Finset.range (K + 1))
      (c := fun k => P.coeff (K - k)) ?_
    · have hsum : ∀ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.monomial (j.2 + 1) (P.coeff (K - k) * (c j.1 * β (j.2 + 1))) =
            PowerSeries.monomial 1 (c k * P.coeff (K - k)) := fun k _ => by
        rw [Finset.sum_eq_single (k, 0) (fun j hj hne' => ?_) (by simp)]
        · simp [β, mul_comm]
        · have hj2 : j.2 ≠ 0 := fun h0 => hne' (Prod.ext
            (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hj; omega) h0)
          simp [β, hj2]
      have hR : ∑ k ∈ Finset.range (K + 1),
          PowerSeries.monomial (k + 1) (P.coeff (K - k) * β (k + 1)) =
            PowerSeries.monomial 1 (P.coeff K) := by
        rw [Finset.sum_eq_single (0 : ℕ) (fun k _ hk => by simp [β, hk]) (by simp)]
        simp [β]
      have hN : N.coeff K = ∑ k ∈ Finset.range (K + 1), c k * P.coeff (K - k) := by
        rw [← Polynomial.coeff_coe, ← hPN, mul_comm, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => PowerSeries.coeff i _ *
            PowerSeries.coeff j (P : PowerSeries ℂ)]
        simp [c]
      rw [Finset.sum_congr rfl hsum, ← map_sum, ← hN, hNK, hR] at h1
      have h2 := congrArg (PowerSeries.coeff (m + 1)) h1
      simp only [PowerSeries.monomial_eq_C_mul_X_pow, pow_one, ← mul_assoc,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
        hT y ω v' hv' w hw, map_smul, smul_eq_mul] at h2
      congr 1
      refine mul_right_cancel₀ (mul_ne_zero (Units.ne_zero (q ^ (-((C.d i : ℤ) * ω i)))) hPK)
        ((mul_assoc _ _ _).symm.trans (h2.trans ?_))
      simp only [zpow_neg, Units.val_inv_eq_inv_val]
      field_simp
    · rw [coproductEnd_lowering_top hC hind hq hΔ (rMatrix_nodePair hΘ) b hw
        (fun γ hγ => weightSpace_add_eq_bot_of_pos hC hW hγ) i k _ v]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hlow, Baxter.loopEnd_toLoop_apply, hphi, TensorProduct.smul_tmul_smul, mul_comm]
    · rw [opCoproductEnd_lowering_top hC hind hq hΔ (rMatrix_nodePair hΘ) b (ω := 1) hv
      (fun γ hγ => ?_) i k _ w]
      · rw [hlow, ← TensorProduct.smul_tmul']
      · by_contra hne'
        rw [one_mul] at hne'
        obtain ⟨n, rfl⟩ := hLroot hne'
        exact absurd hγ (by simp [Finset.sum_nonneg])
    · simpa only [Baxter.loopEnd_toLoop_apply, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
        using hrec
  · rw [transferCoefficient_eq_zero h L W m ((hlower k).trans
      (lowerSpace_single_of_ne hC hind hq hL hk)), LinearMap.zero_apply]

/-- **The scalars of all `L^+_{i,a}`**: there are series `g_i`, `g_i(0) = 1`, giving the transfer
coefficients of `L^+_{i,a}` at the weights `0` and `-α_k`, with `z` scaled by `a`. -/
theorem exists_prefundamentalScalars :
    ∃ g : I → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (g i) = 1) ∧
      ∀ (i : I) (a : ℂˣ) (L : ModuleCat.{0} (borel C q)),
        QuantumAffine.Borel.IsSimpleOfLWeight C q L
          (QuantumAffine.Borel.prefundamentalLWeight i a 1) →
        ∀ m, twistedTrace C q Θ h L W m 0 w =
              ((a : ℂ) ^ m * PowerSeries.coeff m (g i)) • w ∧
          twistedTrace C q Θ h L W m (-C.toWeight (Pi.single i 1)) w =
            (((q ^ ((C.d i : ℤ) * ω i) : ℂˣ) : ℂ) *
              ((a : ℂ) ^ m * PowerSeries.coeff m (g i))) • w ∧
          ∀ k ≠ i, twistedTrace C q Θ h L W m (-C.toWeight (Pi.single k 1)) w = 0 := by
  choose L₁ hL₁ _ using fun i => Prefundamental.exists_prefundamental hC hind hq i 1 1
  choose g hg0 _ hg using fun i => exists_prefundamentalScalar hC hind hq hh hΘ hW hw0 hw (hL₁ i)
  refine ⟨g, hg0, fun i a L hL m => ?_⟩
  have ht := transferCoefficient_of_isGradingTwist
    (isGradingTwist_prefundamental hC hind hq i (hL₁ i) hL) hΘ h W m
  obtain ⟨h0, h1, h2⟩ := hg i m
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rw [ht, LinearMap.smul_apply, h0, smul_smul]
  · rw [ht, LinearMap.smul_apply, h1, smul_smul, mul_left_comm]
  · rw [ht, LinearMap.smul_apply, h2 k hk, smul_zero]

end GarsideBaxter.Transfer
