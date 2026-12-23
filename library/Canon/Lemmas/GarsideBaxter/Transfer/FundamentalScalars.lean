/-
The top transfer coefficients of a fundamental module on the top of a simple module.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.CoproductTop
import Canon.Lemmas.GarsideBaxter.Transfer.FundamentalTop
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.TopComponent

/-!
# Fundamental modules at the top

On the highest vector of `W` the transfer coefficients of the fundamental module of `Y_{l,b}` at
the weights `ω_l` and `ω_l - α_l` are the scalar series `F` and `D`, and `D Ñ(Y) = F P̃(Y)` with
`Y = z b q_l`, where `Ñ / P̃` is the ℓ-weight of `W` at `l` read at infinity.

## Main statements

* `GarsideBaxter.Transfer.rescale_coe_reflect`.
* `GarsideBaxter.Transfer.exists_fundamentalScalars`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

/-- A reflected polynomial, rescaled. -/
theorem rescale_coe_reflect {P : Polynomial ℂ} {K : ℕ} (hP : P.natDegree ≤ K) (β : ℂ) :
    PowerSeries.rescale β ((P.reflect K : Polynomial ℂ) : PowerSeries ℂ) =
      ∑ j ∈ Finset.range (K + 1),
        PowerSeries.C (P.coeff j) * (PowerSeries.C β * PowerSeries.X) ^ (K - j) := by
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_reflect, map_sum]
  simp only [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n ≤ K
  · rw [Polynomial.revAt_le hn, Finset.sum_eq_single (K - n) (fun j hj hne => if_neg fun h => hne
      (by rw [Finset.mem_range] at hj; omega)) (by simp), if_pos (by omega),
      show K - (K - n) = n by omega, mul_comm]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact (Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)).symm

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

omit [Fintype I] [DecidableEq I] in
/-- A line of a module, as a line of its restriction. -/
theorem weightSpace_restrict_eq_span [Fintype I] [DecidableEq I] {V : TypeOneModule C q}
    {y : I → ℤ} {u : V} (hu : QuantumAffine.weightSpace C q V y = ℂ ∙ u) :
    QuantumAffine.Borel.weightSpace C q (Borel.restrict C q V)
      (QuantumAffine.Borel.weightCharacter C q y) = ℂ ∙ Baxter.toRestrict V u := by
  rw [Baxter.weightSpace_restrict, hu, Submodule.map_span, Set.image_singleton]
  rfl

/-- The weight spaces of a restriction span it. -/
theorem iSup_weightSpace_restrict (V : TypeOneModule C q) :
    ⨆ y : I → ℤ, QuantumAffine.Borel.weightSpace C q (Borel.restrict C q V)
      (QuantumAffine.Borel.weightCharacter C q y) = ⊤ := by
  simp only [Baxter.weightSpace_restrict, ← Submodule.map_iSup, V.typeOne.2, Submodule.map_top,
    LinearEquiv.range]

/-- **The top scalars of a fundamental module.** -/
theorem exists_fundamentalScalars (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {l : I} {b : ℂˣ} {V : TypeOneModule C q}
    (hV : IsKirillovReshetikhin C q V l 1 b) {W : TypeOneModule C q} {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (hω : IsHighestMonomial C q W ω top) {w₀ : W}
    (hw₀ : w₀ ≠ 0) (hline : QuantumAffine.weightSpace C q W ω = ℂ ∙ w₀)
    {K : ℕ} {P N : Polynomial ℂ} (hP : P.natDegree ≤ K) (hN : N.natDegree ≤ K)
    (hPN : (P : PowerSeries ℂ) * Baxter.monomialLWeight C q top l = N)
    (hφ : ∀ n : ℕ, phi C q 1 l n • w₀ =
      PowerSeries.coeff n (Baxter.monomialLWeight C q top l) • w₀)
    (hrel : ∑ k ∈ Finset.range (K + 1),
      P.coeff (K - k) • (x C q (-1) l ((k + 1 : ℕ) : ℤ) • w₀) = 0) :
    ∃ F D : PowerSeries ℂ, PowerSeries.constantCoeff F ≠ 0 ∧
      (∀ u ∈ QuantumAffine.weightSpace C q V (Pi.single l 1), ∀ m,
        thetaMode (Borel.restrict C q V) W Θ m (Baxter.toRestrict V u ⊗ₜ w₀) =
          (Complex.exp (h * (weightPairing C (Pi.single l 1) ω : ℂ)) * PowerSeries.coeff m F) •
            (Baxter.toRestrict V u ⊗ₜ w₀)) ∧
      (∀ m, twistedTrace C q Θ h (Borel.restrict C q V) W m (Pi.single l 1) w₀ =
        PowerSeries.coeff m F • w₀) ∧
      (∀ m, twistedTrace C q Θ h (Borel.restrict C q V) W m
          (Pi.single l 1 - C.toWeight (Pi.single l 1)) w₀ = PowerSeries.coeff m D • w₀) ∧
      D * PowerSeries.rescale ((b * qPow C q l : ℂˣ) : ℂ)
          ((N.reflect K : Polynomial ℂ) : PowerSeries ℂ) =
        F * PowerSeries.rescale ((b * qPow C q l : ℂˣ) : ℂ)
          ((P.reflect K : Polynomial ℂ) : PowerSeries ℂ) := by
  obtain ⟨v, v₂, hv0, hv₂0, hv, hv₂, -, hoff, hlow, -, hphi⟩ := exists_fundamentalTop hC hq hV
  set β : ℂˣ := b * qPow C q l
  set y₀ : I → ℤ := Pi.single l 1
  set y₁ : I → ℤ := Pi.single l 1 - C.toWeight (Pi.single l 1) with hy₁
  have hy : y₀ ≠ y₁ := fun h => by
    have h0 := congrFun
      (hC.toWeight_injective ((sub_eq_self.1 h.symm).trans C.toWeight_zero.symm)) l
    simp at h0
  set M := Borel.restrict C q V
  have hwi : Function.Injective (QuantumAffine.Borel.weightCharacter C q) :=
    weightCharacter_injective hq
  have hindM := GarsideBaxter.Borel.iSupIndep_weightSpace C q M
  have htopM := iSup_weightSpace_restrict V
  have htopM' : ⨆ χ, QuantumAffine.Borel.weightSpace C q M χ = ⊤ :=
    top_le_iff.1 (htopM.symm.le.trans
      (iSup_le fun y => le_iSup (QuantumAffine.Borel.weightSpace C q M) _))
  have hv' := weightSpace_restrict_eq_span hv
  have hv₂' := weightSpace_restrict_eq_span hv₂
  obtain ⟨φ₀, hφ₀, hφ₀'⟩ := exists_coord hindM htopM' hv' (fun h => hv0 (by simpa using h))
  obtain ⟨φ₁, hφ₁, hφ₁'⟩ := exists_coord hindM htopM' hv₂' (fun h => hv₂0 (by simpa using h))
  obtain ⟨ψ, hψ, hψ'⟩ := exists_coord (A := W) (p := QuantumAffine.weightSpace C q W)
    (QuantumAffine.iSupIndep_weightSpace fun i h => hq (IsOfFinOrder.of_pow h (C.d_pos i).ne'))
    W.typeOne.2 hline hw₀
  obtain ⟨T, hT⟩ := exists_pairCartan hq htopM W h
  obtain ⟨Δ, hΔ⟩ := exists_isNodeCoproduct hC hind hq (rMatrix_nodePair hΘ)
  set v' := Baxter.toRestrict V v
  set v₂' := Baxter.toRestrict V v₂
  have hvm : v' ∈
      QuantumAffine.Borel.weightSpace C q M (QuantumAffine.Borel.weightCharacter C q y₀) :=
    hv'.symm ▸ Submodule.mem_span_singleton_self v'
  have hv₂m : v₂' ∈
      QuantumAffine.Borel.weightSpace C q M (QuantumAffine.Borel.weightCharacter C q y₁) :=
    hv₂'.symm ▸ Submodule.mem_span_singleton_self v₂'
  have hwm : w₀ ∈ QuantumAffine.weightSpace C q W ω :=
    hline.symm ▸ Submodule.mem_span_singleton_self w₀
  have hVtop : IsHighestMonomial C q V y₀ (stringExponent (qPow C q l) l 1 b) := by
    have h := isHighestMonomial_of_hasTopMonomial hC hq
      (hasTopMonomial_of_isKirillovReshetikhin hC hq hV)
    rwa [show monomialWeight (stringExponent (qPow C q l) l 1 b) = y₀ by
      rw [show stringExponent (qPow C q l) l 1 b = Finsupp.single (l, b) 1 by simp [stringExponent],
        monomialWeight_single]] at h
  have hedge : ∀ γ : I → ℤ,
      QuantumAffine.Borel.weightSpace C q M
        (QuantumAffine.Borel.weightCharacter C q (y₀ + C.toWeight γ)) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (ω - C.toWeight γ) ≠ ⊥ → γ = 0 := by
    intro γ h₁ h₂
    rw [Baxter.weightSpace_restrict] at h₁
    rw [sub_eq_add_neg, ← C.toWeight_neg] at h₂
    obtain ⟨n, hn⟩ := exists_eq_neg_of_weightSpace_ne_bot hC hVtop
      fun h0 => h₁ (by rw [h0, Submodule.map_bot])
    obtain ⟨k, hk⟩ := exists_eq_neg_of_weightSpace_ne_bot hC hω h₂
    funext i
    have h1 := congrFun hn i
    have h2 := congrFun hk i
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    omega
  set c₀ := Complex.exp (-h * (weightPairing C y₀ ω : ℂ))
  set c₁ := Complex.exp (-h * (weightPairing C y₁ ω : ℂ))
  set F := PowerSeries.mk fun m =>
    c₀ * pairCoord φ₀ ψ (thetaMode M W Θ m (v' ⊗ₜ w₀))
  have hFeig : ∀ m, thetaMode M W Θ m (T (v' ⊗ₜ w₀)) =
      PowerSeries.coeff m F • (v' ⊗ₜ w₀) := fun m => by
    rw [hT _ _ _ hvm _ hwm, map_smul,
      thetaMode_tmul_eq_smul (φ := φ₀) (ψ := ψ) hC hq hΘ hφ₀ hv' hψ hline hedge m, smul_smul,
      PowerSeries.coeff_mk]
  refine ⟨F, PowerSeries.mk fun m => pairCoord φ₁ ψ (thetaMode M W Θ m (T (v₂' ⊗ₜ w₀))), ?_,
    fun u hu m => ?_, fun m => ?_, fun m => ?_, ?_⟩
  · -- the zeroth coefficient
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      coord_thetaMode_eq hC hq hΘ hψ' hvm hwm,
      show imaginaryDegree C 0 = 0 by funext o; cases o <;> simp [imaginaryDegree], rMatrix_zero hΘ,
      map_one, End.one_apply, pairCoord_tmul, hφ₀, hψ]
    simp [c₀]
  · rw [hv, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [map_smul, ← TensorProduct.smul_tmul', map_smul,
      thetaMode_tmul_eq_smul (φ := φ₀) (ψ := ψ) hC hq hΘ hφ₀ hv' hψ hline hedge m, smul_comm]
    congr 1
    rw [PowerSeries.coeff_mk, ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, one_mul]
  · rw [PowerSeries.coeff_mk]
    exact transferCoefficient_apply_eq hC hq hΘ h hindM htopM' hv' hφ₀ hφ₀' hline hψ hψ' m
  · rw [PowerSeries.coeff_mk, hT _ _ _ hv₂m _ hwm, map_smul, map_smul, smul_eq_mul]
    exact transferCoefficient_apply_eq hC hq hΘ h hindM htopM' hv₂' hφ₁ hφ₁' hline hψ hψ' m
  · -- the component equation
    have hmem : ∀ k : ℕ, toLoop C q (x C q (-1) l ((k + 1 : ℕ) : ℤ)) ∈ borel C q := fun k =>
      GarsideBaxter.Borel.xMinus_mem_borel hC hind hq l (by omega)
    have hxv : ∀ r : ℕ, (⟨_, hmem r⟩ : borel C q) • v' = (β : ℂ) ^ (r + 1) • v₂' := fun r => by
      change Baxter.toRestrict V
        (V.loopEnd (toLoop C q (x C q (-1) l ((r + 1 : ℕ) : ℤ))) v) = _
      rw [Baxter.loopEnd_toLoop_apply, hlow, map_smul, zpow_natCast]
    have hφv : φ₁ v' = 0 := hφ₁' _ (fun h => hy (hwi h)) _ hvm
    have hco : ∀ (k : ℕ) (a : ℂˣ),
        coproductEnd Δ M W a ⟨_, hmem k⟩ (v' ⊗ₜ w₀) = v' ⊗ₜ (x C q (-1) l ((k + 1 : ℕ) : ℤ) • w₀) +
          ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k, (a : ℂ) ^ (i.2 + 1) •
            (PowerSeries.coeff i.1 (Baxter.monomialLWeight C q top l) * (β : ℂ) ^ (i.2 + 1)) •
              (v₂' ⊗ₜ w₀) := fun k a => by
      rw [coproductEnd_lowering_top hC hind hq hΔ (rMatrix_nodePair hΘ) a hwm
        fun γ hγ => weightSpace_add_eq_bot_of_pos hC hω hγ]
      refine congrArg₂ (· + ·) (by rw [Baxter.loopEnd_toLoop_apply])
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [GarsideBaxter.Borel.xMinus, GarsideBaxter.Borel.act_apply (hmem i.2)]
      change _ • (((⟨_, hmem i.2⟩ : borel C q) • v') ⊗ₜ[ℂ] _) = _
      rw [hxv, Baxter.loopEnd_toLoop_apply, hφ, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    have hop : ∀ (k : ℕ) (a : ℂˣ),
        opCoproductEnd Δ M W a ⟨_, hmem k⟩ (v' ⊗ₜ w₀) =
          (a : ℂ) ^ (k + 1) • (β : ℂ) ^ (k + 1) • (v₂' ⊗ₜ w₀) +
          ∑ i ∈ Finset.HasAntidiagonal.antidiagonal k, (a : ℂ) ^ i.1 •
            (v' ⊗ₜ (PowerSeries.coeff i.1 (Baxter.monomialLWeight C q (Finsupp.single (l, b) 1) l) •
              (x C q (-1) l ((i.2 + 1 : ℕ) : ℤ) • w₀))) := fun k a => by
      have htopV : ∀ γ : I → ℤ, 0 < ∑ j, γ j → QuantumAffine.Borel.weightSpace C q M
          (QuantumAffine.Borel.weightCharacter C q y₀ * GarsideBaxter.Borel.rootWeight C q γ) =
            ⊥ := fun γ hγ => by
        rw [show QuantumAffine.Borel.weightCharacter C q y₀ * GarsideBaxter.Borel.rootWeight C q γ =
            QuantumAffine.Borel.weightCharacter C q (y₀ + C.toWeight γ) from
          funext fun j => (zpow_add _ _ _).symm, Baxter.weightSpace_restrict,
          weightSpace_add_eq_bot_of_pos hC hVtop hγ, Submodule.map_bot]
      rw [opCoproductEnd_lowering_top hC hind hq hΔ (rMatrix_nodePair hΘ) a hvm htopV]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
      · rw [GarsideBaxter.Borel.xMinus, GarsideBaxter.Borel.act_apply (hmem k)]
        change _ • (((⟨_, hmem k⟩ : borel C q) • v') ⊗ₜ[ℂ] _) = _
        rw [hxv, ← TensorProduct.smul_tmul']
      · have hm := GarsideBaxter.Borel.phi_mem_borel hC hind hq l i.1
        rw [GarsideBaxter.Borel.phiPlus, GarsideBaxter.Borel.act_apply hm]
        change _ • ((Baxter.toRestrict V (V.loopEnd (toLoop C q (phi C q 1 l (i.1 : ℤ))) v)) ⊗ₜ[ℂ]
          _)
          =
          _
        rw [Baxter.loopEnd_toLoop_apply, Baxter.loopEnd_toLoop_apply, hphi, map_smul,
          TensorProduct.smul_tmul]
    have h := component_equation (Δ := Δ) (Φ := pairCoord φ₁ ψ) (by simp [hφ₁, hψ, v₂']) hFeig
      (fun k => ⟨_, hmem k⟩) (fun n => PowerSeries.coeff n (Baxter.monomialLWeight C q top l))
      (fun n => (β : ℂ) ^ n) _ _ (fun k i => by simp [hφv])
      (fun k => exists_rSeries_intertwines hT htopM hC hind hq hh hΘ hΔ _) hco hop hrel
    set Y : PowerSeries ℂ := PowerSeries.C (β : ℂ) * PowerSeries.X with hYdef
    have hmon : ∀ (n : ℕ) (c : ℂ),
        PowerSeries.monomial n (c * (β : ℂ) ^ n) = PowerSeries.C c * Y ^ n := fun n c => by
      rw [hYdef, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, PowerSeries.monomial_eq_C_mul_X_pow]
    simp only [← mul_assoc, hmon] at h
    rw [reflect_identity PowerSeries.C hPN K Y, ← rescale_coe_reflect hN] at h
    have hR : ∑ k ∈ Finset.range (K + 1), PowerSeries.C (P.coeff (K - k)) * Y ^ (k + 1) =
        Y * PowerSeries.rescale (β : ℂ) ((P.reflect K : Polynomial ℂ) : PowerSeries ℂ) := by
      rw [rescale_coe_reflect hP, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show K + 1 - 1 - k = K - k by omega, show K - (K - k) = k by omega, pow_succ]
      ring
    rw [hR] at h
    have hY0 : Y ≠ 0 := fun h0 => by
      have := congrArg (PowerSeries.coeff 1) h0
      simp [hYdef] at this
    exact mul_left_cancel₀ hY0 (by rw [mul_left_comm, h, mul_left_comm])

end GarsideBaxter.Transfer
