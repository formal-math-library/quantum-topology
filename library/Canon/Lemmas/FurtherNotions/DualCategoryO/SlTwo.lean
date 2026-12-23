/-
The positive prefundamental representations of the category O* for quantum affine sl(2).
-/
import Canon.Lemmas.GarsideBaxter.Borel.Exchange
import Canon.Lemmas.FurtherNotions.DualCategoryO.InverseParameter
import Canon.Lemmas.FurtherNotions.TransferMatrix.LadderSlTwo

/-!
# The module `R^+_{1,a}` for `sl(2)`

The module `R^+_{1,a}` has a basis `v_j`, `j ≥ 0`, with `x^+_{1,0} v_j = q^{2j} v_{j+1}` and
`φ^+_1(z) v_j = q^{2j} (1 - za) v_j`.

## Main statements

* `FurtherNotions.GradedDual.exists_ascending_basis`.
* `FurtherNotions.GradedDual.lowering_smul_basis`: the lowering currents on such a basis.
-/

open Module MulOpposite QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Borel
open GarsideBaxter.SlTwo
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.GradedDual

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {a : ℂˣ} {V : ModuleCat.{0} (borel slTwo q)}
include hq

/-- `R^+_{1,a}` has a basis dual to the one of `L^+_{1,a}` at `q⁻¹`. -/
theorem exists_dual_basis (hV : IsDualPrefundamental slTwo q 0 a 1 V) :
    ∃ v : Basis ℕ ℂ V, ∀ (b : borel slTwo q) (j : ℕ), ∀ i, v.repr (b • v j) i =
      prefundamentalRep (q := q⁻¹) (by rwa [isOfFinOrder_inv_iff]) a
        (unop (invertBorel (mul_inv_cancel q) (inv_mul_cancel q) b)) (Finsupp.single i 1) j := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hind := slTwo_isIndecomposable
  have hq' : ¬ IsOfFinOrder q⁻¹ := by rwa [isOfFinOrder_inv_iff]
  obtain ⟨L, β, -, hL, hβ, hrange, hr, hadj⟩ :=
    exists_inverse_pairing hC hind hq (mul_inv_cancel q) (inv_mul_cancel q) hV
  obtain ⟨hO, D, hD, -⟩ := hV
  have hfin := ((isCategoryO_iff hD).1 ((isCategoryODual_iff hD).1 hO)).1
  obtain ⟨f⟩ := GarsideBaxter.Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq'
    (prefundamental_isSimpleOfLWeight hq' a) hL
  let t : (ℕ →₀ ℂ) ≃ₗ[ℂ] L :=
    (RepModule.of (prefundamentalRep hq' a)).trans (f.restrictScalars ℂ)
  have ht : ∀ b x, b • t x = t (prefundamentalRep hq' a b x) := fun b x => by
    change b • f (RepModule.of _ x) = f (RepModule.of _ (prefundamentalRep hq' a b x))
    rw [← map_smul f, RepModule.smul_of]
  have hweight : ∀ (ω : Fin 1 → ℂˣ) x, t x ∈ QuantumAffine.Borel.weightSpace slTwo q⁻¹ L ω ↔
      ∀ j, x j ≠ 0 → qPow slTwo q⁻¹ 0 ^ (-2 * (j : ℤ)) = ω 0 := fun ω x => by
    rw [← prefundamental_mem_weightSpace hq' a ω x, GarsideBaxter.Borel.mem_weightSpace_iff,
      GarsideBaxter.Borel.mem_weightSpace_iff]
    refine forall_congr' fun i => ?_
    rw [ht, RepModule.smul_of, ← map_smul t, ← map_smul (RepModule.of _), t.injective.eq_iff]
    exact (RepModule.of (prefundamentalRep hq' a)).injective.eq_iff.symm
  have hv : ∀ j : ℕ, ∃ v : V, ∀ x, β (t x) v = x j := fun j => by
    have hs : {ω | ∃ u ∈ QuantumAffine.Borel.weightSpace slTwo q⁻¹ L ω,
        (Finsupp.lapply j ∘ₗ t.symm.toLinearMap : Dual ℂ L) u ≠ 0}.Subsingleton := by
      rintro ω ⟨u, hu, hne⟩ ω' ⟨u', hu', hne'⟩
      obtain ⟨x, rfl⟩ := t.surjective u
      obtain ⟨x', rfl⟩ := t.surjective u'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        Finsupp.lapply_apply] at hne hne'
      exact funext fun i => by
        rw [Fin.eq_zero i, ← (hweight ω x).1 hu j hne, ← (hweight ω' x').1 hu' j hne']
    obtain ⟨v, hv⟩ := (FiniteForms.mem_range_flip_iff (iSupIndep_weightSpace slTwo q V) hD.1 hβ
      hrange hr _).2 hs.finite
    exact ⟨v, fun x => (LinearMap.congr_fun hv (t x)).trans (by simp)⟩
  choose v hv using hv
  have hb : DualBases v fun i => β (t (Finsupp.single i 1)) :=
    { eval_same := fun i => by simp [hv]
      eval_of_ne := fun i j h => by simp [hv, Finsupp.single_eq_of_ne h.symm]
      total := fun {m m'} h => by
        refine FiniteForms.flip_injective (iSupIndep_weightSpace slTwo q V) hD.1 hrange hr
          (LinearMap.ext fun u => ?_)
        obtain ⟨x, rfl⟩ := t.surjective u
        exact LinearMap.congr_fun (Finsupp.lhom_ext' (φ := β.flip m ∘ₗ t.toLinearMap)
          (ψ := β.flip m' ∘ₗ t.toLinearMap) fun i => LinearMap.ext_ring (h i)) x
      finite := fun m => by
        have hm := (FiniteForms.mem_range_flip_iff (iSupIndep_weightSpace slTwo q V) hD.1 hβ
          hrange hr (β.flip m)).1 ⟨m, rfl⟩
        refine Set.Finite.of_injOn
          (f := fun (j : ℕ) (_ : Fin 1) => qPow slTwo q⁻¹ 0 ^ (-2 * (j : ℤ)))
          (fun j hj => Set.mem_ofPred_eq.mpr
            ⟨t (Finsupp.single j 1), (hweight _ _).2 fun i hi => ?_, hj⟩)
          (fun j _ i _ h => GarsideBaxter.SlTwo.qPow_zpow_injective hq' (congrFun h 0)) hm
        rw [(Finsupp.single_apply_ne_zero.1 hi).1] }
  refine ⟨hb.basis, fun b j i => ?_⟩
  rw [hb.basis_repr_apply, hb.coe_basis, hb.coeffs_apply, ← hadj, ht, hv]

/-- **The module `R^+_{1,a}`** has a basis `v_j`, `j ≥ 0`, with `k v_j = q^{2j} v_j`,
`x^+_{1,0} v_j = q^{2j} v_{j+1}` and `φ^+_1(z) v_j = q^{2j} (1 - za) v_j`. -/
theorem exists_ascending_basis (hV : IsDualPrefundamental slTwo q 0 a 1 V) :
    ∃ v : Basis ℕ ℂ V, ∀ j,
      (∀ s : ℤˣ, QuantumAffine.Borel.k slTwo q s 0 • v j =
        ((q ^ (2 * s * (j : ℤ)) : ℂˣ) : ℂ) • v j) ∧
      QuantumAffine.Borel.e slTwo q 0 • v j = (q : ℂ) ^ (2 * j) • v (j + 1) ∧
      ∀ m : ℕ, ∃ h : toLoop slTwo q (phi slTwo q 1 0 m) ∈ borel slTwo q,
        (⟨_, h⟩ : borel slTwo q) • v j = ((q : ℂ) ^ (2 * j) *
          PowerSeries.coeff m (1 - PowerSeries.C (a : ℂ) * PowerSeries.X)) • v j := by
  have hq' : ¬ IsOfFinOrder q⁻¹ := by rwa [isOfFinOrder_inv_iff]
  have hqq : qPow slTwo q⁻¹ 0 = q⁻¹ := FurtherTheory.SlTwoNode.qPow_eq
  obtain ⟨u, hu⟩ := exists_dual_basis hq hV
  have hc : ∀ j : ℕ, raiseCoeff q⁻¹ 0 j ≠ 0 := fun j => by
    have hv := sub_ne_zero.1 (qPow_sub_inv_ne_zero hq')
    rw [Units.val_inv_eq_inv_val] at hv
    simp [raiseCoeff, hv, qInt_qPow_ne_zero hq' (show (j : ℤ) + 1 ≠ 0 by omega),
      sub_eq_zero, (qPow slTwo q⁻¹ 0).ne_zero]
  have hk : ∀ (s : ℤˣ) (j : ℕ), QuantumAffine.Borel.k slTwo q s 0 • u j =
      ((q ^ (2 * s * (j : ℤ)) : ℂˣ) : ℂ) • u j := fun s j => by
    refine u.repr.injective (Finsupp.ext fun i => ?_)
    rw [hu, unop_invertBorel_k, prefundamentalRep_k, familyOp_k_apply, hqq, map_smul, u.repr_self,
      one_mul, ← zpow_mul, inv_zpow', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Finsupp.single_apply, show -(-2 * (j : ℤ) * (s : ℤ)) = 2 * s * j by ring]
    simp [eq_comm]
  have he : ∀ j : ℕ, QuantumAffine.Borel.e slTwo q 0 • u j = raiseCoeff q⁻¹ 0 j • u (j + 1) :=
    fun j => by
    refine u.repr.injective (Finsupp.ext fun i => ?_)
    rw [hu, unop_invertBorel_e, prefundamentalRep_e, familyOp_e_apply, map_smul, u.repr_self,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
    simp [eq_comm]
  let μ : ℕ → ℂˣ := fun j =>
    Nat.rec 1 (fun j m => m * Units.mk0 (raiseCoeff q⁻¹ 0 j) (hc j) * (q ^ (2 * j))⁻¹) j
  have hμ : ∀ j, (μ j).val * raiseCoeff q⁻¹ 0 j = (q : ℂ) ^ (2 * j) * (μ (j + 1)).val := fun j => by
    have h : μ (j + 1) = μ j * Units.mk0 (raiseCoeff q⁻¹ 0 j) (hc j) * (q ^ (2 * j))⁻¹ := rfl
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, h, mul_comm (q ^ (2 * j)),
      inv_mul_cancel_right]
    simp
  refine ⟨u.unitsSMul μ, fun j => ⟨fun s => ?_, ?_, fun m => ?_⟩⟩
  · rw [Basis.unitsSMul_apply, Units.smul_def, smul_comm, hk, smul_comm]
  · rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, smul_comm, he,
      smul_smul, smul_smul, hμ]
  · obtain ⟨h', hval⟩ := prefundamentalRep_phi hq' a 0 m
    have h : toLoop slTwo q (phi slTwo q 1 0 m) ∈ borel slTwo q :=
      phi_mem_borel (CartanDatum.isFiniteType_typeA 1) slTwo_isIndecomposable hq 0 m
    refine ⟨h, ?_⟩
    have hι : unop (invertBorel (mul_inv_cancel q) (inv_mul_cancel q) (⟨_, h⟩ : borel slTwo q)) =
        ⟨_, h'⟩ := Subtype.ext ((coe_unop_invertBorel _ _ _).trans
          (congrArg unop (invertLoop_phi (mul_inv_cancel q) 1 0 m)))
    have hφ : (⟨_, h⟩ : borel slTwo q) • u j = ((q : ℂ) ^ (2 * j) *
        PowerSeries.coeff m (1 - PowerSeries.C (a : ℂ) * PowerSeries.X)) • u j := by
      refine u.repr.injective (Finsupp.ext fun i => ?_)
      rw [hu, hι, hval, map_smul, u.repr_self, LinearMap.smul_apply, Finsupp.smul_apply,
        familyOp_k_apply]
      have hΨ : QuantumAffine.Borel.prefundamentalLWeight (0 : Fin 1) a 1 0 =
          1 - PowerSeries.C (a : ℂ) * PowerSeries.X := by
        simp [QuantumAffine.Borel.prefundamentalLWeight]
      obtain rfl | hij := eq_or_ne i j
      · rw [hΨ, hqq, Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_same, one_mul,
          inv_zpow', neg_mul, neg_neg, smul_eq_mul, smul_eq_mul, mul_comm]
        norm_cast
        simp
      · simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm]
    rw [Basis.unitsSMul_apply, Units.smul_def, smul_comm, hφ, smul_comm]

/-- On a basis of `R^+_{1,a}` as in `exists_ascending_basis` the lowering currents act by
`x^-_{1,1} v_j = a q^{1-j} [j] / (q - q⁻¹) v_{j-1}` and by `x^-_{1,r} v_j = 0` for `r > 1`. -/
theorem lowering_smul_basis {v : Basis ℕ ℂ V}
    (hv : ∀ j, QuantumAffine.Borel.k slTwo q 1 0 • v j = (q : ℂ) ^ (2 * j) • v j ∧
      QuantumAffine.Borel.e slTwo q 0 • v j = (q : ℂ) ^ (2 * j) • v (j + 1) ∧
      ∀ m : ℕ, ∃ h : toLoop slTwo q (phi slTwo q 1 0 m) ∈ borel slTwo q,
        (⟨_, h⟩ : borel slTwo q) • v j = ((q : ℂ) ^ (2 * j) *
          PowerSeries.coeff m (1 - PowerSeries.C (a : ℂ) * PowerSeries.X)) • v j) (r j : ℕ) :
    ∃ h : toLoop slTwo q (x slTwo q (-1) 0 (r + 1 : ℕ)) ∈ borel slTwo q,
      (⟨_, h⟩ : borel slTwo q) • v j =
        (if r = 0 then (a : ℂ) * (q : ℂ) ^ (1 - (j : ℤ)) * qInt q j / (q - (q : ℂ)⁻¹) else 0) •
          v (j - 1) := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hind := slTwo_isIndecomposable
  have hxp : ∀ (i : Fin 1) (m : ℕ), toLoop slTwo q (x slTwo q 1 i m) ∈ borel slTwo q := fun i m =>
    xPlus_mem_borel hC hind hq i (by omega)
  have hxm : ∀ (i : Fin 1) (m : ℕ), toLoop slTwo q (x slTwo q (-1) i (m + 1 : ℕ)) ∈ borel slTwo q :=
    fun i m => xMinus_mem_borel hC hind hq i (by push_cast; omega)
  have hφ : ∀ (i : Fin 1) (m : ℕ), toLoop slTwo q (phi slTwo q 1 i m) ∈ borel slTwo q := fun i m =>
    phi_mem_borel hC hind hq i m
  have hqq : qPow slTwo q 0 = q := FurtherTheory.SlTwoNode.qPow_eq
  have hd : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder hq
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  refine ⟨hxm 0 r, ?_⟩
  rw [← act_apply]
  let c : ℕ → ℂ := fun j =>
    if r = 0 then (a : ℂ) * (q : ℂ) ^ (1 - (j : ℤ)) * qInt q j / (q - (q : ℂ)⁻¹) else 0
  change xMinus slTwo q V 0 (r + 1 : ℕ) (v j) = c j • v (j - 1)
  induction j with
  | zero =>
    have h0 : v 0 ∈ QuantumAffine.Borel.weightSpace slTwo q V 1 :=
      GarsideBaxter.Borel.mem_weightSpace_iff.2 fun i => by
        rw [Fin.eq_zero i, (hv 0).1]; simp
    have h1 := GarsideBaxter.Borel.mem_weightSpace_iff.1
      (xMinus_apply_mem_weightSpace (hxm 0 r) h0) 0
    have hk : ∀ (w : V) (i : ℕ), v.repr (QuantumAffine.Borel.k slTwo q 1 0 • w) i =
        (q : ℂ) ^ (2 * i) * v.repr w i := fun w i => by
      have h : v.coord i ∘ₗ Algebra.lsmul ℂ ℂ V (QuantumAffine.Borel.k slTwo q 1 0) =
          (q : ℂ) ^ (2 * i) • v.coord i := v.ext fun j => by
        change v.coord i (QuantumAffine.Borel.k slTwo q 1 0 • v j) = _
        rw [(hv j).1, map_smul, LinearMap.smul_apply, v.coord_apply, v.repr_self,
          Finsupp.single_apply]
        split_ifs with hij
        · rw [hij]
        · simp
      exact LinearMap.congr_fun h w
    have hw : xMinus slTwo q V 0 (r + 1 : ℕ) (v 0) = 0 := v.repr.injective (Finsupp.ext fun i => by
      have h2 := hk (xMinus slTwo q V 0 (r + 1 : ℕ) (v 0)) i
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
      have h3 : ((1 : Fin 1 → ℂˣ) * rootWeight slTwo q (-Pi.single 0 1)) 0 = q ^ (-2 : ℤ) := by
        simp [rootWeight_apply, CartanDatum.toWeight_apply, hqq, slTwo.cartan_diag]
      rw [h3] at h2
      have h4 : (q : ℂ) ^ (2 * i) ≠ ((q ^ (-2 : ℤ) : ℂˣ) : ℂ) := fun h => by
        rw [← Units.val_pow_eq_pow_val, Units.val_inj, ← zpow_natCast] at h
        have := injective_zpow_iff_not_isOfFinOrder.2 hq h
        omega
      exact ((mul_eq_mul_right_iff.1 h2).resolve_left h4.symm).trans
        (DFunLike.congr_fun v.repr.map_zero i).symm)
    rw [hw]
    simp [c, qInt]
  | succ j ih =>
    have h := LinearMap.congr_fun
      (GarsideBaxter.Borel.xPlus_mul_xMinus (V := V) hxp hxm hφ 0 0 0 r) (v j)
    have he : ∀ i, xPlus slTwo q V 0 (0 : ℕ) (v i) = (q : ℂ) ^ (2 * i) • v (i + 1) := fun i => by
      rw [← (hv i).2.1]
      exact act_apply _ _
    obtain ⟨hm, hval⟩ := (hv j).2.2 (r + 1)
    rw [End.mul_apply, ih, map_smul, he, LinearMap.add_apply, End.mul_apply, he, map_smul,
      if_pos rfl, LinearMap.smul_apply, hqq, zero_add, phiPlus, act_apply hm, hval,
      ← sub_eq_iff_eq_add, smul_smul, smul_smul] at h
    have h5 : (c j * (q : ℂ) ^ (2 * (j - 1))) • v (j - 1 + 1) =
        (c j * (q : ℂ) ^ (2 * (j : ℤ) - 2)) • v j := by
      rcases j with _ | j
      · simp [c]
      · rw [show 2 * ((j + 1 : ℕ) : ℤ) - 2 = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        rfl
    refine smul_right_injective V (pow_ne_zero (2 * j) hq0) (h.symm.trans ?_)
    rw [h5, ← sub_smul]
    change _ = _ • _ • v j
    rw [smul_smul]
    congr 1
    dsimp only [c]
    have hj := sub_inv_mul_qInt q (j : ℤ)
    have hj' := sub_inv_mul_qInt q ((j + 1 : ℕ) : ℤ)
    rcases eq_or_ne r 0 with rfl | hr
    · have hX : PowerSeries.coeff 1 (1 - PowerSeries.C (a : ℂ) * PowerSeries.X) = -(a : ℂ) := by
        simp [PowerSeries.coeff_one]
      have h6 : (q : ℂ) ^ (1 - (j : ℤ)) = q / (q : ℂ) ^ j := by
        rw [zpow_sub₀ hq0, zpow_one, zpow_natCast]
      have h7 : (q : ℂ) ^ (2 * (j : ℤ) - 2) = ((q : ℂ) ^ j) ^ 2 / (q : ℂ) ^ 2 := by
        rw [zpow_sub₀ hq0, mul_comm, zpow_mul, zpow_natCast]
        norm_cast
      have h8 : (q : ℂ) ^ (1 - ((j + 1 : ℕ) : ℤ)) = ((q : ℂ) ^ j)⁻¹ := by
        rw [show 1 - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val] at hj hj'
      have hj0 := pow_ne_zero j hq0
      simp only [if_true, zero_add]
      rw [hX, h6, h7, h8, eq_div_of_mul_eq hd ((mul_comm _ _).trans hj),
        eq_div_of_mul_eq hd ((mul_comm _ _).trans hj'), Units.val_inv_eq_inv_val,
        pow_succ (q : ℂ) j, mul_comm 2 j, pow_mul]
      generalize (q : ℂ) ^ j = X at *
      generalize hD : (q : ℂ) - (q : ℂ)⁻¹ = D at *
      field_simp
      rw [← hD]
      field_simp
      ring
    · have hX : PowerSeries.coeff (r + 1) (1 - PowerSeries.C (a : ℂ) * PowerSeries.X) = 0 := by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_C, hr]
      simp [hX, hr]

end FurtherNotions.GradedDual
