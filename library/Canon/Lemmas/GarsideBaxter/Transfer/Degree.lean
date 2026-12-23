/-
The degrees of Baxter's polynomials.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterLimit
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.RationalTrace
import Canon.Lemmas.GarsideBaxter.Transfer.Spectrum

/-!
# The degree of `Q_i` is the height

At a generic point of the torus the substituted q-character of `V`, divided by the substitution of
the top monomial of `V`, tends to `∑_y dim V_y u^y q^{-(y, z) - 2 (y, δ) + 2 (y - y₀, ω)}` for
`δ = ∑ deg Q_i α_i`; when that substitution is the series of the pair of tops, this is also the
value at infinity of the transfer matrix, so `δ` pairs with the weights of `V` as `ω - z` does.

## Main declarations

* `GarsideBaxter.Transfer.spectrumLimit`, `hasLimit_spectrumSeries_div`.
* `GarsideBaxter.Transfer.weightPairing_natDegree_eq`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat Matrix

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The limit at infinity of a substituted q-character over that of the top monomial, as a Laurent
polynomial in `u`; `δ` holds the degrees of the polynomials. -/
noncomputable def spectrumLimit (hq : ¬ IsOfFinOrder q) (h : ℂ) (V : TypeOneModule C q)
    (y₀ ω z δ : I → ℤ) : TorusAlgebra I :=
  ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
    AddMonoidAlgebra.single y (Complex.exp (-h * (weightPairing C y z : ℂ)) *
      Complex.exp (-(2 * h) * (weightPairing C y (C.toWeight δ) : ℂ)) *
      Complex.exp (2 * h * ((weightPairing C y ω : ℂ) - (weightPairing C y₀ ω : ℂ))) *
      finrank ℂ (QuantumAffine.weightSpace C q V y))

/-- **The substituted q-character at infinity.** -/
theorem hasLimit_spectrumSeries_div (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    {V : TypeOneModule C q} {mV : I × ℂˣ →₀ ℤ}
    (hmV : HasTopMonomial C q (qCharacter C q V) mV) (top : I × ℂˣ →₀ ℤ) {ω z : I → ℤ}
    (hω : monomialWeight top = ω) {ht : I → ℕ}
    (hht : ∀ j, ω j - z j = ∑ i, C.cartan j i * (ht i : ℤ)) {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (t : I → Ωˣ) {Q : I → Polynomial Ω} (hQ : ∀ i, Q i ≠ 0) :
    HasLimit (spectrumSeries C q h ω top ht (fun i => (t i : Ω)) Q V /
        HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map (algebraMap ℂ Ω)
          (monomialRatio C q (baxterSeries C q top) (constantCoeff_baxterSeries C q top) mV :
            PowerSeries ℂ)))
      (torusEval t (spectrumLimit hq h V (monomialWeight mV) ω z
        fun i => ((Q i).natDegree : ℤ))) := by
  classical
  set A := algebraMap ℂ Ω
  set ι := HahnSeries.ofPowerSeries ℤ Ω
  set δ : I → ℤ := fun i => ((Q i).natDegree : ℤ)
  set R := fun M : I × ℂˣ →₀ ℤ =>
    monomialRatio C q (baxterSeries C q top) (constantCoeff_baxterSeries C q top) M
  set G : LaurentSeries Ω := ι (PowerSeries.map A (R mV : PowerSeries ℂ))
  have hG : G ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2
    ((Units.map (PowerSeries.map A).toMonoidHom (R mV)).ne_zero)
  set g : (I → ℤ) → ℂ := fun y => Complex.exp (-h * (weightPairing C y z : ℂ)) *
    Complex.exp (-(2 * h) * (weightPairing C y (C.toWeight δ) : ℂ)) *
    Complex.exp (2 * h * ((weightPairing C y ω : ℂ) - (weightPairing C (monomialWeight mV) ω : ℂ)))
  set S := (finite_setOf_weightSpace_ne_bot V hq).toFinset
  set χ := (qCharacter C q V).coeff
  -- the ratios of the Baxter series
  have hf : ∀ M : I × ℂˣ →₀ ℤ, (M.prod fun x e =>
      (ι (PowerSeries.rescale (A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
          (PowerSeries.map A (baxterSeries C q top x.1))) /
        ι (PowerSeries.rescale (A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1))
          (PowerSeries.map A (baxterSeries C q top x.1)))) ^ e) =
      ι (PowerSeries.map A (R M : PowerSeries ℂ)) := by
    intro M
    change _ = ((Units.map (ι.comp (PowerSeries.map A)).toMonoidHom (R M) :
      (LaurentSeries Ω)ˣ) : LaurentSeries Ω)
    simp only [R, monomialRatio, map_finsuppProd, map_zpow]
    simp only [Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    refine Finset.prod_congr rfl fun x _ => congrArg (· ^ M x) ?_
    have h1 := ofPowerSeries_ratioUnit (1 : Ωˣ) (A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
      (A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (PowerSeries.map A (baxterSeries C q top x.1))
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_baxterSeries, map_one])
    simp only [Units.val_one, map_one, one_mul] at h1
    rw [← h1]
    have h2 := map_ratioUnit A (1 : ℂˣ) (algebraMap ℂ ℂ ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
      (algebraMap ℂ ℂ ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (baxterSeries C q top x.1)
      (constantCoeff_baxterSeries C q top x.1)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_baxterSeries, map_one])
    rw [map_one] at h2
    exact congrArg ι (congrArg Units.val h2.symm)
  -- the limit of one monomial
  have hterm : ∀ M ∈ χ.support, HasLimit ((M.prod fun x e =>
      (ι (PowerSeries.C (A (((q : ℂ) ^ C.d x.1) ^ ht x.1 *
          Complex.exp (-h * (weightPairing C (Pi.single x.1 1) ω : ℂ))) * (t x.1 : Ω))) *
        ι (PowerSeries.rescale (A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
          ((Q x.1 : PowerSeries Ω) * PowerSeries.map A (baxterSeries C q top x.1))) /
        ι (PowerSeries.rescale (A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1))
          ((Q x.1 : PowerSeries Ω) * PowerSeries.map A (baxterSeries C q top x.1)))) ^ e) / G)
      (((∏ i, t i ^ monomialWeight M i : Ωˣ) : Ω) * A (g (monomialWeight M))) := by
    intro M hM
    obtain ⟨y, hy, hMy⟩ := hmV.2 M (Finsupp.mem_support_iff.1 hM)
    have hsplit : ∀ x : I × ℂˣ, ι (PowerSeries.C (A (((q : ℂ) ^ C.d x.1) ^ ht x.1 *
          Complex.exp (-h * (weightPairing C (Pi.single x.1 1) ω : ℂ))) * (t x.1 : Ω))) *
        ι (PowerSeries.rescale (A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
          ((Q x.1 : PowerSeries Ω) * PowerSeries.map A (baxterSeries C q top x.1))) /
        ι (PowerSeries.rescale (A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1))
          ((Q x.1 : PowerSeries Ω) * PowerSeries.map A (baxterSeries C q top x.1))) =
      polyLaurent (Polynomial.C (A (Complex.exp (-h * (weightPairing C (Pi.single x.1 1) z : ℂ))) *
          (t x.1 : Ω))) *
        (ι (PowerSeries.rescale (A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (Q x.1 : PowerSeries Ω)) /
          ι (PowerSeries.rescale (A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (Q x.1 : PowerSeries Ω))) *
        (ι (PowerSeries.rescale (A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
            (PowerSeries.map A (baxterSeries C q top x.1))) /
          ι (PowerSeries.rescale (A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1))
            (PowerSeries.map A (baxterSeries C q top x.1)))) := fun x => by
      rw [exp_weightPairing_single_eq hC hh hht]
      simp only [ι, polyLaurent, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, map_mul]
      ring
    simp only [hsplit, mul_zpow, Finsupp.prod_mul]
    rw [hf, mul_div_assoc]
    have hab : ∀ x : I × ℂˣ, A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹) /
        A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1) = A (Complex.exp (-(2 * h) * (C.d x.1 : ℂ))) := by
      intro x
      rw [← map_div₀]
      congr 1
      rw [show -(2 * h) * (C.d x.1 : ℂ) = -((C.d x.1 : ℕ) * h + (C.d x.1 : ℕ) * h) by ring,
        Complex.exp_neg, Complex.exp_add, Complex.exp_nat_mul, hh]
      field_simp
    have hr : ∀ x : I × ℂˣ, HasLimit
        (ι (PowerSeries.rescale (A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (Q x.1 : PowerSeries Ω)) /
          ι (PowerSeries.rescale (A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (Q x.1 : PowerSeries Ω)))
        (A (Complex.exp (-(2 * h) * (weightPairing C (Pi.single x.1 1) (C.toWeight δ) : ℂ)))) := by
      intro x
      have hl := hasLimit_ratio (hQ x.1) (a := A ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
        (b := A ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1))
        ((map_ne_zero A).2 (mul_ne_zero x.2.ne_zero (inv_ne_zero (pow_ne_zero _ q.ne_zero))))
        ((map_ne_zero A).2 (mul_ne_zero x.2.ne_zero (pow_ne_zero _ q.ne_zero)))
      convert hl using 1
      rw [hab, ← map_pow, ← Complex.exp_nat_mul, weightPairing_toWeight_right hC,
        Finset.sum_eq_single x.1 (fun j _ hj => by simp [hj]) (by simp)]
      congr 2
      simp [δ]
      ring
    have hpow : ∀ {φ : LaurentSeries Ω} {L : Ω}, HasLimit φ L → L ≠ 0 → ∀ e : ℤ,
        HasLimit (φ ^ e) (L ^ e) := fun hl hne e => hl.zpow hne e
    have hlim := ((HasLimit.prod M.support fun x _ => hpow (HasLimit.const
        (A (Complex.exp (-h * (weightPairing C (Pi.single x.1 1) z : ℂ))) * (t x.1 : Ω)))
        (mul_ne_zero ((map_ne_zero A).2 (Complex.exp_ne_zero _)) (t x.1).ne_zero) (M x)).mul
      (HasLimit.prod M.support fun x _ => hpow (hr x)
        ((map_ne_zero A).2 (Complex.exp_ne_zero _)) (M x))).mul
      (HasLimit.map A (hasLimit_monomialRatio_lowerCone hC hind hgcd hq hh top hy))
    have hratio : ι (PowerSeries.map A (R M : PowerSeries ℂ)) / G =
        ι (PowerSeries.map A (R y : PowerSeries ℂ)) := by
      rw [div_eq_iff hG]
      simp only [G, R, ← map_mul, ← Units.val_mul, ← monomialRatio_add, hMy, add_comm y mV]
    rw [hratio]
    convert hlim using 1
    · simp only [ι, R, Finsupp.prod]
    rw [hω, prod_zpow_monomialWeight]
    simp only [g, map_mul, exp_weightPairing_monomialWeight]
    rw [show (monomialWeight M : I → ℤ) = monomialWeight mV + monomialWeight y by
        rw [hMy, map_add],
      weightPairing_add_left, Rat.cast_add, add_sub_cancel_left]
    simp only [Finsupp.prod, map_prod, map_zpow₀, mul_zpow, Finset.prod_mul_distrib]
    ring
  have hsum := HasLimit.sum χ.support fun M hM =>
    (HasLimit.const ((χ M : Ω))).mul (hterm M hM)
  convert hsum using 1
  · rw [spectrumSeries, Finsupp.sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [mul_div_assoc, map_intCast, map_intCast]
  · rw [spectrumLimit, map_sum]
    refine (Finset.sum_congr rfl fun y _ => ?_).trans (Finset.sum_fiberwise_of_maps_to
      (g := monomialWeight) (fun M hM => (Set.Finite.mem_toFinset _).2
        (weightSpace_ne_bot_of_coeff_ne_zero hC hq V (Finsupp.mem_support_iff.1 hM))) _)
    rw [torusEval_single, Algebra.smul_def, map_mul, map_natCast,
      ← Int.cast_natCast (finrank ℂ (QuantumAffine.weightSpace C q V y)),
      finrank_weightSpace_eq_sum hC hq V y, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [(Finset.mem_filter.1 hM).2]
    ring

variable {V W : TypeOneModule C q} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- **The degrees pair with the weights of `V` as the height does.** When the modes act on the
pair of tops by the substitution of the top monomial of `V`, the degrees of the polynomials of an
eigenvalue of weight `ω - ∑ ht_i α_i`, given through the q-character, and the `ht_i` pair alike
with every weight of `V`. -/
theorem weightPairing_natDegree_eq (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {mV top : I × ℂˣ →₀ ℤ}
    (hmV : HasTopMonomial C q (qCharacter C q V) mV) {y₀ ω : I → ℤ}
    (hy₀ : monomialWeight mV = y₀) (hω : monomialWeight top = ω) {v : V} {w : W}
    (hv : QuantumAffine.weightSpace C q V y₀ = ℂ ∙ v)
    (hw : QuantumAffine.weightSpace C q W ω = ℂ ∙ w) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hline : ∀ γ : I → ℤ, QuantumAffine.weightSpace C q V (y₀ + C.toWeight γ) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (ω - C.toWeight γ) ≠ ⊥ → γ = 0) {s : ℂ}
    (hspan : Submodule.span ℂ (Set.range fun l : List (Option I) =>
      (l.map (nodeAt V W e₀ s)).prod (Baxter.toRestrict V v ⊗ₜ w)) = ⊤)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] {t : I → Ωˣ} (ht' : Function.Injective (torusEval t))
    (hFtop : ∀ m, thetaMode (Borel.restrict C q V) W Θ m (Baxter.toRestrict V v ⊗ₜ w) =
      PowerSeries.coeff m (monomialRatio C q (baxterSeries C q top)
        (constantCoeff_baxterSeries C q top) mV : PowerSeries ℂ) •
          (Baxter.toRestrict V v ⊗ₜ w))
    {z : I → ℤ} {ht : I → ℕ} (hht : ∀ j, ω j - z j = ∑ i, C.cartan j i * (ht i : ℤ))
    {n : Type} [Fintype n] [DecidableEq n] (bz : Basis n ℂ (QuantumAffine.weightSpace C q W z))
    {μ : ℕ → Ω} {u : n → Ω} (hu : u ≠ 0)
    (hμ : ∀ m, ((coefficientMatrix Θ h W hq bz V m).map (torusEval t)) *ᵥ u = μ m • u)
    {Q : I → Polynomial Ω} (hQ : ∀ i, Q i ≠ 0)
    (hspec : HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk μ) =
      spectrumSeries C q h ω top ht (fun i => (t i : Ω)) Q V)
    {y : I → ℤ} (hy : QuantumAffine.weightSpace C q V y ≠ ⊥) :
    ∑ i, (C.d i : ℤ) * ((ht i : ℤ) - (Q i).natDegree) * y i = 0 := by
  classical
  have hL := hasLimit_eigen hC hq hh hΘ hv hw hv0 hw0 hline hspan hFtop bz t hu hμ
  have hR := hasLimit_spectrumSeries_div hC hind hgcd hq hh hmV top hω hht t hQ
  rw [← hspec, hy₀] at hR
  have hEq := hR.unique hL
  have hcoef : ∀ (g : (I → ℤ) → ℂ) (x : I → ℤ),
      x ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset →
      (∑ x' ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
        AddMonoidAlgebra.single x' (g x') : TorusAlgebra I).coeff x = g x := fun g x hx => by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single x
      (fun x' _ hne => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm])
      (fun h' => absurd hx h'), AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hcoeff := congrArg (fun a : TorusAlgebra I => a.coeff y) (ht' hEq)
  have hyS : y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset :=
    (Set.Finite.mem_toFinset _).2 hy
  simp only [infinityValue, spectrumLimit, hcoef _ y hyS] at hcoeff
  have hdim : ((finrank ℂ (QuantumAffine.weightSpace C q V y) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h0 => hy (Submodule.finrank_eq_zero.1 h0)
  rw [← mul_assoc] at hcoeff
  have hexp := mul_right_cancel₀ hdim hcoeff
  have hzω : ω = z + C.toWeight fun i => (ht i : ℤ) := funext fun j => by
    rw [Pi.add_apply, C.toWeight_apply]
    simp only [mul_comm _ (C.cartan j _)]
    rw [← hht]
    ring
  set m : ℤ := ∑ i, (C.d i : ℤ) * ((ht i : ℤ) - (Q i).natDegree) * y i
  have hy₁ : weightPairing C y ω = weightPairing C y z +
      ((∑ i, (C.d i : ℤ) * (ht i : ℤ) * y i : ℤ) : ℚ) := by
    rw [hzω, weightPairing_add_right, weightPairing_toWeight_right hC]
  have hone : ((q ^ (2 * m) : ℂˣ) : ℂ) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      weightPairing_toWeight_right hC y, hy₁] at hexp
    rw [Units.val_zpow_eq_zpow_val, ← hh, ← Complex.exp_int_mul]
    have h1 := congrArg (fun a => a / Complex.exp ((2 : ℕ) * (-h * (weightPairing C y₀ ω : ℂ)) +
      h * (weightPairing C y z : ℂ))) hexp
    simp only [← Complex.exp_sub, sub_self, Complex.exp_zero] at h1
    have hm : m = ∑ i, (C.d i : ℤ) * (ht i : ℤ) * y i -
        ∑ i, (C.d i : ℤ) * ((Q i).natDegree : ℤ) * y i := by
      simp only [m, mul_sub, sub_mul, Finset.sum_sub_distrib]
    refine Eq.trans ?_ h1
    rw [hm]
    congr 1
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Rat.cast_add, Rat.cast_intCast]
    push_cast
    ring
  have h2m : 2 * m = 0 := injective_zpow_iff_not_isOfFinOrder.2 hq
    (show q ^ (2 * m) = q ^ (0 : ℤ) by rw [zpow_zero]; exact Units.ext hone)
  omega

end GarsideBaxter.Transfer
