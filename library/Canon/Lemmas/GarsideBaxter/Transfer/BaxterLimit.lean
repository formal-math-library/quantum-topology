/-
The ratios of the Baxter series at infinity.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterSeries
import Canon.Lemmas.GarsideBaxter.Transfer.CartanFactor
import Canon.Lemmas.GarsideBaxter.Transfer.LimitAtInfinity
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Cone
import Canon.Lemmas.QuantumAffine.ScreeningDominant

/-!
# The substitution of the Baxter series at infinity

For `g = f` the monomial `A_{l,a}` becomes a product of quotients of linear series, so a monomial
of the lower cone becomes a rational function with the value `q^{2 (wt, ω)}` at infinity, `ω` the
weight of `top`.

## Main declarations

* `GarsideBaxter.Transfer.hasLimit_monomialRatio_lowerCone`.
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- A quotient of two linear units tends to the quotient of their slopes. -/
theorem hasLimit_linearUnit_div (a b : ℂˣ) :
    HasLimit (HahnSeries.ofPowerSeries ℤ ℂ
      ((linearUnit a / linearUnit b : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) ((a : ℂ) / b) := by
  have hQ : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := fun h => by
    simpa using congrArg (Polynomial.eval 0) h
  have hdeg : (1 - Polynomial.X : Polynomial ℂ).natDegree = 1 := by
    rw [← neg_sub, Polynomial.natDegree_neg, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C]
  have h := hasLimit_ratio hQ a.ne_zero b.ne_zero
  rw [hdeg, pow_one] at h
  have hlin : ∀ c : ℂˣ, rescale (c : ℂ) ((1 - Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) =
      (linearUnit c : PowerSeries ℂ) := fun c => by
    simp [rescale_X]
  rw [hlin, hlin] at h
  convert h using 1
  rw [eq_div_iff ((map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 (linearUnit b).ne_zero),
    ← map_mul, ← Units.val_mul, div_mul_cancel]

omit [Fintype I] [DecidableEq I] in
/-- A power of a series with a nonzero limit, as a unit. -/
theorem hasLimit_val_zpow {U : (PowerSeries ℂ)ˣ} {L : ℂ}
    (h : HasLimit (HahnSeries.ofPowerSeries ℤ ℂ (U : PowerSeries ℂ)) L) (hL : L ≠ 0) (e : ℤ) :
    HasLimit (HahnSeries.ofPowerSeries ℤ ℂ ((U ^ e : (PowerSeries ℂ)ˣ) : PowerSeries ℂ))
      (L ^ e) := by
  have h' := h.zpow hL e
  change HasLimit ((Units.map (HahnSeries.ofPowerSeries ℤ ℂ).toMonoidHom U :
    LaurentSeries ℂ) ^ e) _ at h'
  rwa [← Units.val_zpow_eq_zpow_val, ← map_zpow] at h'

omit [Fintype I] [DecidableEq I] in
/-- The substitution is a homomorphism. -/
theorem monomialRatio_add {S : Type*} [CommRing S] [Algebra ℂ S] (g : I → PowerSeries S)
    (hg : ∀ i, constantCoeff (g i) = 1) (x y : I × ℂˣ →₀ ℤ) :
    monomialRatio C q g hg (x + y) = monomialRatio C q g hg x * monomialRatio C q g hg y :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun _ a b => zpow_add _ a b

/-- **The value at infinity on the lower cone.** -/
theorem hasLimit_monomialRatio_lowerCone (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    (top : I × ℂˣ →₀ ℤ) {y : I × ℂˣ →₀ ℤ} (hy : y ∈ lowerCone C q) :
    HasLimit (HahnSeries.ofPowerSeries ℤ ℂ (monomialRatio C q (baxterSeries C q top)
        (constantCoeff_baxterSeries C q top) y : PowerSeries ℂ))
      (Complex.exp (2 * h * (weightPairing C (monomialWeight y) (monomialWeight top) : ℂ))) := by
  induction hy using AddSubmonoid.closure_induction with
  | zero =>
    have h0 := weightPairing_add_left (C := C) 0 0 (monomialWeight top)
    rw [add_zero, left_eq_add] at h0
    simpa [monomialRatio, h0] using HasLimit.one (F := ℂ)
  | add x y _ _ hx hy =>
    rw [monomialRatio_add, Units.val_mul, map_mul, map_add, weightPairing_add_left, Rat.cast_add,
      mul_add, Complex.exp_add]
    exact hx.mul hy
  | mem x hx =>
    obtain ⟨⟨l, a⟩, rfl⟩ := hx
    have hneg : monomialRatio C q (baxterSeries C q top) (constantCoeff_baxterSeries C q top)
        (-aExponent C q l a) = (monomialRatio C q (baxterSeries C q top)
          (constantCoeff_baxterSeries C q top) (aExponent C q l a))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← monomialRatio_add, neg_add_cancel]
      exact Finsupp.prod_zero_index
    rw [hneg, monomialRatio_baxterSeries_aExponent hC hind hgcd hq]
    set f : I × ℂˣ → (PowerSeries ℂ)ˣ := fun x => if x.1 = l then
      linearUnit (a * q ^ C.d l * x.2⁻¹) / linearUnit (a * (q ^ C.d l)⁻¹ * x.2⁻¹) else 1
    set L : I × ℂˣ → ℂ := fun x => if x.1 = l then ((q : ℂ) ^ C.d l) ^ (2 : ℕ) else 1
    have hL0 : ∀ x, L x ≠ 0 := fun x => by
      simp only [L]
      split_ifs
      · exact pow_ne_zero _ (pow_ne_zero _ q.ne_zero)
      · exact one_ne_zero
    have hf : ∀ x, HasLimit (HahnSeries.ofPowerSeries ℤ ℂ (f x : PowerSeries ℂ)) (L x) := by
      intro x
      simp only [f, L]
      split_ifs
      · have hab : ((a * q ^ C.d l * x.2⁻¹ : ℂˣ) : ℂ) /
            ((a * (q ^ C.d l)⁻¹ * x.2⁻¹ : ℂˣ) : ℂ) = ((q : ℂ) ^ C.d l) ^ (2 : ℕ) := by
          push_cast
          field_simp
        exact hab ▸ hasLimit_linearUnit_div (a * q ^ C.d l * x.2⁻¹) (a * (q ^ C.d l)⁻¹ * x.2⁻¹)
      · simpa using HasLimit.one (F := ℂ)
    have hprod := HasLimit.prod top.support fun x _ => hasLimit_val_zpow (hf x) (hL0 x) (top x)
    rw [← map_prod, ← Units.coe_prod] at hprod
    have hinv := hasLimit_val_zpow hprod
      (Finset.prod_ne_zero_iff.2 fun x _ => zpow_ne_zero _ (hL0 x)) (-1)
    rw [zpow_neg_one, zpow_neg_one] at hinv
    convert hinv using 1
    · rfl
    have hsum : (∏ x ∈ top.support, L x ^ top x) =
        ((q : ℂ) ^ C.d l) ^ (2 * monomialWeight top l) := by
      have hw : monomialWeight top l = ∑ x ∈ top.support, if x.1 = l then top x else 0 := by
        conv_lhs => rw [← top.sum_single, Finsupp.sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [monomialWeight_single, Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      rw [hw, Finset.mul_sum]
      induction top.support using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ (pow_ne_zero _ q.ne_zero), ih]
        congr 1
        simp only [L]
        split_ifs <;> simp [zpow_mul]
    have hroot : (fun j => C.cartan j l) = C.toWeight (Pi.single l 1) := funext fun j => by
      simp [C.toWeight_apply, Pi.single_apply]
    rw [hsum, map_neg, monomialWeight_aExponent, hroot]
    set ν := monomialWeight top
    have hw : weightPairing C (-C.toWeight (Pi.single l 1)) ν =
        ((-((C.d l : ℤ) * ν l) : ℤ) : ℚ) := by
      rw [← C.toWeight_neg, weightPairing_toWeight hC]
      congr 1
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [hw, ← hh, ← zpow_natCast, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_neg]
    congr 1
    push_cast
    ring

end GarsideBaxter.Transfer
