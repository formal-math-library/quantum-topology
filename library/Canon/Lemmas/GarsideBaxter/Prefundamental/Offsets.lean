import Canon.Lemmas.GarsideBaxter.Prefundamental.StableMonomials
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Translation
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The offsets of the factors `A⁻¹` from the right end of a string

Translating the points rescales the series of a monomial.  Hence a monomial is determined by its
series up to constants, and the factors `A⁻¹` in the monomials of given depth of all
Kirillov–Reshetikhin modules of a node lie at finitely many offsets from the right end of the
string, for all lengths and all ends.

## Main statements

* `GarsideBaxter.monomialSeries_translatePoints`.
* `GarsideBaxter.aProduct_eq_of_monomialSeries_eq_C_mul`.
* `GarsideBaxter.exists_finset_offsets`.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne

namespace GarsideBaxter

variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
/-- Rescaling fixes the constant series. -/
theorem rescale_C (t c : ℂ) : PowerSeries.rescale t (PowerSeries.C c) = PowerSeries.C c := by
  ext (_ | n) <;> simp

/-- Translating the points by `t` rescales the series of a monomial by `t`. -/
theorem monomialSeries_translatePoints (r : I → ℂˣ) (j : I) (t : ℂˣ) (m : I × ℂˣ →₀ ℤ) :
    (monomialSeries r j (translatePoints t m)).toMul =
      Units.map (PowerSeries.rescale (t : ℂ)).toMonoidHom (monomialSeries r j m).toMul := by
  have hlin : ∀ a : ℂˣ, Units.map (PowerSeries.rescale (t : ℂ)).toMonoidHom (linearUnit a) =
      linearUnit (a * t) := fun a => Units.ext <| by
    simp [PowerSeries.rescale_X, rescale_C, mul_assoc]
  have hC : ∀ a : ℂˣ, Units.map (PowerSeries.rescale (t : ℂ)).toMonoidHom (constUnit a) =
      constUnit a := fun a => Units.ext <| by simp [rescale_C]
  suffices h : (monomialSeries r j).comp (translatePoints t) =
      (Units.map (PowerSeries.rescale (t : ℂ)).toMonoidHom).toAdditive.comp (monomialSeries r j) by
    exact congrArg Additive.toMul (DFunLike.congr_fun h m)
  refine Finsupp.addHom_ext fun x n => ?_
  rw [AddMonoidHom.comp_apply, translatePoints_single, monomialSeries_single,
    AddMonoidHom.comp_apply, monomialSeries_single, map_zsmul]
  congr 1
  simp only
  split_ifs with hx
  · change _ = Additive.ofMul (Units.map (PowerSeries.rescale (t : ℂ)).toMonoidHom
      (variableSeries (r x.1) x.2))
    simp only [variableSeries, map_mul, map_inv, hlin, hC, mul_right_comm x.2 t]
  · exact (map_zero _).symm

/-- An exponent vector whose series are constants is zero. -/
theorem eq_zero_of_monomialSeries_eq_C {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {r : I → ℂˣ}
    (hr : ∀ i, ¬ IsOfFinOrder (r i)) {m : I × ℂˣ →₀ ℤ}
    (h : ∀ j, ∃ c : ℂ, ((monomialSeries r j m).toMul : (PowerSeries ℂ)ˣ).1 = PowerSeries.C c) :
    m = 0 := by
  have hinv : translatePoints q m = m := monomialSeries_injective hr fun j => by
    obtain ⟨c, hc⟩ := h j
    refine Additive.toMul.injective (Units.ext ?_)
    rw [monomialSeries_translatePoints]
    simp [hc, rescale_C]
  ext ⟨j, a⟩
  exact DFunLike.congr_fun (finsupp_eq_zero_of_periodic hq (f := m.curry j) fun b => by
    rw [Finsupp.curry_apply, Finsupp.curry_apply, ← translatePoints_apply q m (j, b), hinv]) a

variable [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- Products of factors `A` with the same series up to constants are equal. -/
theorem aProduct_eq_of_monomialSeries_eq_C_mul (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {β β' : I × ℂˣ →₀ ℕ}
    (h : ∀ j, ∃ c : ℂ, ((monomialSeries (qPow C q) j (aProduct C q β)).toMul :
        (PowerSeries ℂ)ˣ).1 = PowerSeries.C c *
      ((monomialSeries (qPow C q) j (aProduct C q β')).toMul : (PowerSeries ℂ)ˣ).1) :
    β = β' := by
  refine aProduct_injective hC hq (sub_eq_zero.mp
    (eq_zero_of_monomialSeries_eq_C (r := qPow C q) hq
      (fun i hf => hq (hf.of_pow (C.d_pos i).ne')) fun j => ?_))
  obtain ⟨c, hc⟩ := h j
  exact ⟨c, by rw [map_sub, toMul_sub, div_eq_mul_inv, Units.val_mul, hc, mul_assoc, Units.mul_inv,
    mul_one]⟩

/-- The translate of a product of factors `A`. -/
theorem translatePoints_aProduct (t : ℂˣ) (β : I × ℂˣ →₀ ℕ) :
    translatePoints t (aProduct C q β) =
      aProduct C q (β.mapDomain fun x => (x.1, x.2 * t)) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [aProduct]
  | add f g hf hg => rw [aProduct_add, map_add, hf, hg, Finsupp.mapDomain_add, aProduct_add]
  | single x k =>
    simp [aProduct, translatePoints_aExponent]

omit [Fintype I] in
/-- Translation does not change weights. -/
theorem monomialWeight_translatePoints (t : ℂˣ) (m : I × ℂˣ →₀ ℤ) :
    monomialWeight (translatePoints t m) = monomialWeight m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x n => rw [translatePoints_single, monomialWeight_single, monomialWeight_single]

/-- For a node and a depth, finitely many systems of offsets from the right end of the string
give the monomials of that depth of the Kirillov–Reshetikhin modules of all lengths at all
points. -/
theorem exists_finset_offsets (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (i : I) (n : I → ℕ) :
    ∃ F : Finset (I × ℂˣ →₀ ℕ), ∀ (k : ℕ) (a : ℂˣ) (V : TypeOneModule C q),
      IsKirillovReshetikhin C q V i k a → ∀ m, (qCharacter C q V).coeff m ≠ 0 →
        (monomialWeight m + fun j => ∑ l, C.cartan j l * (n l : ℤ)) =
          monomialWeight (stringExponent (qPow C q i) i k a) →
        ∃ β ∈ F, m = stringExponent (qPow C q i) i k a -
          aProduct C q (β.mapDomain fun x => (x.1, x.2 * (a * qPow C q i ^ (2 * k)))) := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_kirillovReshetikhin hC hind hq i 1 n
  refine ⟨F, fun k a V hV m hm hwt => ?_⟩
  set r := qPow C q i
  set e := a * r ^ (2 * k)
  obtain ⟨W, hW⟩ := exists_typeOneModule_isKirillovReshetikhin (C := C) hC
    (fun p hp he => hp (injective_pow_iff_not_isOfFinOrder.mpr hq (he.trans (pow_zero q).symm)))
    i k (r ^ (2 * k))⁻¹
  have hstr : translatePoints e (stringExponent r i k (r ^ (2 * k))⁻¹) =
      stringExponent r i k a := by
    simp only [stringExponent, map_sum, translatePoints_single, e]
    exact Finset.sum_congr rfl fun u _ => by
      rw [mul_comm a (r ^ (2 * k)), mul_mul_mul_comm, inv_mul_cancel, one_mul, mul_comm a]
  have hchar : qCharacter C q V = translateRingHom e (qCharacter C q W) :=
    (isStringCharacter_qCharacter hC hq hW).translate_eq hC hq <| by
      convert isStringCharacter_qCharacter hC hq hV using 1
      simp [e, mul_comm]
  rw [hchar] at hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hm))
  obtain ⟨β, hβ, rfl⟩ := hF k (r ^ (2 * k))⁻¹ W hW (inv_mul_cancel _) u
    (Finsupp.mem_support_iff.mp hu) (by
      rwa [monomialWeight_translatePoints, ← hstr, monomialWeight_translatePoints] at hwt)
  exact ⟨β, hβ, by rw [map_sub, hstr, translatePoints_aProduct]⟩

end GarsideBaxter
