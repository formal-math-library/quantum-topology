/-
The category of modules and series of linear maps is complete.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Transfer
import Canon.Lemmas.Quantization.SeriesModuleLinear

/-!
# Completeness of the category of modules and series of linear maps

The category `FormalHom.SeriesModule k` is linear over the polynomials, the variable acting as `ħ`,
and its spaces of morphisms are torsion-free and complete for the powers of the variable.

## Main results

* `FurtherTheorems.EtingofKazhdan.homComplete_seriesModule`: completeness.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule)
open scoped Polynomial

namespace FurtherTheorems.EtingofKazhdan

variable {k₀ : Type*} [CommRing k₀] {k : Type u} [CommRing k] [Algebra k₀ k]

variable (k₀ k) in
/-- Polynomials as power series with coefficients in an algebra. -/
def polynomialToSeries : k₀[X] →+* PowerSeries k :=
  (PowerSeries.map (algebraMap k₀ k)).comp Polynomial.coeToPowerSeries.ringHom

/-- The variable is mapped to the variable. -/
@[simp]
theorem polynomialToSeries_X : polynomialToSeries k₀ k Polynomial.X = PowerSeries.X := by
  simp [polynomialToSeries]

instance seriesModuleLinear : Linear k₀[X] (SeriesModule.{u, w} k) where
  homModule Y Z := Module.compHom (Y ⟶ Z) (polynomialToSeries k₀ k)
  smul_comp _ _ _ p f g := Linear.smul_comp _ _ _ (polynomialToSeries k₀ k p) f g
  comp_smul _ _ _ f p g := Linear.comp_smul _ _ _ f (polynomialToSeries k₀ k p) g

/-- A polynomial acts as a power series. -/
theorem polynomial_smul {Y Z : SeriesModule.{u, w} k} (p : k₀[X]) (f : Y ⟶ Z) :
    p • f = polynomialToSeries k₀ k p • f :=
  rfl

instance : MonoidalLinear k₀[X] (SeriesModule.{u, w} k) where
  whiskerLeft_smul Y _ _ p f :=
    MonoidalLinear.whiskerLeft_smul Y (polynomialToSeries k₀ k p) f
  smul_whiskerRight p _ _ f Y :=
    MonoidalLinear.smul_whiskerRight (polynomialToSeries k₀ k p) f Y

/-- The coefficients of a multiple by a power of the variable. -/
theorem series_X_pow_smul {Y Z : SeriesModule.{u, w} k} (n m : ℕ) (f : Y ⟶ Z) :
    ((Polynomial.X : k₀[X]) ^ n • f).series m = if n ≤ m then f.series (m - n) else 0 := by
  rw [polynomial_smul, map_pow, polynomialToSeries_X, SeriesModule.series_smul_apply]
  simp only [PowerSeries.coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single (n, m - n) _ fun h' =>
      absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' h)) h', if_pos rfl]
    intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    exact if_neg fun h' => hne (Prod.ext h' (by omega))
  · refine Finset.sum_eq_zero fun p hp => if_neg fun h' => ?_
    rw [Finset.mem_antidiagonal] at hp
    omega

/-- The variable is not a zero divisor on series. -/
theorem eq_zero_of_polynomial_X_smul {Y Z : SeriesModule.{u, w} k} {f : Y ⟶ Z}
    (hf : (Polynomial.X : k₀[X]) • f = 0) : f = 0 := by
  refine SeriesModule.hom_ext (funext fun n => ?_)
  have h := series_X_pow_smul (k₀ := k₀) 1 (n + 1) f
  rw [pow_one, hf, if_pos (Nat.le_add_left 1 n)] at h
  exact h.symm

/-- The coefficients of a sum of series. -/
theorem series_sum {Y Z : SeriesModule.{u, w} k} (s : Finset ℕ) (f : ℕ → (Y ⟶ Z)) (m : ℕ) :
    (∑ i ∈ s, f i).series m = ∑ i ∈ s, (f i).series m := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, SeriesModule.series_add, Pi.add_apply, ih]

variable (k₀ k) in
/-- The spaces of series are complete for the powers of the variable. -/
theorem homComplete_seriesModule :
    HomComplete (Polynomial.X : k₀[X]) (SeriesModule.{u, w} k) where
  eq_zero {Y Z f} hf := SeriesModule.hom_ext <| funext fun n => by
    obtain ⟨g, rfl⟩ := hf (n + 1)
    rw [series_X_pow_smul, if_neg (by omega)]
    rfl
  exists_sum {Y Z} f := by
    refine ⟨⟨fun m => ∑ i ∈ Finset.range (m + 1), (f i).series (m - i)⟩, fun n => ?_⟩
    refine ⟨⟨fun m => ∑ i ∈ Finset.range (m + 1), (f (i + n)).series (m - i)⟩, ?_⟩
    refine SeriesModule.hom_ext (funext fun m => ?_)
    rw [SeriesModule.series_add, Pi.add_apply, series_sum, series_X_pow_smul]
    simp only [series_X_pow_smul]
    split_ifs with h
    · rw [Finset.sum_congr rfl fun i hi => if_pos (by have := Finset.mem_range.1 hi; omega)]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_assoc, Finset.sum_range_add, Nat.add_sub_cancel_left]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by
        rw [add_comm n i, Nat.add_comm n m, Nat.add_sub_add_right])
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 h)
      rw [add_zero, Nat.succ_eq_add_one, Finset.sum_range_add _ (m + 1) d,
        Finset.sum_eq_zero (s := Finset.range d), add_zero]
      · exact Finset.sum_congr rfl fun i hi =>
          (if_pos (by have := Finset.mem_range.1 hi; omega)).symm
      · exact fun i _ => if_neg (by omega)

end FurtherTheorems.EtingofKazhdan
