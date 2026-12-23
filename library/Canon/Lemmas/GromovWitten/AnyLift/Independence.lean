/-
The sum over the localisation graphs of the resolved conifold does not depend on the lift.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Constant
import Canon.Lemmas.GromovWitten.AnyLift.FlowAtCalabiYau
import Canon.Lemmas.GromovWitten.AnyLift.GraphSum
import Canon.Lemmas.GromovWitten.AnyLift.Induction
import Canon.Lemmas.GromovWitten.AnyLift.Specialisation
import Canon.Lemmas.GromovWitten.AnyLift.TaylorCoefficients

/-!
# Independence of the lift

The torus of the line acts on the resolved conifold with the weights `a` and `b` on the fibres of
the two summands of the normal bundle.  For `t = 1` and `b = β - 1 - a` the sum over the
localisation graphs is a polynomial in `a` and `β`.  At `β = 0` the torus preserves the volume
form.  The flow of the sums over covers shows that the coefficient of every positive power of `β`
vanishes at `a = ∞`, so it is zero.

## Main results

* `GromovWitten.AnyLift.conifoldSum_eq_conifoldSum`: **every lift gives the same sum.**
-/

noncomputable section

open Finset HahnSeries Homfly StatementNotions.GromovWitten

namespace GromovWitten.AnyLift

section Filtration

variable {E : Type*} [Field E] [Algebra ℚ E] {H : ℤ → AddSubgroup E} [SetLike.GradedMul H]
  (hH : Monotone H) {a : E}

variable (hq : ∀ q : ℚ, algebraMap ℚ E q ∈ H 0) (ha : a ∈ H 1)
  (has : ∀ s : ℚ, a + s ≠ 0 ∧ (a + s)⁻¹ ∈ H (-1))
  (hA : ∀ d k k', twoSidedSum a (-1 - a) d k k' ∈
    coeffsIn (H (k.sum + 2 * k.card + (k'.sum + 2 * k'.card))))
  (hF : ∀ d N k k', twoSidedFlow a (-1 - a) d N k k' ∈
    coeffsIn (H (k.sum + 2 * k.card + (k'.sum + 2 * k'.card) - 1)))
include hH hq ha has hA hF

/-- **The Taylor coefficients of the sums over covers** at the weights that preserve the volume
form. -/
theorem twoSidedSum_mem_taylorLE (j d : ℕ) (k k' : Multiset ℕ) :
    twoSidedSum (C a) (single 1 1 - 1 - C a) d k k' ∈
      coeffsIn (taylorLE H j (k.sum + 2 * k.card + (k'.sum + 2 * k'.card))) := by
  have ha' : TorusKnot.Specializes (C a) a :=
    ⟨PowerSeries.C a, ofPowerSeries_C _, PowerSeries.constantCoeff_C _⟩
  have ha0 : a ≠ 0 := by simpa using (has 0).1
  have ha1 : a + 1 ≠ 0 := by simpa using (has 1).1
  have hb0 : -1 - a ≠ 0 := by
    rw [← neg_add', neg_ne_zero, add_comm]
    exact ha1
  have hb1 : -1 - a + 1 ≠ 0 := by
    rw [sub_add_eq_add_sub, neg_add_cancel, zero_sub, neg_ne_zero]
    exact ha0
  have hC {z : E} (h : z⁻¹ ∈ H (-1)) (j : ℕ) : (C z : LaurentSeries E)⁻¹ ∈ taylorLE H j (-1) := by
    rw [← map_inv₀]
    exact C_mem_taylorLE h j
  have hx1 : (C a + 1 : LaurentSeries E) = C (a + 1) := by rw [map_add, map_one]
  have := fun j => gradedMul_taylorLE hH j
  refine twoSidedSum_mem (T := taylorLE H) (derivationT_C a) (derivationT_weight a)
    (fun j => taylorLE_mono hH) (fun j q => algebraMap_mem_taylorLE hq q j) (C_mem_taylorLE ha)
    ((map_ne_zero C).2 ha0) (hC (by simpa using (has 0).2)) (hx1 ▸ (map_ne_zero C).2 ha1)
    (hx1 ▸ hC (by simpa using (has 1).2)) (fun s => (inv_weight_add hH has s).1)
    (fun s => (inv_weight_add hH has s).2) (fun j m y hy h => mem_taylorLE_succ hq hy h) ?_ ?_
    j d k k'
  · exact fun d k k' => mem_coeffsIn.2 fun n => mem_taylorLE_zero
      ((TorusKnot.SpecializesSeries.twoSidedSum ha' (specializes_weight a) ha0 hb0 ha1 hb1 d k
        k').coeff n) (mem_coeffsIn.1 (hA d k k') n)
  · exact fun d N k k' => mem_coeffsIn.2 fun n => mem_taylorLE_zero
      ((TorusKnot.SpecializesSeries.twoSidedFlow ha' (specializes_weight a) ha0 hb0 ha1 hb1 d N k
        k').coeff n) (mem_coeffsIn.1 (hF d N k k') n)

/-- The Taylor coefficients of the sum over the localisation graphs. -/
theorem coeff_conifoldSum_mem (h : ∀ g, HasHodgeNumbers g) {g d : ℕ} (hd : 0 < d) {n : ℕ}
    (hn : n ≠ 0) : (conifoldSum (1 : LaurentSeries E) g d (C a) (single 1 1 - 1 - C a)).coeff n ∈
      H (-1) := by
  have := fun j => gradedMul_taylorLE hH j
  have hS := fun j q => algebraMap_mem_taylorLE hq q j
  have h1 := conifoldSum_mem h (S := zerothSteps hS) (fun d n => (mem_zerothSteps hS).2 fun j => by
    simpa using mem_coeffsIn.1 (twoSidedSum_mem_taylorLE hH hq ha has hA hF j d 0 0) n) (g := g) hd
  have h2 := (mem_taylorLE.1 ((mem_zerothSteps hS).1 h1 n)).2 n le_rfl
  rwa [if_neg hn, zero_sub] at h2

end Filtration

/-- The Laurent series that begin with the power `-m` of the variable or later. -/
def poleLE (m : ℤ) : AddSubgroup (LaurentSeries ℚ) where
  carrier := {y | ∀ i < -m, y.coeff i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg := fun i hi => by rw [HahnSeries.coeff_add, hf i hi, hg i hi, add_zero]
  neg_mem' hf := fun i hi => by rw [HahnSeries.coeff_neg, hf i hi, neg_zero]

/-- The condition on the coefficients. -/
theorem mem_poleLE {m : ℤ} {y : LaurentSeries ℚ} : y ∈ poleLE m ↔ ∀ i < -m, y.coeff i = 0 :=
  Iff.rfl

instance gradedMul_poleLE : SetLike.GradedMul poleLE where
  mul_mem m n y z hy hz := mem_poleLE.2 fun i hi => by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := (Finset.mem_antidiagonal.1 hp).2.2
    rcases lt_or_ge p.1 (-m) with h1 | h1
    · rw [hy _ h1, zero_mul]
    · rw [hz _ (by omega), mul_zero]

/-- The inverses of the weights `a + s` at `a = ∞`. -/
theorem inv_single_add_mem_poleLE (s : ℚ) : single (-1) 1 + (s : LaurentSeries ℚ) ≠ 0 ∧
    (single (-1) 1 + (s : LaurentSeries ℚ))⁻¹ ∈ poleLE (-1) := by
  have h1 := PowerSeries.mul_inv_cancel (1 + PowerSeries.C s * PowerSeries.X) (by simp)
  set φ := (1 + PowerSeries.C s * PowerSeries.X)⁻¹
  have hs : (s : LaurentSeries ℚ) = ofPowerSeries ℤ ℚ (PowerSeries.C s) := by
    rw [ofPowerSeries_C]
    exact (map_ratCast C s).symm
  have h : (single (-1) 1 + (s : LaurentSeries ℚ)) * ofPowerSeries ℤ ℚ (PowerSeries.X * φ) = 1 := by
    have h2 : single (-1) 1 * ofPowerSeries ℤ ℚ PowerSeries.X = 1 := by
      rw [ofPowerSeries_X, single_mul_single, neg_add_cancel, mul_one]
      rfl
    rw [add_mul, map_mul, ← mul_assoc, h2, one_mul, hs, ← map_mul, ← map_mul, ← map_add,
      ← map_one (ofPowerSeries ℤ ℚ), ← h1]
    congr 1
    ring
  refine ⟨left_ne_zero_of_mul_eq_one h, mem_poleLE.2 fun i hi => ?_⟩
  rw [inv_eq_of_mul_eq_one_right h]
  refine (PowerSeries.coeff_coe _ _).trans ?_
  split_ifs with h3
  · rfl
  · obtain rfl : i = 0 := by omega
    simp

/-- **Every lift of the torus action gives the same sum over the graphs.** -/
theorem conifoldSum_eq_conifoldSum (h : ∀ g, HasHodgeNumbers g) (g : ℕ) {d : ℕ} (hd : 0 < d)
    {K : Type} [Field K] [Algebra ℚ K] {t : K} (ht : t ≠ 0) (a b : K) :
    conifoldSum t g d a b = conifoldSum t g d a (-t - a) := by
  refine conifoldSum_eq_of_taylor (x := (single (-1) 1 : LaurentSeries ℚ)) (M := poleLE (-1))
    (fun Q hQ => ?_) (fun n hn => coeff_conifoldSum_mem (H := poleLE) ?_ ?_ ?_
      inv_single_add_mem_poleLE ?_ ?_ h hd hn) ht a b
  · ext k
    rw [← coeff_aeval_single, Polynomial.coeff_zero]
    exact mem_poleLE.1 hQ _ (by omega)
  · exact fun m n hmn y hy => mem_poleLE.2 fun i hi => mem_poleLE.1 hy i (by omega)
  · intro q
    rw [eq_ratCast, ← map_ratCast C]
    exact mem_poleLE.2 fun i hi => coeff_single_of_ne (by omega)
  · exact mem_poleLE.2 fun i hi => coeff_single_of_ne (by omega)
  · intro d k k'
    rw [← add_assoc]
    exact mem_coeffsIn.2 fun n => mem_poleLE.2 (mem_orderLE.1 (twoSidedSum_mem_orderLE d k k') n)
  · intro d N k k'
    rw [← add_assoc]
    exact mem_coeffsIn.2 fun n => mem_poleLE.2 (mem_orderLE.1 (twoSidedFlow_mem_orderLE d N k k') n)

end GromovWitten.AnyLift
