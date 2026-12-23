/-
The series of a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Path
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The series of the curve `u = i arctan s²`, `v = -2i arctan s`

The forms are integrated from the ramification point `0` to a positive number `p`, and from `∞` to
`1 / p`.

## Main results

* `FurtherTheory.ArctanCurve.hasFinitePart_power`: the integrals of the forms `s^k ds`.
* `FurtherTheory.ArctanCurve.coeff_one_series`: the first coefficient of the exponential series.
* `FurtherTheory.ArctanCurve.coeff_one_series_pair`: the same for a path and its image.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold OnePoint Real

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The one-form `s^k ds` of the plane. -/
def power (k : ℤ) (q : OnePoint ℂ) : ℂ := q.elim 0 fun s => s ^ k

/-- The finite part of the integral of a power. -/
theorem hasFinitePart_zpow {p : ℝ} (hp : 0 < p) {k : ℤ} (hk : k ∈ ({-4, -2, 0, 2} : Set ℤ))
    (c : ℂ) : HasFinitePart (coordinate p) (fun t => c * (t : ℂ) ^ k) (c / (k + 1)) := by
  have h1 (n : ℕ) : HasFinitePart (coordinate p) (fun t => (t : ℂ) ^ (n : ℤ)) (1 / (n + 1)) := by
    have h2 : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n = 1 / (n + 1) := by
      have := integral_pow n (a := (0 : ℝ)) (b := 1)
      simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at this
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_div, ← this, ← intervalIntegral.integral_ofReal]
      simp
    rw [← h2]
    simp only [zpow_natCast]
    exact hasFinitePart_of_intervalIntegrable (tendsto_coordinate hp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h0 : HasFinitePart (coordinate p) (fun t => (t : ℂ) ^ k) (1 / (k + 1)) := by
    rcases hk with rfl | rfl | rfl | rfl
    · convert hasFinitePart_inv_pow hp (k := 3) (Or.inr rfl) using 1
      · funext t
        rw [one_div]
        exact zpow_neg_coe_of_pos _ (by norm_num)
      · norm_num
    · convert hasFinitePart_inv_pow hp (k := 1) (Or.inl rfl) using 1
      · funext t
        rw [one_div]
        exact zpow_neg_coe_of_pos _ (by norm_num)
      · norm_num
    · simpa using h1 0
    · simpa using h1 2
  simpa [div_eq_mul_inv] using hasFinitePart_sum (A := Unit) (fun _ => c) (tendsto_coordinate hp)
    fun _ => h0

/-- The finite parts of the integrals of the powers along the path and its image under the
inversion. -/
theorem hasFinitePart_power {p : ℝ} (hp : 0 < p) {k : ℤ} (hk : k ∈ ({-4, -2, 0, 2} : Set ℤ))
    (j : Fin 2) :
    HasFinitePart (coordinate p) (formAlong (power k) (![path p, sphereInv ∘ path p] j))
      ((![(p : ℂ), (p : ℂ)⁻¹] j) ^ (k + 1) / (k + 1)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  fin_cases j
  · refine (hasFinitePart_zpow hp hk _).congr fun t ht => ?_
    show _ = formAlong (power k) (path p) t
    rw [formAlong_path]
    show _ = ((p * t : ℝ) : ℂ) ^ k * p
    rw [Complex.ofReal_mul, mul_zpow]
    show (p : ℂ) ^ (k + 1) * _ = _
    rw [zpow_add_one₀ hp0]
    ring
  · have hk' : -k - 2 ∈ ({-4, -2, 0, 2} : Set ℤ) := by
      rcases hk with rfl | rfl | rfl | rfl <;> norm_num
    convert (hasFinitePart_zpow hp hk' (-((p : ℂ)⁻¹) ^ (k + 1))).congr fun t ht => ?_ using 1
    · push_cast
      rw [show (-k - 2 + 1 : ℂ) = -(k + 1) by ring, neg_div_neg_eq]
    · have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      show _ = formAlong (power k) (sphereInv ∘ path p) t
      rw [formAlong_inv_path _ hp.ne' ht.1.ne']
      show _ = (((p * t)⁻¹ : ℝ) : ℂ) ^ k * _
      push_cast
      rw [mul_inv, mul_zpow, zpow_add_one₀ (inv_ne_zero hp0), zpow_sub₀ ht0, zpow_neg,
        inv_zpow (t : ℂ), show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, mul_inv]
      ring

/-- The points of the paths other than the ramification points. -/
theorem exists_coe_eq {p : ℝ} (hp : 0 < p) {j : Fin 2} {q : OnePoint ℂ}
    (hq : q ∈ ![path p, sphereInv ∘ path p] j '' Ioc 0 1) :
    ∃ s : ℂ, s ≠ 0 ∧ (s : OnePoint ℂ) = q := by
  obtain ⟨t, ht, rfl⟩ := hq
  have h : ((p * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hp ht.1).ne'
  fin_cases j
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, inv_ne_zero h, (sphereInv_coe_of_ne h).symm⟩

/-- The integral of the form `ω^1_1`. -/
theorem finitePart_form_one_one {p : ℝ} (hp : 0 < p) (j : Fin 2) :
    finitePart (coordinate p) (formAlong (fun q => curve.form 1 1 fun _ => q)
      (![path p, sphereInv ∘ path p] j)) =
        -((p : ℂ) + (p : ℂ)⁻¹ + p ^ 3 + (p : ℂ)⁻¹ ^ 3) / 96 := by
  refine ((hasFinitePart_sum ![1 / 32, 1 / 96, -1 / 32, -1 / 96] (tendsto_coordinate hp)
    fun a : Fin 4 => hasFinitePart_power hp (k := ![-4, -2, 2, 0] a) (by fin_cases a <;> simp)
      j).congr fun t ht => ?_).finitePart_eq.trans ?_
  · obtain ⟨s, hs0, hs⟩ := exists_coe_eq hp (mem_image_of_mem _ ht)
    simp only [formAlong]
    rw [← hs, form_one_one hs0, Fin.sum_univ_four]
    show 1 / 32 * (s ^ (-4 : ℤ) * _) + 1 / 96 * (s ^ (-2 : ℤ) * _) + -1 / 32 * (s ^ (2 : ℤ) * _) +
      -1 / 96 * (s ^ (0 : ℤ) * _) = _
    simp only [zpow_zero]
    simp only [zpow_neg, zpow_ofNat]
    ring
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [Fin.sum_univ_four]
    fin_cases j <;> simp <;> norm_num <;> field_simp <;> ring

/-- The first coefficient of the exponential series of the integrals over a combination of the two
paths. -/
theorem coeff_one_series {p : ℝ} (hp : 0 < p) {ι : Type*} [Fintype ι] (w : ι → ℂ) (e : ι → Fin 2) :
    PowerSeries.coeff 1 (finitePartSeries curve (coordinate p) w
      fun i => ![path p, sphereInv ∘ path p] (e i)) =
        -((∑ i, w i * (![(p : ℂ), (p : ℂ)⁻¹] (e i))⁻¹) ^ 3 +
          (∑ i, w i * ![(p : ℂ), (p : ℂ)⁻¹] (e i)) ^ 3) / 24 -
            (∑ i, w i) * ((p : ℂ) + (p : ℂ)⁻¹ + p ^ 3 + (p : ℂ)⁻¹ ^ 3) / 96 := by
  have h3 := sum_iteratedFinitePart (w := w) (γ := fun i => ![path p, sphereInv ∘ path p] (e i))
    (n := 3) (f := curve.form 0 3) (φ := fun a : Fin 2 => power (![-2, 0] a))
    (k := ![1 / 4, -1 / 4]) (tendsto_coordinate hp) (fun q hq => by
      choose j hj using hq
      choose s hs0 hs using fun i => exists_coe_eq hp (hj i)
      obtain rfl : (fun i => (s i : OnePoint ℂ)) = q := funext hs
      rw [form_zero_three hs0, Fin.sum_univ_two]
      show _ = 1 / 4 * ∏ i, s i ^ (-2 : ℤ) + -1 / 4 * ∏ i, s i ^ (0 : ℤ)
      simp only [zpow_zero, Finset.prod_const_one]
      simp only [zpow_neg, zpow_ofNat]
      ring) fun a j => hasFinitePart_power hp (by fin_cases a <;> simp) (e j)
  have h4 : ∀ y : ℂ, y ^ (-2 + 1 : ℤ) / ((-2 : ℤ) + 1) = -1 * y⁻¹ := fun y => by
    norm_num
    ring
  have h5 : ∀ y : ℂ, y ^ (0 + 1 : ℤ) / ((0 : ℤ) + 1) = y := fun y => by simp
  rw [coeff_one_finitePartSeries, h3]
  simp only [finitePart_form_one_one hp, Fin.sum_univ_two, ← Finset.sum_mul]
  show (1 / 4 * (∑ i, w i * (![(p : ℂ), (p : ℂ)⁻¹] (e i) ^ (-2 + 1 : ℤ) / ((-2 : ℤ) + 1))) ^ 3 +
    -1 / 4 * (∑ i, w i * (![(p : ℂ), (p : ℂ)⁻¹] (e i) ^ (0 + 1 : ℤ) / ((0 : ℤ) + 1))) ^ 3) / 6 +
      _ = _
  simp only [h4, h5, mul_left_comm _ (-1 : ℂ), ← Finset.mul_sum]
  ring

/-- The first coefficient for the path and its image. -/
theorem coeff_one_series_pair {p : ℝ} (hp : 0 < p) :
    PowerSeries.coeff 1 (finitePartSeries curve (coordinate p) (fun _ => 1)
      ![path p, sphereInv ∘ path p]) =
        -5 / 48 * (p + (p : ℂ)⁻¹) ^ 3 + (p + (p : ℂ)⁻¹) / 24 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine (coeff_one_series hp (fun _ => 1) id).trans ?_
  simp [Fin.sum_univ_two]
  field_simp
  ring

end FurtherTheory.ArctanCurve

end
