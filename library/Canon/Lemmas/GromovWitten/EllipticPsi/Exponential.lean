/-
The multiplicative coordinate of a torus.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.RiemannSurface.LocalBiholomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Torus
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface

/-!
# The multiplicative coordinate

The torus with periods `1` and `τ` is the quotient of the punctured plane by the powers of
`q = exp (2 π i τ)`.  The quotient map is injective on every annulus whose radii have a ratio less
than that of `q`.

## Main definitions

* `GromovWitten.expMap p`: the quotient map, for a torus map `p`.

## Main results

* `GromovWitten.isLocalDiffeomorphAt_expMap`, `GromovWitten.expMap_eq_iff`.
* `GromovWitten.injOn_expMap`, `GromovWitten.exists_expMap_eq_of_lt`: fundamental annuli.
-/

open Set Function Filter Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- The exponential with period `1`. -/
def cexp (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z)

theorem cexp_ne_zero (z : ℂ) : cexp z ≠ 0 := Complex.exp_ne_zero _

theorem cexp_add (z w : ℂ) : cexp (z + w) = cexp z * cexp w := by
  rw [cexp, mul_add, Complex.exp_add]
  rfl

theorem cexp_zero : cexp 0 = 1 := by simp [cexp]

theorem norm_cexp (z : ℂ) : ‖cexp z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [cexp, Complex.norm_exp]
  congr 1
  simp

theorem cexp_intCast_mul (k : ℤ) (z : ℂ) : cexp (k * z) = cexp z ^ k := by
  rw [cexp, cexp, ← Complex.exp_int_mul]
  congr 1
  ring

/-- The values agree exactly at points which differ by an integer. -/
theorem cexp_eq_iff {z w : ℂ} : cexp z = cexp w ↔ ∃ m : ℤ, z = w + m := by
  rw [cexp, cexp, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ?_
  rw [show 2 * (Real.pi : ℂ) * Complex.I * w + m * (2 * Real.pi * Complex.I) =
    2 * Real.pi * Complex.I * (w + m) by ring]
  exact mul_right_inj' Complex.two_pi_I_ne_zero

theorem continuous_cexp : Continuous cexp := by
  unfold cexp
  fun_prop

/-- The exponential is onto the punctured plane. -/
theorem exists_cexp_eq {u : ℂ} (hu : u ≠ 0) : ∃ z, cexp z = u :=
  ⟨Complex.log u / (2 * Real.pi * Complex.I), by
    rw [cexp, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hu]⟩

theorem isLocalDiffeomorphAt_cexp (z : ℂ) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω cexp z := by
  refine isLocalDiffeomorphAt_of_deriv_ne_zero (Eventually.of_forall fun v => ?_) ?_
  · exact (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  · have h : HasDerivAt cexp (cexp z * (2 * Real.pi * Complex.I * 1)) z :=
      ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I)).cexp
    rw [h.deriv, mul_one]
    exact mul_ne_zero (cexp_ne_zero z) Complex.two_pi_I_ne_zero

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {τ : ℂ} {p : ℂ → X}

/-- The torus as a quotient of the punctured plane. -/
def expMap (p : ℂ → X) (u : ℂ) : X :=
  p (Complex.log u / (2 * Real.pi * Complex.I))

theorem expMap_cexp (hp : IsTorusMap τ p) (z : ℂ) : expMap p (cexp z) = p z := by
  refine (hp.eq_iff _ _).2 ?_
  have h : cexp (Complex.log (cexp z) / (2 * Real.pi * Complex.I)) = cexp z := by
    rw [cexp, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log (cexp_ne_zero z)]
  obtain ⟨m, hm⟩ := cexp_eq_iff.1 h.symm
  exact ⟨m, 0, by push_cast; linear_combination hm⟩

/-- The fibres are the orbits of the powers of `q`. -/
theorem expMap_eq_iff (hp : IsTorusMap τ p) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    expMap p u = expMap p v ↔ ∃ k : ℤ, v = u * cexp τ ^ k := by
  obtain ⟨z, rfl⟩ := exists_cexp_eq hu
  obtain ⟨w, rfl⟩ := exists_cexp_eq hv
  rw [expMap_cexp hp, expMap_cexp hp, hp.eq_iff]
  constructor
  · rintro ⟨m, k, h⟩
    refine ⟨k, ?_⟩
    rw [← cexp_intCast_mul, ← cexp_add]
    exact cexp_eq_iff.2 ⟨m, by linear_combination h⟩
  · rintro ⟨k, h⟩
    rw [← cexp_intCast_mul, ← cexp_add] at h
    obtain ⟨m, hm⟩ := cexp_eq_iff.1 h
    exact ⟨m, k, by linear_combination hm⟩

/-- The quotient map is onto. -/
theorem exists_expMap_eq (hp : IsTorusMap τ p) (x : X) : ∃ u : ℂ, u ≠ 0 ∧ expMap p u = x := by
  obtain ⟨z, rfl⟩ := hp.surjective x
  exact ⟨cexp z, cexp_ne_zero z, expMap_cexp hp z⟩

/-- **The quotient map is a local biholomorphism** off the origin. -/
theorem isLocalDiffeomorphAt_expMap [RiemannSurface X] (hp : IsTorusMap τ p) {u : ℂ}
    (hu : u ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (expMap p) u := by
  obtain ⟨z, rfl⟩ := exists_cexp_eq hu
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorphAt_cexp z)
    (RiemannSurfaceInverse.isLocalDiffeomorph_of_mdifferentiable hp.isLocalHomeomorph
      hp.mdifferentiable z) (Eventually.of_forall (expMap_cexp hp))

/-- **The quotient map is injective on annuli** with radii of a ratio less than that of `q`. -/
theorem injOn_expMap (hp : IsTorusMap τ p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : ‖cexp τ‖ * b ≤ a) : InjOn (expMap p) {u | a < ‖u‖ ∧ ‖u‖ < b} := by
  have key : ∀ {x y : ℂ}, a < ‖x‖ → ‖x‖ < b → a < ‖y‖ → ∀ k : ℕ, y = x * cexp τ ^ k → k = 0 := by
    intro x y hx hx' hy k h
    by_contra hk
    have hq1 : ‖cexp τ‖ ≤ 1 := (le_div_iff₀ hb).2 hq |>.trans ((div_le_one hb).2 (hx.trans hx').le)
    have h1 : ‖y‖ ≤ ‖cexp τ‖ * b := by
      rw [h, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) hq1 hk) hx'.le (norm_nonneg _)
        (norm_nonneg _)
    exact absurd (h1.trans hq) hy.not_ge
  rintro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ h
  have hu0 : u ≠ 0 := norm_pos_iff.1 (ha.trans hu)
  obtain ⟨k, hk⟩ := (expMap_eq_iff hp hu0 (norm_pos_iff.1 (ha.trans hv))).1 h
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast] at hk
    obtain rfl := key hu hu' hv n hk
    simpa using hk.symm
  · rw [zpow_neg, zpow_natCast] at hk
    have hk' : u = v * cexp τ ^ n := by
      rw [hk, inv_mul_cancel_right₀ (pow_ne_zero _ (cexp_ne_zero τ))]
    obtain rfl := key hv hv' hu n hk'
    simpa using hk'

/-- Every point of the torus is represented in the closed fundamental annulus. -/
theorem exists_expMap_eq_of_lt (hp : IsTorusMap τ p) {b : ℝ} (hb : 0 < b) (hq : ‖cexp τ‖ < 1)
    (x : X) : ∃ u : ℂ, ‖cexp τ‖ * b < ‖u‖ ∧ ‖u‖ ≤ b ∧ expMap p u = x := by
  obtain ⟨v, hv, rfl⟩ := exists_expMap_eq hp x
  have hq0 : 0 < ‖cexp τ‖ := norm_pos_iff.2 (cexp_ne_zero τ)
  obtain ⟨k, hk, hk'⟩ := exists_mem_Ioc_zpow (div_pos (norm_pos_iff.2 hv) hb)
    ((one_lt_inv₀ hq0).2 hq)
  have hn : ‖v * cexp τ ^ (k + 1)‖ = ‖v‖ / b * ‖cexp τ‖ ^ (k + 1) * b := by
    rw [norm_mul, norm_zpow]
    field_simp
  have hz : 0 < ‖cexp τ‖ ^ (k + 1) := zpow_pos hq0 _
  refine ⟨v * cexp τ ^ (k + 1), ?_, ?_, ((expMap_eq_iff hp hv (mul_ne_zero hv
    (zpow_ne_zero _ (cexp_ne_zero τ)))).2 ⟨k + 1, rfl⟩).symm⟩
  · rw [hn, mul_lt_mul_iff_left₀ hb]
    have := mul_lt_mul_of_pos_right hk hz
    rwa [inv_zpow', ← zpow_add₀ hq0.ne', neg_add_cancel_left, zpow_one] at this
  · rw [hn]
    have := mul_le_mul_of_nonneg_right hk' hz.le
    rw [inv_zpow', ← zpow_add₀ hq0.ne', neg_add_cancel, zpow_zero] at this
    exact mul_le_of_le_one_left hb.le this

end GromovWitten
