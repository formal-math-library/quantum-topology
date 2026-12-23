import Canon.Lemmas.Topology.CubicCovering
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The complement of the trefoil maps to the space of cubics with distinct roots

The trefoil of Chmutov–Duzhin–Mostovoy 1.1.3 lies on the torus of revolution around the circle of
radius `2` in the plane `z = 0`.  This file builds two continuous complex functions `wFun`, `zFun`
on `ℝ³`, with the phases of the angle around the `z`-axis and of the angle around that circle,
such that `zFun p ^ 2 = wFun p ^ 3` exactly on the trefoil.  Hence
`p ↦ (-3 * wFun p, 2 * zFun p)` maps the complement of the trefoil continuously to the cubics
`x³ + a x + b` with distinct roots.
-/

open Topology Set

namespace TrefoilComplement

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of Euclidean three-space with coordinates `a`, `b`, `c`. -/
noncomputable def pt (a b c : ℝ) : E3 := !₂[a, b, c]

/-- The first coordinate of `pt a b c`. -/
@[simp] theorem pt_apply_zero (a b c : ℝ) : pt a b c 0 = a := by simp [pt]

/-- The second coordinate of `pt a b c`. -/
@[simp] theorem pt_apply_one (a b c : ℝ) : pt a b c 1 = b := by simp [pt]

/-- The third coordinate of `pt a b c`. -/
@[simp] theorem pt_apply_two (a b c : ℝ) : pt a b c 2 = c := by simp [pt]

/-- A point depends continuously on its coordinates. -/
theorem continuous_pt {T : Type*} [TopologicalSpace T] {a b c : T → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun s => pt (a s) (b s) (c s) := by
  unfold pt
  fun_prop

/-- The trefoil curve of Chmutov–Duzhin–Mostovoy 1.1.3. -/
noncomputable def curve (t : ℝ) : E3 :=
  pt ((2 + Real.cos (3 * t)) * Real.cos (2 * t)) ((2 + Real.cos (3 * t)) * Real.sin (2 * t))
    (Real.sin (3 * t))

/-- Distance from the `z`-axis. -/
noncomputable def rho (p : E3) : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

/-- Distance from the core circle of the torus. -/
noncomputable def coreDist (p : E3) : ℝ := Real.sqrt ((rho p - 2) ^ 2 + p 2 ^ 2)

/-- A cut-off: `1` on the solid torus, `0` at distance at least `2` from the core circle. -/
noncomputable def chi (p : E3) : ℝ := max 0 (min 1 (2 - coreDist p))

/-- The modulus of `wFun`. -/
noncomputable def modW (p : E3) : ℝ := rho p * chi p

/-- A non-negative function vanishing exactly on the torus. -/
noncomputable def offTorus (p : E3) : ℝ := max (1 - coreDist p) (2 * (coreDist p - 1))

/-- A complex function with the phase of the angle around the `z`-axis. -/
noncomputable def wFun (p : E3) : ℂ := (⟨p 0, p 1⟩ : ℂ) * (chi p : ℂ)

/-- A complex function with the phase of the angle around the core circle. -/
noncomputable def zFun (p : E3) : ℂ :=
  (⟨rho p - 2, p 2⟩ : ℂ) * ((modW p * Real.sqrt (modW p) + offTorus p : ℝ) : ℂ)

/-- The distance from the `z`-axis is continuous. -/
theorem continuous_rho : Continuous rho := by
  unfold rho
  fun_prop

/-- The distance from the core circle is continuous. -/
theorem continuous_coreDist : Continuous coreDist := by
  unfold coreDist
  have := continuous_rho
  fun_prop

/-- The cut-off is continuous. -/
theorem continuous_chi : Continuous chi := by
  unfold chi
  have := continuous_coreDist
  fun_prop

/-- The modulus of `wFun` is continuous. -/
theorem continuous_modW : Continuous modW := by
  unfold modW
  have := continuous_chi
  have := continuous_rho
  fun_prop

/-- The function `offTorus` is continuous. -/
theorem continuous_offTorus : Continuous offTorus := by
  unfold offTorus
  have := continuous_coreDist
  fun_prop

/-- The function `wFun` is continuous. -/
theorem continuous_wFun : Continuous wFun := by
  unfold wFun
  have := continuous_chi
  have h : Continuous fun p : E3 => (⟨p 0, p 1⟩ : ℂ) := by
    have : (fun p : E3 => (⟨p 0, p 1⟩ : ℂ)) =
        fun p : E3 => ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  fun_prop

/-- The function `zFun` is continuous. -/
theorem continuous_zFun : Continuous zFun := by
  unfold zFun
  have := continuous_modW
  have := continuous_offTorus
  have := continuous_rho
  have h : Continuous fun p : E3 => (⟨rho p - 2, p 2⟩ : ℂ) := by
    have : (fun p : E3 => (⟨rho p - 2, p 2⟩ : ℂ)) =
        fun p : E3 => ((rho p - 2 : ℝ) : ℂ) + ((p 2 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  fun_prop

/-- The distance from the `z`-axis is non-negative. -/
theorem rho_nonneg (p : E3) : 0 ≤ rho p := Real.sqrt_nonneg _

/-- The distance from the core circle is non-negative. -/
theorem coreDist_nonneg (p : E3) : 0 ≤ coreDist p := Real.sqrt_nonneg _

/-- The cut-off is non-negative. -/
theorem chi_nonneg (p : E3) : 0 ≤ chi p := le_max_left _ _

/-- The cut-off is at most one. -/
theorem chi_le_one (p : E3) : chi p ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The modulus of `wFun` is non-negative. -/
theorem modW_nonneg (p : E3) : 0 ≤ modW p := mul_nonneg (rho_nonneg p) (chi_nonneg p)

/-- The function `offTorus` is non-negative. -/
theorem offTorus_nonneg (p : E3) : 0 ≤ offTorus p := by
  unfold offTorus
  rcases le_total (coreDist p) 1 with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

/-- The cut-off is `1` on the solid torus. -/
theorem chi_eq_one {p : E3} (h : coreDist p ≤ 1) : chi p = 1 := by
  unfold chi
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cut-off is `0` at distance at least `2` from the core circle. -/
theorem chi_eq_zero {p : E3} (h : 2 ≤ coreDist p) : chi p = 0 := by
  unfold chi
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- The norm of a complex number given by its real and imaginary parts. -/
theorem norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]

/-- The norm of `wFun p` is `modW p`. -/
theorem norm_wFun (p : E3) : ‖wFun p‖ = modW p := by
  unfold wFun modW rho
  rw [norm_mul, norm_mk, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg p)]

/-- The norm of `zFun p`. -/
theorem norm_zFun (p : E3) :
    ‖zFun p‖ = coreDist p * (modW p * Real.sqrt (modW p) + offTorus p) := by
  unfold zFun coreDist
  rw [norm_mul, norm_mk, Complex.norm_real, Real.norm_of_nonneg]
  exact add_nonneg (mul_nonneg (modW_nonneg p) (Real.sqrt_nonneg _)) (offTorus_nonneg p)

/-- The distance from the core circle bounds the difference of the distance from the axis with
`2`. -/
theorem rho_sub_two_le (p : E3) : |rho p - 2| ≤ coreDist p := by
  unfold coreDist
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (p 2)]

/-- The function `offTorus` vanishes on the torus. -/
theorem offTorus_eq_zero {p : E3} (h : coreDist p = 1) : offTorus p = 0 := by
  unfold offTorus
  rw [h]; norm_num

/-- If the moduli of `zFun p ^ 2` and `wFun p ^ 3` agree, then `p` lies on the torus. -/
theorem coreDist_eq_one_of_eq {p : E3} (h : zFun p ^ 2 = wFun p ^ 3) : coreDist p = 1 := by
  have hn : ‖zFun p‖ ^ 2 = ‖wFun p‖ ^ 3 := by rw [← norm_pow, ← norm_pow, h]
  rw [norm_zFun, norm_wFun] at hn
  set d := coreDist p with hd
  set m := modW p with hm
  set N := m * Real.sqrt m with hN
  have hm0 : 0 ≤ m := modW_nonneg p
  have hd0 : 0 ≤ d := coreDist_nonneg p
  have hN0 : 0 ≤ N := mul_nonneg hm0 (Real.sqrt_nonneg _)
  have hNN : N ^ 2 = m ^ 3 := by
    rw [hN, mul_pow, Real.sq_sqrt hm0]; ring
  have hh0 := offTorus_nonneg p
  have key : d * (N + offTorus p) = N := by
    have h1 : (d * (N + offTorus p)) ^ 2 = N ^ 2 := by rw [hNN]; exact hn
    exact (pow_left_inj₀ (mul_nonneg hd0 (add_nonneg hN0 hh0)) hN0 two_ne_zero).1 h1
  rcases lt_trichotomy d 1 with hlt | heq | hgt
  · exfalso
    have hoff : offTorus p = 1 - d := by
      unfold offTorus
      rw [max_eq_left]
      linarith
    rw [hoff] at key
    have hNd : N = d := by
      have : (1 - d) * (N - d) = 0 := by linear_combination -key
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
    have hchi : chi p = 1 := chi_eq_one hlt.le
    have hrho : 1 < rho p := by
      have := rho_sub_two_le p
      rw [abs_le] at this
      linarith [this.1]
    have hm1 : 1 < m := by rw [hm]; unfold modW; rw [hchi, mul_one]; exact hrho
    have : 1 < N := by
      rw [hN]
      have hs : 1 < Real.sqrt m := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt zero_le_one hm1
      nlinarith
    linarith
  · exact heq
  · exfalso
    have hoff : 0 < offTorus p := by
      unfold offTorus
      exact lt_max_of_lt_right (by linarith)
    nlinarith

/-- Euler's formula, with the complex number given by its real and imaginary parts. -/
theorem exp_real_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := by
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re]
  · simp [Complex.exp_ofReal_mul_I_im]

/-- The product of a complex number with a real number, in real and imaginary parts. -/
theorem mk_mul_ofReal (a b r : ℝ) : (⟨a, b⟩ : ℂ) * (r : ℂ) = ⟨a * r, b * r⟩ := by
  apply Complex.ext <;> simp

/-- The first coordinate of the trefoil curve. -/
theorem curve_apply_zero (t : ℝ) : curve t 0 = (2 + Real.cos (3 * t)) * Real.cos (2 * t) := by
  simp [curve]

/-- The second coordinate of the trefoil curve. -/
theorem curve_apply_one (t : ℝ) : curve t 1 = (2 + Real.cos (3 * t)) * Real.sin (2 * t) := by
  simp [curve]

/-- The third coordinate of the trefoil curve. -/
theorem curve_apply_two (t : ℝ) : curve t 2 = Real.sin (3 * t) := by
  simp [curve]

/-- The distance of the trefoil curve from the `z`-axis. -/
theorem rho_curve (t : ℝ) : rho (curve t) = 2 + Real.cos (3 * t) := by
  unfold rho
  rw [curve_apply_zero, curve_apply_one]
  have h : 0 ≤ 2 + Real.cos (3 * t) := by linarith [Real.neg_one_le_cos (3 * t)]
  have : ((2 + Real.cos (3 * t)) * Real.cos (2 * t)) ^ 2
      + ((2 + Real.cos (3 * t)) * Real.sin (2 * t)) ^ 2
      = (2 + Real.cos (3 * t)) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (2 * t)
    linear_combination (2 + Real.cos (3 * t)) ^ 2 * this
  rw [this, Real.sqrt_sq h]

/-- The trefoil curve lies on the torus at distance `1` from the core circle. -/
theorem coreDist_curve (t : ℝ) : coreDist (curve t) = 1 := by
  unfold coreDist
  rw [rho_curve, curve_apply_two]
  have : (2 + Real.cos (3 * t) - 2) ^ 2 + Real.sin (3 * t) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (3 * t)
    linear_combination this
  rw [this, Real.sqrt_one]

/-- On the trefoil curve, `zFun ^ 2 = wFun ^ 3`. -/
theorem zFun_sq_eq_of_mem {p : E3} (hp : p ∈ range curve) : zFun p ^ 2 = wFun p ^ 3 := by
  obtain ⟨t, rfl⟩ := hp
  have hd := coreDist_curve t
  have hr := rho_curve t
  have hr0 : 0 ≤ 2 + Real.cos (3 * t) := by linarith [Real.neg_one_le_cos (3 * t)]
  have hz : zFun (curve t) = Complex.exp ((3 * t : ℝ) * Complex.I) *
      (((2 + Real.cos (3 * t)) * Real.sqrt (2 + Real.cos (3 * t)) : ℝ) : ℂ) := by
    unfold zFun modW
    rw [offTorus_eq_zero hd, chi_eq_one hd.le, hr, curve_apply_two, mul_one, add_zero]
    congr 1
    rw [exp_real_mul_I]
    apply Complex.ext <;> simp
  have hw : wFun (curve t) =
      Complex.exp ((2 * t : ℝ) * Complex.I) * ((2 + Real.cos (3 * t) : ℝ) : ℂ) := by
    unfold wFun
    rw [chi_eq_one hd.le, curve_apply_zero, curve_apply_one, exp_real_mul_I, mk_mul_ofReal,
      mk_mul_ofReal]
    congr 1 <;> ring
  rw [hz, hw, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  · congr 1
    push_cast
    ring
  · rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    congr 1
    rw [mul_pow, Real.sq_sqrt hr0]
    ring

/-- Where `zFun ^ 2 = wFun ^ 3`, the point lies on the trefoil curve. -/
theorem mem_of_zFun_sq_eq {p : E3} (h : zFun p ^ 2 = wFun p ^ 3) : p ∈ range curve := by
  have hd := coreDist_eq_one_of_eq h
  have hchi := chi_eq_one hd.le
  have hoff := offTorus_eq_zero hd
  have hrho : 1 ≤ rho p := by
    have := rho_sub_two_le p
    rw [hd, abs_le] at this
    linarith [this.1]
  have hrho0 : rho p ≠ 0 := by linarith
  set q : ℂ := ⟨rho p - 2, p 2⟩ with hq
  set v : ℂ := ⟨p 0, p 1⟩ with hv
  have hqn : ‖q‖ = 1 := by rw [hq, norm_mk]; exact hd
  have hvn : ‖v‖ = rho p := by rw [hv, norm_mk]; rfl
  have hz : zFun p = q * ((rho p * Real.sqrt (rho p) : ℝ) : ℂ) := by
    unfold zFun modW
    rw [hoff, hchi, mul_one, add_zero]
  have hw : wFun p = v := by
    unfold wFun
    rw [hchi, Complex.ofReal_one, mul_one]
  set u : ℂ := v / (rho p : ℂ) with hu
  have hrc : (rho p : ℂ) ≠ 0 := by exact_mod_cast hrho0
  have hvu : v = (rho p : ℂ) * u := by rw [hu]; field_simp
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, hvn, Complex.norm_real, Real.norm_of_nonneg (rho_nonneg p)]
    exact div_self hrho0
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0] at hun; simp at hun
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0] at hqn; simp at hqn
  have hqu : q ^ 2 = u ^ 3 := by
    rw [hz, hw, hvu, mul_pow, mul_pow] at h
    have h3 : (((rho p * Real.sqrt (rho p) : ℝ) : ℂ)) ^ 2 = (rho p : ℂ) ^ 3 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
      congr 1
      rw [mul_pow, Real.sq_sqrt (rho_nonneg p)]; ring
    rw [h3] at h
    have h4 : (rho p : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ hrc
    have : (rho p : ℂ) ^ 3 * (q ^ 2 - u ^ 3) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' h4
    · exact sub_eq_zero.1 h'
  set l : ℂ := q / u with hl
  have hln : ‖l‖ = 1 := by rw [hl, norm_div, hqn, hun, div_one]
  have hl2 : l ^ 2 = u := by
    rw [hl, div_pow, hqu]; field_simp
  have hl3 : l ^ 3 = q := by
    rw [hl, div_pow, ← hqu]; field_simp
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff l).1 hln
  have hu' : u = Complex.exp ((2 * t : ℝ) * Complex.I) := by
    rw [← hl2, ← ht, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq' : q = Complex.exp ((3 * t : ℝ) * Complex.I) := by
    rw [← hl3, ← ht, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq1 : rho p - 2 = Real.cos (3 * t) := by
    have := congrArg Complex.re hq'
    rw [Complex.exp_ofReal_mul_I_re] at this
    simpa [hq] using this
  have hq2 : p 2 = Real.sin (3 * t) := by
    have := congrArg Complex.im hq'
    rw [Complex.exp_ofReal_mul_I_im] at this
    simpa [hq] using this
  have hv' : v = (rho p : ℂ) * Complex.exp ((2 * t : ℝ) * Complex.I) := by rw [hvu, hu']
  have hv1 : p 0 = rho p * Real.cos (2 * t) := by
    have := congrArg Complex.re hv'
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simpa [hv] using this
  have hv2 : p 1 = rho p * Real.sin (2 * t) := by
    have := congrArg Complex.im hv'
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simpa [hv] using this
  have hrho' : rho p = 2 + Real.cos (3 * t) := by linarith
  refine ⟨t, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta]; rw [curve_apply_zero, hv1, hrho']
  · simp only [Fin.mk_one]; rw [curve_apply_one, hv2, hrho']
  · change curve t 2 = p 2
    rw [curve_apply_two, hq2]


/-- The map from three-space to the coefficients of cubics: `p ↦ (-3 w, 2 z)`. -/
noncomputable def coeff (p : E3) : ℂ × ℂ := (-3 * wFun p, 2 * zFun p)

/-- The map to coefficient space is continuous. -/
theorem continuous_coeff : Continuous coeff := by
  unfold coeff
  have := continuous_wFun
  have := continuous_zFun
  fun_prop

/-- A point is off the trefoil exactly when its cubic has distinct roots. -/
theorem coeff_mem_base_iff (p : E3) : coeff p ∈ CubicCovering.base ↔ p ∉ range curve := by
  have h : 4 * (coeff p).1 ^ 3 + 27 * (coeff p).2 ^ 2 = 108 * (zFun p ^ 2 - wFun p ^ 3) := by
    simp only [coeff]; ring
  change 4 * (coeff p).1 ^ 3 + 27 * (coeff p).2 ^ 2 ≠ 0 ↔ _
  rw [h]
  constructor
  · intro hne hp
    apply hne
    rw [zFun_sq_eq_of_mem hp]; ring
  · intro hp h0
    apply hp
    apply mem_of_zFun_sq_eq
    have : zFun p ^ 2 - wFun p ^ 3 = 0 := by
      rcases mul_eq_zero.1 h0 with h' | h'
      · norm_num at h'
      · exact h'
    exact sub_eq_zero.1 this

end TrefoilComplement
