/-
The hexagon relations of the Knizhnik–Zamolodchikov associator.
-/
import Canon.Lemmas.KZAssociator.Shift
import Mathlib.Analysis.Complex.Convex

/-!
# The hexagon relations of the Knizhnik–Zamolodchikov associator

For elements `a`, `b` of degree one of a graded algebra with finite-dimensional pieces let
`Φ(a, b) = KZAssociator.kzPhi a b` be the ratio of the two normalised solutions of the reduced
Knizhnik–Zamolodchikov equation `G' = (a / z + b / (z - 1)) G`. This file proves the hexagon
relations of `Φ`.

* `KZAssociator.kzG1_inv_one_sub`: the half monodromy. For `a + b + c = 0` the substitution
  `z ↦ 1 / (1 - z)`, which permutes the singular points `0`, `1`, `∞` cyclically, carries the
  equation with residues `c`, `a` to the equation with residues `a`, `b`, and in the upper half
  plane near `0` it carries the solution normalised at `1` to the solution normalised at `0`
  times `exp (-π i a)`.
* `KZAssociator.kzPhi_hexagon_of_add_eq_zero`: for `a + b + c = 0`,
  `exp (-π i a) Φ(c, a) exp (-π i c) Φ(b, c) exp (-π i b) Φ(a, b) = 1`. The six solutions
  normalised at the three singular points are compared two at a time, on overlapping convex
  parts of the upper half of a disc that contains no singular point, through one solution
  defined on the whole disc.
* `KZAssociator.kzPhi_hexagon`, `KZAssociator.kzPhi_hexagon_inv`: if `a + b + c` commutes with
  `a`, `b` and `c`, then `Φ(b, c) exp (s (a + c)) Φ(a, b) = exp (s c) Φ(a, c) exp (s a)` for
  `s = π i` and for `s = -π i`.
-/

namespace KZAssociator

open Filter Topology

namespace Hexagon

/-- A point with real part less than one half is closer to `0` than to `1`. -/
theorem norm_lt_norm_one_sub {z : ℂ} (h : z.re < 2⁻¹) : ‖z‖ < ‖1 - z‖ := by
  have h1 : ‖z‖ ^ 2 < ‖1 - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- A point with real part greater than one half is closer to `1` than to `0`. -/
theorem norm_one_sub_lt_norm {z : ℂ} (h : 2⁻¹ < z.re) : ‖1 - z‖ < ‖z‖ := by
  have h1 : ‖1 - z‖ ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- A point whose imaginary part has absolute value greater than one has norm greater than
one. -/
theorem one_lt_norm_of_one_lt_abs_im {z : ℂ} (h : 1 < |z.im|) : 1 < ‖z‖ :=
  lt_of_lt_of_le h (Complex.abs_im_le_norm z)

/-- A point whose squared real and imaginary parts add up to less than one has norm less than
one. -/
theorem norm_lt_one_of_sq {z : ℂ} (h : z.re * z.re + z.im * z.im < 1) : ‖z‖ < 1 := by
  have h1 : ‖z‖ ^ 2 < 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
    exact h
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1

/-- A point with nonzero imaginary part is not `0`. -/
theorem ne_zero_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun h0 => h (by rw [h0]; rfl)

/-- A point with nonzero imaginary part is not `1`. -/
theorem ne_one_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) : z ≠ 1 := fun h0 => h (by rw [h0]; rfl)

/-- The imaginary part of the inverse of a point of the upper half plane is negative. -/
theorem inv_im_neg {z : ℂ} (h : 0 < z.im) : (z⁻¹).im < 0 := by
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 h)
    (Complex.normSq_pos.2 (ne_zero_of_im_ne_zero h.ne'))

/-- The imaginary part of `1 / (1 - z)` is positive for `z` in the upper half plane. -/
theorem inv_one_sub_im_pos {z : ℂ} (h : 0 < z.im) : 0 < ((1 - z)⁻¹).im := by
  rw [Complex.inv_im]
  have h1 : (1 - z).im = -z.im := by simp
  have h2 : (1 - z) ≠ 0 := ne_zero_of_im_ne_zero (by rw [h1]; exact (neg_lt_zero.2 h).ne)
  rw [h1, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 h2)

/-- `1 - 1 / z` has norm less than one when the real part of `z` is greater than one half. -/
theorem norm_one_sub_inv_lt_one {z : ℂ} (h : 2⁻¹ < z.re) : ‖1 - z⁻¹‖ < 1 := by
  have hz : z ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at h
    exact absurd h (by norm_num)
  have e : 1 - z⁻¹ = -((1 - z) * z⁻¹) := by
    field_simp
    ring
  rw [e, norm_neg, norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 hz)]
  exact norm_one_sub_lt_norm h

/-- `1 - 1 / (1 - z)` has norm less than one when the real part of `z` is less than one
half. -/
theorem norm_one_sub_inv_one_sub_lt_one {z : ℂ} (h : z.re < 2⁻¹) : ‖1 - (1 - z)⁻¹‖ < 1 := by
  have h1 : (1 - z) ≠ 0 := fun h0 => by
    have h2 : (1 - z).re = 0 := by rw [h0, Complex.zero_re]
    rw [Complex.sub_re, Complex.one_re] at h2
    have h3 : z.re = 1 := by linarith
    rw [h3] at h
    exact absurd h (by norm_num)
  have e : 1 - (1 - z)⁻¹ = -(z * (1 - z)⁻¹) := by
    field_simp
    ring
  rw [e, norm_neg, norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 h1)]
  exact norm_lt_norm_one_sub h

/-- The inverse of a point of norm greater than one has norm less than one. -/
theorem norm_inv_lt_one {z : ℂ} (h : 1 < ‖z‖) : ‖z⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ h

/-- The map `z ↦ 1 / (1 - z)` applied to `1 - 1 / z` gives back `z`. -/
theorem inv_one_sub_one_sub_inv (z : ℂ) : (1 - (1 - z⁻¹))⁻¹ = z := by
  rw [sub_sub_cancel, inv_inv]

/-- The map `z ↦ 1 / (1 - z)` applied twice is `z ↦ 1 - 1 / z`. -/
theorem inv_one_sub_inv_one_sub {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    (1 - (1 - z)⁻¹)⁻¹ = 1 - z⁻¹ := by
  have h2 : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e : 1 - (1 - z)⁻¹ = -(z * (1 - z)⁻¹) := by
    field_simp
    ring
  rw [e, inv_neg, mul_inv, inv_inv]
  field_simp
  ring

/-- For `z` in the upper half plane the principal logarithm of `1 - 1 / (1 - z) = -z / (1 - z)`
is `log z - log (1 - z) - π i`. -/
theorem log_one_sub_inv_one_sub {z : ℂ} (h : 0 < z.im) :
    Complex.log (1 - (1 - z)⁻¹) =
      Complex.log z - Complex.log (1 - z) - Real.pi * Complex.I := by
  have hz0 : z ≠ 0 := ne_zero_of_im_ne_zero h.ne'
  have h1im : (1 - z).im < 0 := by simpa using h
  have h1 : (1 - z) ≠ 0 := ne_zero_of_im_ne_zero h1im.ne
  have e : 1 - (1 - z)⁻¹ = -z * (1 - z)⁻¹ := by
    field_simp
    ring
  have harg1 : Complex.arg (-z) = Complex.arg z - Real.pi :=
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos h
  have hargz : 0 < Complex.arg z := by
    rcases (Complex.arg_nonneg_iff.2 h.le).lt_or_eq with h2 | h2
    · exact h2
    · exact absurd (Complex.arg_eq_zero_iff.1 h2.symm).2 h.ne'
  have harg2 : Complex.arg (1 - z) < 0 := Complex.arg_neg_iff.2 h1im
  have harg3 : Complex.arg (1 - z) ≠ Real.pi := fun h3 => by
    linarith [Real.pi_pos]
  have harg4 : Complex.arg ((1 - z)⁻¹) = -Complex.arg (1 - z) := by
    rw [Complex.arg_inv, if_neg harg3]
  have hlog1 : Complex.log (-z) = Complex.log z - Real.pi * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, harg1]
  rw [e, Complex.log_mul (neg_ne_zero.2 hz0) (inv_ne_zero h1) ?_, Complex.log_inv _ harg3, hlog1]
  · ring
  · rw [harg1, harg4]
    constructor
    · linarith [Complex.neg_pi_lt_arg z, Complex.arg_le_pi z]
    · linarith [Complex.neg_pi_lt_arg (1 - z), Complex.arg_le_pi z]

/-- The derivative of `z ↦ 1 / (1 - z)`. -/
theorem hasDerivAt_inv_one_sub {z : ℂ} (h : z ≠ 1) :
    HasDerivAt (fun y : ℂ => (1 - y)⁻¹) ((1 - z)⁻¹ ^ 2) z := by
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h2 := ((hasDerivAt_id z).const_sub 1).inv h1
  have e : -(-1 : ℂ) / (1 - z) ^ 2 = (1 - z)⁻¹ ^ 2 := by
    field_simp
  rw [← e]
  exact h2

/-- The derivative of `z ↦ 1 - 1 / z`. -/
theorem hasDerivAt_one_sub_inv {z : ℂ} (h : z ≠ 0) :
    HasDerivAt (fun y : ℂ => 1 - y⁻¹) (z⁻¹ ^ 2) z := by
  have h2 := ((hasDerivAt_id z).inv h).const_sub 1
  have e : -(-(1 : ℂ) / z ^ 2) = z⁻¹ ^ 2 := by
    field_simp
  rw [← e]
  exact h2

/-- The part of the unit disc in the upper half plane to the left of the line of real part one
half: a neighbourhood of the singular point `0` inside the upper half plane. -/
def cornerDomain : Set ℂ :=
  {w | ‖w‖ < 1 ∧ w.re < 2⁻¹ ∧ 0 < w.im}

/-- The domain at `0` is open. -/
theorem isOpen_cornerDomain : IsOpen cornerDomain :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))

/-- The domain at `0` is convex. -/
theorem convex_cornerDomain : Convex ℝ cornerDomain := by
  have h : cornerDomain = Metric.ball (0 : ℂ) 1 ∩ ({c : ℂ | c.re < 2⁻¹} ∩ {c : ℂ | 0 < c.im}) := by
    ext z
    simp [cornerDomain]
  rw [h]
  exact (convex_ball _ _).inter ((convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt _))

/-- Points of the domain lie in the cut unit disc. -/
theorem mem_slitPlane_of_mem_cornerDomain {w : ℂ} (hw : w ∈ cornerDomain) :
    w ∈ Complex.slitPlane ∧ ‖w‖ < 1 :=
  ⟨Complex.mem_slitPlane_iff.2 (Or.inr hw.2.2.ne'), hw.1⟩

/-- `0` is a limit point of the domain. -/
theorem nhdsWithin_cornerDomain_zero_neBot : (𝓝[cornerDomain] (0 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun t : ℝ => (t : ℂ) * Complex.I :=
      Complex.continuous_ofReal.mul continuous_const
    have := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto h1 ?_
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  refine h2.mono fun t ht => ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  · simp
  · simpa using ht.1

/-- The map `z ↦ 1 - 1 / z` carries the part of the unit disc around `1` in the upper half
plane to the right of the line of real part one half into the domain at `0`. -/
theorem one_sub_inv_mem_cornerDomain {z : ℂ} (h1 : 2⁻¹ < z.re) (h2 : ‖z - 1‖ < 1)
    (h3 : 0 < z.im) : 1 - z⁻¹ ∈ cornerDomain := by
  refine ⟨norm_one_sub_inv_lt_one h1, ?_, ?_⟩
  · have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 (ne_zero_of_im_ne_zero h3.ne')
    have h4 : Complex.normSq z < 2 * z.re := by
      have h5 : ‖z - 1‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      rw [Complex.sq_norm, Complex.normSq_apply] at h5
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h5
      rw [Complex.normSq_apply]
      nlinarith
    simp only [Complex.sub_re, Complex.one_re, Complex.inv_re]
    rw [sub_lt_comm, lt_div_iff₀ hn]
    linarith
  · simp only [Complex.sub_im, Complex.one_im, zero_sub]
    exact neg_pos.2 (inv_im_neg h3)

/-- The map `z ↦ 1 / (1 - z)` carries the points of the upper half plane outside the two unit
discs around `0` and `1` into the domain at `0`. -/
theorem inv_one_sub_mem_cornerDomain {z : ℂ} (h1 : 1 < ‖1 - z‖) (h2 : 1 < ‖z‖)
    (h3 : 0 < z.im) : (1 - z)⁻¹ ∈ cornerDomain := by
  refine ⟨norm_inv_lt_one h1, ?_, inv_one_sub_im_pos h3⟩
  have hne : (1 - z) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h1
    exact absurd h1 (by norm_num)
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 hne
  rw [Complex.inv_re, div_lt_iff₀ hn]
  have h4 : 1 < Complex.normSq z := by
    have h5 : (1 : ℝ) ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ h2 zero_le_one two_ne_zero
    rwa [one_pow, Complex.sq_norm] at h5
  rw [Complex.normSq_apply] at h4 ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

/-- The map `z ↦ 1 - 1 / z` carries the points of norm greater than one to the right of the
line of real part one half into the domain between the singular points. -/
theorem one_sub_inv_mem_lens {z : ℂ} (h1 : 2⁻¹ < z.re) (h2 : 1 < ‖z‖) : 1 - z⁻¹ ∈ lens :=
  ⟨norm_one_sub_inv_lt_one h1, by
    rw [sub_sub_cancel_left, norm_neg]
    exact norm_inv_lt_one h2⟩

/-- The map `z ↦ 1 / (1 - z)` carries the points at distance greater than one from `1` to the
left of the line of real part one half into the domain between the singular points. -/
theorem inv_one_sub_mem_lens {z : ℂ} (h1 : z.re < 2⁻¹) (h2 : 1 < ‖1 - z‖) :
    (1 - z)⁻¹ ∈ lens :=
  ⟨norm_inv_lt_one h2, by
    rw [← norm_neg, neg_sub]
    exact norm_one_sub_inv_one_sub_lt_one h1⟩

end Hexagon

open Hexagon

section Pullback

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- For `a + b + c = 0` the coefficient of the reduced Knizhnik–Zamolodchikov equation with
residues `c`, `a` pulls back under `z ↦ 1 / (1 - z)` to the coefficient with residues `a`,
`b`. -/
theorem smul_kzOmega_inv_one_sub (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) : ((1 - z)⁻¹ ^ 2) • kzOmega c a ((1 - z)⁻¹) = kzOmega a b z := by
  have hc : c = -a - b := by
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_neg, ← sub_eq_zero, ← h]
    abel
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have h2 : (z - 1) ≠ 0 := sub_ne_zero.2 hz1
  rw [kzOmega, kzOmega, hc, map_sub, map_neg, inv_inv]
  have e1 : ((1 - z)⁻¹ - 1)⁻¹ = (1 - z) * z⁻¹ := by
    have e0 : (1 - z)⁻¹ - 1 = z * (1 - z)⁻¹ := by
      field_simp
      ring
    rw [e0, mul_inv, inv_inv, mul_comm]
  rw [e1]
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

/-- For `a + b + c = 0` the coefficient of the reduced Knizhnik–Zamolodchikov equation with
residues `b`, `c` pulls back under `z ↦ 1 - 1 / z` to the coefficient with residues `a`,
`b`. -/
theorem smul_kzOmega_one_sub_inv (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) : (z⁻¹ ^ 2) • kzOmega b c (1 - z⁻¹) = kzOmega a b z := by
  have hc : c = -a - b := by
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_neg, ← sub_eq_zero, ← h]
    abel
  have h2 : (z - 1) ≠ 0 := sub_ne_zero.2 hz1
  rw [kzOmega, kzOmega, hc, map_sub, map_neg]
  have e1 : (1 - z⁻¹)⁻¹ = z * (z - 1)⁻¹ := by
    field_simp
  have e2 : (1 - z⁻¹ - 1)⁻¹ = -z := by
    rw [sub_sub_cancel_left, inv_neg, inv_inv]
  rw [e1, e2]
  match_scalars
  · field_simp
    ring
  · field_simp

/-- A solution of the equation with residues `c`, `a`, composed with `z ↦ 1 / (1 - z)`, is a
solution of the equation with residues `a`, `b`, when `a + b + c = 0`. -/
theorem DHasDerivAt.comp_inv_one_sub (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) {F : ℂ → GradedCompletion 𝒜}
    (hF : DHasDerivAt 𝒜 F (kzOmega c a ((1 - z)⁻¹) * F ((1 - z)⁻¹)) ((1 - z)⁻¹)) :
    DHasDerivAt 𝒜 (fun y => F ((1 - y)⁻¹)) (kzOmega a b z * F ((1 - z)⁻¹)) z := by
  have h1 := hF.scomp (h := fun y : ℂ => (1 - y)⁻¹) (x := z) (hasDerivAt_inv_one_sub hz1)
  rwa [← smul_mul_assoc, smul_kzOmega_inv_one_sub a b c h hz0 hz1] at h1

/-- A solution of the equation with residues `b`, `c`, composed with `z ↦ 1 - 1 / z`, is a
solution of the equation with residues `a`, `b`, when `a + b + c = 0`. -/
theorem DHasDerivAt.comp_one_sub_inv (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) {F : ℂ → GradedCompletion 𝒜}
    (hF : DHasDerivAt 𝒜 F (kzOmega b c (1 - z⁻¹) * F (1 - z⁻¹)) (1 - z⁻¹)) :
    DHasDerivAt 𝒜 (fun y => F (1 - y⁻¹)) (kzOmega a b z * F (1 - z⁻¹)) z := by
  have h1 := hF.scomp (h := fun y : ℂ => 1 - y⁻¹) (x := z) (hasDerivAt_one_sub_inv hz0)
  rwa [← smul_mul_assoc, smul_kzOmega_one_sub_inv a b c h hz0 hz1] at h1

end Pullback

section HalfMonodromy

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The solution normalised at `1` of the equation with residues `c`, `a`, composed with
`z ↦ 1 / (1 - z)`, solves the equation with residues `a`, `b` to the left of the line of real
part one half in the upper half plane, when `a + b + c = 0`. -/
theorem dHasDerivAt_kzG1_inv_one_sub (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {z : ℂ}
    (h1 : z.re < 2⁻¹) (h2 : 0 < z.im) :
    DHasDerivAt 𝒜 (fun y => kzG1 c a ((1 - y)⁻¹)) (kzOmega a b z * kzG1 c a ((1 - z)⁻¹)) z := by
  refine DHasDerivAt.comp_inv_one_sub a b c h (ne_zero_of_im_ne_zero h2.ne')
    (ne_one_of_im_ne_zero h2.ne') (dHasDerivAt_kzG1 c a ?_ (norm_one_sub_inv_one_sub_lt_one h1))
  refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
  simp only [Complex.sub_im, Complex.one_im, zero_sub]
  exact (neg_lt_zero.2 (inv_one_sub_im_pos h2)).ne

/-- **Half monodromy.** For `a + b + c = 0` and `w` near `0` in the upper half plane, the
solution normalised at `1` of the equation with residues `c`, `a`, taken at `1 / (1 - w)`, is
the solution normalised at `0` of the equation with residues `a`, `b`, taken at `w`, times
`exp (-π i a)`. -/
theorem kzG1_inv_one_sub (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {w : ℂ}
    (hw : w ∈ cornerDomain) :
    kzG1 c a ((1 - w)⁻¹) = kzG0 a b w * expS a (-(Real.pi * Complex.I)) := by
  have := nhdsWithin_cornerDomain_zero_neBot
  have hu : Tendsto (fun w : ℂ => 1 - (1 - w)⁻¹) (𝓝[cornerDomain] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun w : ℂ => 1 - (1 - w)⁻¹) 0 :=
      continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).inv₀ (by simp))
    have h2 := h1.tendsto
    simp only [sub_zero, inv_one, sub_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun w : ℂ => -Complex.log (1 - w)) (𝓝[cornerDomain] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun w : ℂ => -Complex.log (1 - w)) 0 :=
      (ContinuousAt.clog (continuousAt_const.sub continuousAt_id) (by simp)).neg
    have h2 := h1.tendsto
    simp only [sub_zero, Complex.log_one, neg_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have key := eq_solG_of_asymptotics a (wConv_const_neg b) isOpen_cornerDomain
    convex_cornerDomain.isPreconnected (fun z hz => mem_slitPlane_of_mem_cornerDomain hz)
    (G := fun w => kzG1 c a ((1 - w)⁻¹) * expS a (Real.pi * Complex.I))
    (F := fun w => solP a (fun _ => -c) (1 - (1 - w)⁻¹) * expS a (-Complex.log (1 - w)))
    (fun z hz => by
      have h1 := (dHasDerivAt_kzG1_inv_one_sub a b c h hz.2.1 hz.2.2).mul_const
        (expS a (Real.pi * Complex.I))
      rw [mul_assoc] at h1
      rw [res_const_neg b hz.1, map_smul]
      exact h1)
    (by
      have h1 := ((dTendsto_solP_zero a (wConv_const_neg c)).comp hu).mul
        (dTendsto_expS (𝒜 := 𝒜) a hlog)
      rwa [expS_zero, mul_one] at h1)
    (fun z hz => by
      show kzG0 a c (1 - (1 - z)⁻¹) * expS a (Real.pi * Complex.I) = _
      rw [kzG0, solG, log_one_sub_inv_one_sub hz.2.2, mul_assoc, mul_assoc, ← expS_add,
        ← expS_add]
      congr 2
      ring)
  have h1 := key w hw
  have h2 : kzG1 c a ((1 - w)⁻¹) = kzG1 c a ((1 - w)⁻¹) * expS a (Real.pi * Complex.I) *
      expS a (-(Real.pi * Complex.I)) := by
    rw [mul_assoc, expS_mul_neg, mul_one]
  rw [h2]
  exact congrArg (fun T => T * expS a (-(Real.pi * Complex.I))) h1

end HalfMonodromy

section GlobalSolution

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The centre `1/2 + i` of the disc of radius one on which the solutions at the three singular
points are compared. Neither `0` nor `1` lies in the open disc. -/
noncomputable def hexCentre : ℂ := ⟨2⁻¹, 1⟩

/-- The centre has norm at least one. -/
theorem one_le_norm_hexCentre : 1 ≤ ‖hexCentre‖ := by
  have h := Complex.abs_im_le_norm hexCentre
  have h1 : hexCentre.im = 1 := rfl
  rwa [h1, abs_one] at h

/-- The centre is at distance at least one from `1`. -/
theorem one_le_norm_one_sub_hexCentre : 1 ≤ ‖1 - hexCentre‖ := by
  have h := Complex.abs_im_le_norm (1 - hexCentre)
  have h1 : (1 - hexCentre).im = -1 := by
    rw [Complex.sub_im, Complex.one_im, zero_sub]
    rfl
  rwa [h1, abs_neg, abs_one] at h

/-- The Taylor coefficients at `hexCentre` of the coefficient `a / z + b / (z - 1)` of the
reduced Knizhnik–Zamolodchikov equation. -/
noncomputable def hexRho (a b : 𝒜 1) (k : ℕ) : 𝒜 1 :=
  ((-hexCentre⁻¹) ^ (k + 1)) • (-a) + (((1 - hexCentre)⁻¹) ^ (k + 1)) • (-b)

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The Taylor series at `hexCentre` has radius of convergence at least one. -/
theorem wConv_hexRho (a b : 𝒜 1) : WConv fun k => (hexRho a b k : A) := by
  have h1 : ‖-hexCentre⁻¹‖ ≤ 1 := by
    rw [norm_neg, norm_inv]
    exact inv_le_one_of_one_le₀ one_le_norm_hexCentre
  have h2 : ‖(1 - hexCentre)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ one_le_norm_one_sub_hexCentre
  exact (wConv_geometric (-(a : A)) h1).add (wConv_geometric (-(b : A)) h2)

omit [SetLike.GradedMonoid 𝒜] in
/-- The Taylor series sums to the coefficient of the equation on the open disc of radius one
around `hexCentre`. -/
theorem res_hexRho (a b : 𝒜 1) {u : ℂ} (hu : ‖u‖ < 1) :
    res (hexRho a b) u = (hexCentre + u)⁻¹ • a + (hexCentre + u - 1)⁻¹ • b := by
  have h1 : ‖-hexCentre⁻¹‖ ≤ 1 := by
    rw [norm_neg, norm_inv]
    exact inv_le_one_of_one_le₀ one_le_norm_hexCentre
  have h2 : ‖(1 - hexCentre)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ one_le_norm_one_sub_hexCentre
  have hc0 : hexCentre ≠ 0 := fun h0 => by
    have := one_le_norm_hexCentre
    rw [h0, norm_zero] at this
    exact absurd this (by norm_num)
  have hc1 : (1 - hexCentre) ≠ 0 := fun h0 => by
    have := one_le_norm_one_sub_hexCentre
    rw [h0, norm_zero] at this
    exact absurd this (by norm_num)
  have hu0 : hexCentre + u ≠ 0 := fun h0 => by
    have h3 : hexCentre = -u := eq_neg_of_add_eq_zero_left h0
    have := one_le_norm_hexCentre
    rw [h3, norm_neg] at this
    exact absurd hu (not_lt.2 this)
  have hu1 : hexCentre + u - 1 ≠ 0 := fun h0 => by
    have h3 : 1 - hexCentre = u := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
      ring
    have := one_le_norm_one_sub_hexCentre
    rw [h3] at this
    exact absurd hu (not_lt.2 this)
  apply Subtype.ext
  rw [coe_res]
  have e : (fun k => (hexRho a b k : A)) = fun k =>
      ((-hexCentre⁻¹) ^ (k + 1)) • (-(a : A)) + (((1 - hexCentre)⁻¹) ^ (k + 1)) • (-(b : A)) :=
    rfl
  rw [e, psum_add (𝒜 1) (fun i => Submodule.smul_mem _ _ (Submodule.neg_mem _ a.2))
    (wConv_geometric (-(a : A)) h1) (fun i => Submodule.smul_mem _ _ (Submodule.neg_mem _ b.2))
    (wConv_geometric (-(b : A)) h2) hu, psum_geometric _ h1 hu, psum_geometric _ h2 hu,
    Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, smul_neg, smul_neg, ← neg_smul,
    ← neg_smul]
  have eA : -(-hexCentre⁻¹ * (1 - -hexCentre⁻¹ * u)⁻¹) = (hexCentre + u)⁻¹ := by
    have e1 : 1 - -hexCentre⁻¹ * u = hexCentre⁻¹ * (hexCentre + u) := by
      field_simp
      ring
    rw [e1, mul_inv, inv_inv, neg_mul, neg_neg, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have eB : -((1 - hexCentre)⁻¹ * (1 - (1 - hexCentre)⁻¹ * u)⁻¹) = (hexCentre + u - 1)⁻¹ := by
    have e2 : 1 - (1 - hexCentre)⁻¹ * u = (1 - hexCentre)⁻¹ * (1 - hexCentre - u) := by
      field_simp
    rw [e2, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hc1, one_mul, ← inv_neg]
    congr 1
    ring
  rw [eA, eB]

/-- A solution of the reduced Knizhnik–Zamolodchikov equation on the punctured open disc of
radius one around `hexCentre`: a power series in `z - hexCentre` with constant term `1`. -/
noncomputable def hexSol (a b : 𝒜 1) (z : ℂ) : GradedCompletion 𝒜 :=
  solP 0 (hexRho a b) (z - hexCentre)

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The constant term of `hexSol` is `1`. -/
theorem component_zero_hexSol (a b : 𝒜 1) (z : ℂ) :
    GradedCompletion.component 𝒜 0 (hexSol a b z) = 1 :=
  component_zero_solP _ _ _

/-- `hexSol` solves the reduced Knizhnik–Zamolodchikov equation on the punctured open disc of
radius one around `hexCentre`. -/
theorem dHasDerivAt_hexSol (a b : 𝒜 1) {z : ℂ} (h0 : z ≠ hexCentre)
    (h1 : ‖z - hexCentre‖ < 1) :
    DHasDerivAt 𝒜 (hexSol a b) (kzOmega a b z * hexSol a b z) z := by
  have h2 := (dHasDerivAt_solP (0 : 𝒜 1) (wConv_hexRho a b) (sub_ne_zero.2 h0) h1).scomp
    (h := fun y : ℂ => y - hexCentre) (x := z) (h' := 1)
    (by simpa using (hasDerivAt_id z).sub_const hexCentre)
  rw [res_hexRho a b h1, map_zero, zero_mul, mul_zero, sub_zero, smul_zero, zero_add, one_smul,
    map_add, map_smul, map_smul, add_sub_cancel] at h2
  exact h2

/-- Transport along a solution. On an open connected part of the punctured disc around
`hexCentre` the quotient of a solution of the reduced Knizhnik–Zamolodchikov equation by the
solution `hexSol` is constant. -/
theorem inverse_hexSol_mul_eq (a b : 𝒜 1) {E : Set ℂ} (hE : IsOpen E) (hE' : IsPreconnected E)
    (hsub : ∀ z ∈ E, z ≠ hexCentre ∧ ‖z - hexCentre‖ < 1) {S : ℂ → GradedCompletion 𝒜}
    (hS : ∀ z ∈ E, DHasDerivAt 𝒜 S (kzOmega a b z * S z) z) {p q : ℂ} (hp : p ∈ E)
    (hq : q ∈ E) :
    Ring.inverse (hexSol a b p) * S p = Ring.inverse (hexSol a b q) * S q := by
  have hc := eq_mul_const_of_linear_ode hE hE' (Ω := kzOmega a b)
    (fun x _ => component_zero_kzOmega a b x)
    (fun x hx => dHasDerivAt_hexSol a b (hsub x hx).1 (hsub x hx).2) hS hp
    (c := Ring.inverse (hexSol a b p) * S p)
    (by rw [← mul_assoc, mul_inverse (component_zero_hexSol a b p), one_mul]) q hq
  rw [hc, ← mul_assoc, inverse_mul (component_zero_hexSol a b q), one_mul]

end GlobalSolution

section Relation

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The upper half of the open disc of radius one around `hexCentre`. -/
def hexDisc : Set ℂ :=
  {z | ‖z - hexCentre‖ < 1 ∧ 0 < z.im}

/-- The upper half of the disc is open. -/
theorem isOpen_hexDisc : IsOpen hexDisc :=
  (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

/-- The upper half of the disc is convex. -/
theorem convex_hexDisc : Convex ℝ hexDisc := by
  have h : hexDisc = Metric.ball hexCentre 1 ∩ {c : ℂ | 0 < c.im} := by
    ext z
    simp [hexDisc, dist_eq_norm]
  rw [h]
  exact (convex_ball _ _).inter (convex_halfSpace_im_gt _)

/-- A criterion for membership in `hexDisc` in terms of real and imaginary parts. -/
theorem mem_hexDisc_of {z : ℂ}
    (h : (z.re - 2⁻¹) * (z.re - 2⁻¹) + (z.im - 1) * (z.im - 1) < 1) (h' : 0 < z.im) :
    z ∈ hexDisc :=
  ⟨norm_lt_one_of_sq h, h'⟩

/-- Transport along a solution on the part of `hexDisc` cut out by an open convex set that
does not contain the centre. -/
theorem inverse_hexSol_mul_eq_of_convex (a b : 𝒜 1) {T : Set ℂ} (hT : IsOpen T)
    (hT' : Convex ℝ T) (hT0 : hexCentre ∉ T) {S : ℂ → GradedCompletion 𝒜}
    (hS : ∀ z ∈ hexDisc ∩ T, DHasDerivAt 𝒜 S (kzOmega a b z * S z) z) {p q : ℂ}
    (hp : p ∈ hexDisc ∩ T) (hq : q ∈ hexDisc ∩ T) :
    Ring.inverse (hexSol a b p) * S p = Ring.inverse (hexSol a b q) * S q :=
  inverse_hexSol_mul_eq a b (isOpen_hexDisc.inter hT) (convex_hexDisc.inter hT').isPreconnected
    (fun _ hz => ⟨fun h0 => hT0 (h0 ▸ hz.2), hz.1.1⟩) hS hp hq

/-- Half monodromy at the singular point `1`: for `a + b + c = 0` and `z` near `1` in the upper
half plane, the solution normalised at `1` of the equation with residues `a`, `b` is the
solution normalised at `0` of the equation with residues `b`, `c`, taken at `1 - 1 / z`, times
`exp (-π i b)`. -/
theorem kzG1_eq_kzG0_one_sub_inv (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {z : ℂ}
    (h1 : 2⁻¹ < z.re) (h2 : ‖z - 1‖ < 1) (h3 : 0 < z.im) :
    kzG1 a b z = kzG0 b c (1 - z⁻¹) * expS b (-(Real.pi * Complex.I)) := by
  have h' : (b : A) + c + a = 0 := by
    rw [← h]
    abel
  have key := kzG1_inv_one_sub b c a h' (one_sub_inv_mem_cornerDomain h1 h2 h3)
  rwa [inv_one_sub_one_sub_inv] at key

/-- Half monodromy at the singular point at infinity: for `a + b + c = 0` and `z` in the upper
half plane outside the unit discs around `0` and `1`, the solution normalised at `1` of the
equation with residues `b`, `c`, taken at `1 - 1 / z`, is the solution normalised at `0` of the
equation with residues `c`, `a`, taken at `1 / (1 - z)`, times `exp (-π i c)`. -/
theorem kzG1_one_sub_inv_eq (a b c : 𝒜 1) (h : (a : A) + b + c = 0) {z : ℂ}
    (h1 : 1 < ‖1 - z‖) (h2 : 1 < ‖z‖) (h3 : 0 < z.im) :
    kzG1 b c (1 - z⁻¹) = kzG0 c a ((1 - z)⁻¹) * expS c (-(Real.pi * Complex.I)) := by
  have h' : (c : A) + a + b = 0 := by
    rw [← h]
    abel
  have key := kzG1_inv_one_sub c a b h' (inv_one_sub_mem_cornerDomain h1 h2 h3)
  rwa [inv_one_sub_inv_one_sub (ne_zero_of_im_ne_zero h3.ne') (ne_one_of_im_ne_zero h3.ne')]
    at key

/-- **The hexagon relation for three residues with sum zero.** For `a + b + c = 0` the
associators of the three pairs and the half monodromies `exp (-π i x)` around the three
singular points multiply to `1`. -/
theorem kzPhi_hexagon_of_add_eq_zero (a b c : 𝒜 1) (h : (a : A) + b + c = 0) :
    expS a (-(Real.pi * Complex.I)) * kzPhi c a * expS c (-(Real.pi * Complex.I)) *
      kzPhi b c * expS b (-(Real.pi * Complex.I)) * kzPhi a b = 1 := by
  -- the five points where consecutive solutions are compared
  let p1 : ℂ := ⟨2⁻¹, 2⁻¹⟩
  let p2 : ℂ := ⟨3 / 4, 2⁻¹⟩
  let p3 : ℂ := ⟨3 / 4, 3 / 2⟩
  let p5 : ℂ := ⟨4⁻¹, 3 / 2⟩
  let p6 : ℂ := ⟨4⁻¹, 2⁻¹⟩
  have hp1 : p1 ∈ hexDisc := mem_hexDisc_of (by norm_num [p1]) (by norm_num [p1])
  have hp2 : p2 ∈ hexDisc := mem_hexDisc_of (by norm_num [p2]) (by norm_num [p2])
  have hp3 : p3 ∈ hexDisc := mem_hexDisc_of (by norm_num [p3]) (by norm_num [p3])
  have hp5 : p5 ∈ hexDisc := mem_hexDisc_of (by norm_num [p5]) (by norm_num [p5])
  have hp6 : p6 ∈ hexDisc := mem_hexDisc_of (by norm_num [p6]) (by norm_num [p6])
  have hp1n : ‖p1‖ < 1 := norm_lt_one_of_sq (by norm_num [p1])
  have hp1n' : ‖p1 - 1‖ < 1 := norm_lt_one_of_sq (by norm_num [p1])
  have hp2n' : ‖p2 - 1‖ < 1 := norm_lt_one_of_sq (by norm_num [p2])
  have hp6n : ‖p6‖ < 1 := norm_lt_one_of_sq (by norm_num [p6])
  have hp3n : 1 < ‖p3‖ := one_lt_norm_of_one_lt_abs_im (by norm_num [p3])
  have hp3n' : 1 < ‖1 - p3‖ := one_lt_norm_of_one_lt_abs_im (by norm_num [p3])
  have hp5n' : 1 < ‖1 - p5‖ := one_lt_norm_of_one_lt_abs_im (by norm_num [p5])
  have hc0 : ¬ ‖hexCentre‖ < 1 := not_lt.2 one_le_norm_hexCentre
  have hc1 : ¬ ‖hexCentre - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact not_lt.2 one_le_norm_one_sub_hexCentre
  -- the five solutions on their parts of the disc
  have hS1 : ∀ z ∈ hexDisc ∩ {z : ℂ | ‖z‖ < 1},
      DHasDerivAt 𝒜 (kzG0 a b) (kzOmega a b z * kzG0 a b z) z := fun z hz =>
    dHasDerivAt_kzG0 a b (Complex.mem_slitPlane_iff.2 (Or.inr hz.1.2.ne')) hz.2
  have hS2 : ∀ z ∈ hexDisc ∩ {z : ℂ | ‖z - 1‖ < 1},
      DHasDerivAt 𝒜 (kzG1 a b) (kzOmega a b z * kzG1 a b z) z := fun z hz => by
    refine dHasDerivAt_kzG1 a b (Complex.mem_slitPlane_iff.2 (Or.inr ?_)) ?_
    · simp only [Complex.sub_im, Complex.one_im, zero_sub]
      exact (neg_lt_zero.2 hz.1.2).ne
    · rw [norm_sub_rev]
      exact hz.2
  have hS3 : ∀ z ∈ hexDisc ∩ {z : ℂ | 2⁻¹ < z.re},
      DHasDerivAt 𝒜 (fun y => kzG0 b c (1 - y⁻¹)) (kzOmega a b z * kzG0 b c (1 - z⁻¹)) z :=
    fun z hz => by
      refine DHasDerivAt.comp_one_sub_inv a b c h (ne_zero_of_im_ne_zero hz.1.2.ne')
        (ne_one_of_im_ne_zero hz.1.2.ne')
        (dHasDerivAt_kzG0 b c (Complex.mem_slitPlane_iff.2 (Or.inr ?_))
          (norm_one_sub_inv_lt_one hz.2))
      simp only [Complex.sub_im, Complex.one_im, zero_sub]
      exact (neg_pos.2 (inv_im_neg hz.1.2)).ne'
  have hS5 : ∀ z ∈ hexDisc ∩ {z : ℂ | 1 < z.im},
      DHasDerivAt 𝒜 (fun y => kzG0 c a ((1 - y)⁻¹)) (kzOmega a b z * kzG0 c a ((1 - z)⁻¹)) z :=
    fun z hz => by
      refine DHasDerivAt.comp_inv_one_sub a b c h (ne_zero_of_im_ne_zero hz.1.2.ne')
        (ne_one_of_im_ne_zero hz.1.2.ne')
        (dHasDerivAt_kzG0 c a (Complex.mem_slitPlane_iff.2
          (Or.inr (inv_one_sub_im_pos hz.1.2).ne')) (norm_inv_lt_one ?_))
      refine one_lt_norm_of_one_lt_abs_im ?_
      have h1 : (1 - z).im = -z.im := by simp
      rw [h1, abs_neg]
      exact lt_of_lt_of_le hz.2 (le_abs_self _)
  have hS6 : ∀ z ∈ hexDisc ∩ {z : ℂ | z.re < 2⁻¹},
      DHasDerivAt 𝒜 (fun y => kzG1 c a ((1 - y)⁻¹)) (kzOmega a b z * kzG1 c a ((1 - z)⁻¹)) z :=
    fun z hz => dHasDerivAt_kzG1_inv_one_sub a b c h hz.2 hz.1.2
  -- transport of the five solutions
  have t1 := inverse_hexSol_mul_eq_of_convex a b (T := {z : ℂ | ‖z‖ < 1})
    (isOpen_lt continuous_norm continuous_const) (by
      have e : {z : ℂ | ‖z‖ < 1} = Metric.ball (0 : ℂ) 1 := by
        ext z
        simp
      rw [e]
      exact convex_ball _ _) hc0 hS1 (p := p6) (q := p1) ⟨hp6, hp6n⟩ ⟨hp1, hp1n⟩
  have t2 := inverse_hexSol_mul_eq_of_convex a b (T := {z : ℂ | ‖z - 1‖ < 1})
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const) (by
      have e : {z : ℂ | ‖z - 1‖ < 1} = Metric.ball (1 : ℂ) 1 := by
        ext z
        simp [dist_eq_norm]
      rw [e]
      exact convex_ball _ _) hc1 hS2 (p := p1) (q := p2) ⟨hp1, hp1n'⟩ ⟨hp2, hp2n'⟩
  have t3 := inverse_hexSol_mul_eq_of_convex a b (T := {z : ℂ | 2⁻¹ < z.re})
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt _)
    (fun h0 : (2⁻¹ : ℝ) < hexCentre.re => lt_irrefl _ h0) hS3 (p := p2) (q := p3)
    ⟨hp2, by norm_num [p2]⟩ ⟨hp3, by norm_num [p3]⟩
  have t5 := inverse_hexSol_mul_eq_of_convex a b (T := {z : ℂ | 1 < z.im})
    (isOpen_lt continuous_const Complex.continuous_im) (convex_halfSpace_im_gt _)
    (fun h0 : (1 : ℝ) < hexCentre.im => lt_irrefl _ h0) hS5 (p := p3) (q := p5)
    ⟨hp3, by norm_num [p3]⟩ ⟨hp5, by norm_num [p5]⟩
  have t6 := inverse_hexSol_mul_eq_of_convex a b (T := {z : ℂ | z.re < 2⁻¹})
    (isOpen_lt Complex.continuous_re continuous_const) (convex_halfSpace_re_lt _)
    (fun h0 : hexCentre.re < (2⁻¹ : ℝ) => lt_irrefl _ h0) hS6 (p := p5) (q := p6)
    ⟨hp5, by norm_num [p5]⟩ ⟨hp6, by norm_num [p6]⟩
  -- the relations between consecutive solutions at the points
  have r12 : kzG0 a b p1 = kzG1 a b p1 * kzPhi a b := kzG0_eq_kzG1_mul_kzPhi a b ⟨hp1n, hp1n'⟩
  have r23 : kzG1 a b p2 = kzG0 b c (1 - p2⁻¹) * expS b (-(Real.pi * Complex.I)) :=
    kzG1_eq_kzG0_one_sub_inv a b c h (by norm_num [p2]) hp2n' hp2.2
  have r34 : kzG0 b c (1 - p3⁻¹) = kzG1 b c (1 - p3⁻¹) * kzPhi b c :=
    kzG0_eq_kzG1_mul_kzPhi b c (one_sub_inv_mem_lens (by norm_num [p3]) hp3n)
  have r45 : kzG1 b c (1 - p3⁻¹) = kzG0 c a ((1 - p3)⁻¹) * expS c (-(Real.pi * Complex.I)) :=
    kzG1_one_sub_inv_eq a b c h hp3n' hp3n hp3.2
  have r56 : kzG0 c a ((1 - p5)⁻¹) = kzG1 c a ((1 - p5)⁻¹) * kzPhi c a :=
    kzG0_eq_kzG1_mul_kzPhi c a (inv_one_sub_mem_lens (by norm_num [p5]) hp5n')
  have r61 : kzG1 c a ((1 - p6)⁻¹) = kzG0 a b p6 * expS a (-(Real.pi * Complex.I)) :=
    kzG1_inv_one_sub a b c h ⟨hp6n, by norm_num [p6], hp6.2⟩
  -- going once around
  have chain : Ring.inverse (hexSol a b p1) * kzG0 a b p1 =
      Ring.inverse (hexSol a b p1) * kzG0 a b p1 * (expS a (-(Real.pi * Complex.I)) *
        kzPhi c a * expS c (-(Real.pi * Complex.I)) * kzPhi b c *
        expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by
    calc Ring.inverse (hexSol a b p1) * kzG0 a b p1
        = Ring.inverse (hexSol a b p1) * kzG1 a b p1 * kzPhi a b := by
          rw [r12, mul_assoc]
      _ = Ring.inverse (hexSol a b p2) * kzG1 a b p2 * kzPhi a b := by rw [t2]
      _ = Ring.inverse (hexSol a b p2) * kzG0 b c (1 - p2⁻¹) *
            (expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by
          rw [r23]
          simp only [mul_assoc]
      _ = Ring.inverse (hexSol a b p3) * kzG0 b c (1 - p3⁻¹) *
            (expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by rw [t3]
      _ = Ring.inverse (hexSol a b p3) * kzG0 c a ((1 - p3)⁻¹) *
            (expS c (-(Real.pi * Complex.I)) * kzPhi b c *
              expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by
          rw [r34, r45]
          simp only [mul_assoc]
      _ = Ring.inverse (hexSol a b p5) * kzG0 c a ((1 - p5)⁻¹) *
            (expS c (-(Real.pi * Complex.I)) * kzPhi b c *
              expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by rw [t5]
      _ = Ring.inverse (hexSol a b p5) * kzG1 c a ((1 - p5)⁻¹) *
            (kzPhi c a * expS c (-(Real.pi * Complex.I)) * kzPhi b c *
              expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by
          rw [r56]
          simp only [mul_assoc]
      _ = Ring.inverse (hexSol a b p6) * kzG1 c a ((1 - p6)⁻¹) *
            (kzPhi c a * expS c (-(Real.pi * Complex.I)) * kzPhi b c *
              expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by rw [t6]
      _ = Ring.inverse (hexSol a b p6) * kzG0 a b p6 *
            (expS a (-(Real.pi * Complex.I)) * kzPhi c a * expS c (-(Real.pi * Complex.I)) *
              kzPhi b c * expS b (-(Real.pi * Complex.I)) * kzPhi a b) := by
          rw [r61]
          simp only [mul_assoc]
      _ = _ := by rw [t1]
  have hr0 : GradedCompletion.component 𝒜 0 (Ring.inverse (hexSol a b p1) * kzG0 a b p1) = 1 := by
    rw [GradedCompletion.component_zero_mul,
      component_zero_inverse (component_zero_hexSol a b p1), component_zero_kzG0, mul_one]
  refine mul_left_cancel_of_component_zero hr0 ?_
  rw [mul_one]
  exact chain.symm

/-- **The hexagon relation of the Knizhnik–Zamolodchikov associator**, with the positive half
turns: if `a + b + c` commutes with `a`, `b` and `c`, then
`Φ(b, c) exp (π i (a + c)) Φ(a, b) = exp (π i c) Φ(a, c) exp (π i a)`. -/
theorem kzPhi_hexagon (a b c : 𝒜 1) (ha : Commute ((a : A) + b + c) a)
    (hb : Commute ((a : A) + b + c) b) (hc : Commute ((a : A) + b + c) c) :
    kzPhi b c * expS (a + c) (Real.pi * Complex.I) * kzPhi a b =
      expS c (Real.pi * Complex.I) * kzPhi a c * expS a (Real.pi * Complex.I) := by
  -- shift `b` by the central element so that the three residues add up to zero
  let g : 𝒜 1 := -(a + b + c)
  have hga : (g : A) * a = a * g := ha.neg_left.eq
  have hgb : (g : A) * b = b * g := hb.neg_left.eq
  have hgc : (g : A) * c = c * g := hc.neg_left.eq
  have h0 : (a : A) + ((b + g : 𝒜 1) : A) + c = 0 := by
    show (a : A) + ((b : A) + -((a : A) + b + c)) + c = 0
    abel
  have hbg : b + g = -(a + c) := by
    apply Subtype.ext
    show (b : A) + -((a : A) + b + c) = -((a : A) + c)
    abel
  have key := kzPhi_hexagon_of_add_eq_zero a (b + g) c h0
  rw [kzPhi_add_left b c g hgb hgc, kzPhi_add_right a b g hga hgb, hbg, expS_neg_left,
    neg_neg] at key
  have hinv : expS c (Real.pi * Complex.I) * kzPhi a c * expS a (Real.pi * Complex.I) *
      (expS a (-(Real.pi * Complex.I)) * kzPhi c a * expS c (-(Real.pi * Complex.I))) = 1 := by
    calc expS c (Real.pi * Complex.I) * kzPhi a c * expS a (Real.pi * Complex.I) *
          (expS a (-(Real.pi * Complex.I)) * kzPhi c a * expS c (-(Real.pi * Complex.I)))
        = expS c (Real.pi * Complex.I) * (kzPhi a c * (expS a (Real.pi * Complex.I) *
            expS a (-(Real.pi * Complex.I))) * kzPhi c a) *
            expS c (-(Real.pi * Complex.I)) := by simp only [mul_assoc]
      _ = 1 := by rw [expS_mul_neg, mul_one, kzPhi_swap_mul c a, mul_one, expS_mul_neg]
  calc kzPhi b c * expS (a + c) (Real.pi * Complex.I) * kzPhi a b
      = expS c (Real.pi * Complex.I) * kzPhi a c * expS a (Real.pi * Complex.I) *
          (expS a (-(Real.pi * Complex.I)) * kzPhi c a * expS c (-(Real.pi * Complex.I))) *
          (kzPhi b c * expS (a + c) (Real.pi * Complex.I) * kzPhi a b) := by
        rw [hinv, one_mul]
    _ = expS c (Real.pi * Complex.I) * kzPhi a c * expS a (Real.pi * Complex.I) *
          (expS a (-(Real.pi * Complex.I)) * kzPhi c a * expS c (-(Real.pi * Complex.I)) *
            kzPhi b c * expS (a + c) (Real.pi * Complex.I) * kzPhi a b) := by
        simp only [mul_assoc]
    _ = expS c (Real.pi * Complex.I) * kzPhi a c * expS a (Real.pi * Complex.I) := by
        rw [key, mul_one]

/-- **The hexagon relation of the Knizhnik–Zamolodchikov associator**, with the negative half
turns: if `a + b + c` commutes with `a`, `b` and `c`, then
`Φ(b, c) exp (-π i (a + c)) Φ(a, b) = exp (-π i c) Φ(a, c) exp (-π i a)`. -/
theorem kzPhi_hexagon_inv (a b c : 𝒜 1) (ha : Commute ((a : A) + b + c) a)
    (hb : Commute ((a : A) + b + c) b) (hc : Commute ((a : A) + b + c) c) :
    kzPhi b c * expS (a + c) (-(Real.pi * Complex.I)) * kzPhi a b =
      expS c (-(Real.pi * Complex.I)) * kzPhi a c * expS a (-(Real.pi * Complex.I)) := by
  have e : (c : A) + b + a = (a : A) + b + c := by abel
  have key := kzPhi_hexagon c b a (by rw [e]; exact hc) (by rw [e]; exact hb)
    (by rw [e]; exact ha)
  rw [add_comm c a] at key
  -- the left hand side is the inverse of the left hand side of `key`, and likewise on the right
  have hl : kzPhi b c * expS (a + c) (-(Real.pi * Complex.I)) * kzPhi a b *
      (kzPhi b a * expS (a + c) (Real.pi * Complex.I) * kzPhi c b) = 1 := by
    calc kzPhi b c * expS (a + c) (-(Real.pi * Complex.I)) * kzPhi a b *
          (kzPhi b a * expS (a + c) (Real.pi * Complex.I) * kzPhi c b)
        = kzPhi b c * (expS (a + c) (-(Real.pi * Complex.I)) * (kzPhi a b * kzPhi b a) *
            expS (a + c) (Real.pi * Complex.I)) * kzPhi c b := by simp only [mul_assoc]
      _ = 1 := by rw [kzPhi_swap_mul b a, mul_one, expS_neg_mul, mul_one, kzPhi_swap_mul c b]
  have hr : expS a (Real.pi * Complex.I) * kzPhi c a * expS c (Real.pi * Complex.I) *
      (expS c (-(Real.pi * Complex.I)) * kzPhi a c * expS a (-(Real.pi * Complex.I))) = 1 := by
    calc expS a (Real.pi * Complex.I) * kzPhi c a * expS c (Real.pi * Complex.I) *
          (expS c (-(Real.pi * Complex.I)) * kzPhi a c * expS a (-(Real.pi * Complex.I)))
        = expS a (Real.pi * Complex.I) * (kzPhi c a * (expS c (Real.pi * Complex.I) *
            expS c (-(Real.pi * Complex.I))) * kzPhi a c) *
            expS a (-(Real.pi * Complex.I)) := by simp only [mul_assoc]
      _ = 1 := by rw [expS_mul_neg, mul_one, kzPhi_swap_mul a c, mul_one, expS_mul_neg]
  calc kzPhi b c * expS (a + c) (-(Real.pi * Complex.I)) * kzPhi a b
      = kzPhi b c * expS (a + c) (-(Real.pi * Complex.I)) * kzPhi a b *
          (expS a (Real.pi * Complex.I) * kzPhi c a * expS c (Real.pi * Complex.I) *
            (expS c (-(Real.pi * Complex.I)) * kzPhi a c * expS a (-(Real.pi * Complex.I)))) := by
        rw [hr, mul_one]
    _ = kzPhi b c * expS (a + c) (-(Real.pi * Complex.I)) * kzPhi a b *
          (kzPhi b a * expS (a + c) (Real.pi * Complex.I) * kzPhi c b) *
            (expS c (-(Real.pi * Complex.I)) * kzPhi a c * expS a (-(Real.pi * Complex.I))) := by
        rw [key]
        simp only [mul_assoc]
    _ = expS c (-(Real.pi * Complex.I)) * kzPhi a c * expS a (-(Real.pi * Complex.I)) := by
        rw [hl, one_mul]

end Relation

end KZAssociator
