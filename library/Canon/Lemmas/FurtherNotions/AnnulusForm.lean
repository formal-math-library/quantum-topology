/-
The form `C` on the mirror curve of a torus-knot brane and the annulus potential.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.AnnulusForm

/-!
# The annulus potential and the form `C` on the mirror curve

On a curve with coordinate `U` and a function `x` the form `C` is
`-(∂/∂x₁ + ∂/∂x₂) (ω / (dx₁ dx₂)) dx₁ dx₂` for the bidifferential `ω = dU₁ dU₂ / (U₁ - U₂)²`.
On the mirror curve of a torus-knot brane, with `x = -log X`, it is a sum of products of
differentials with a double pole at one ramification point each, so it has no pole on the diagonal.
The annulus potential is the function with `(η₁ ∂₁ + η₂ ∂₂) W = Q ∫∫ C` and no constant term.

## Main definition

* `FurtherNotions.AnnulusForm.form`: the form `C` in the coordinate `U`.

## Main results

* `FurtherNotions.AnnulusForm.form_eq_add`: the form as a sum over the two ramification points.
* `FurtherNotions.AnnulusForm.form_mul_deriv`: its pullback along a coordinate `η` with `X = η^Q`.
* `FurtherNotions.AnnulusForm.eventually_hasDerivAt_annulusPotential`: the equation of the annulus
  potential.
-/

noncomputable section

namespace FurtherNotions.AnnulusForm

open Filter GromovWitten.TorusKnotBrane TopologicalRecursion FurtherTheory.TorusKnotBrane
open scoped Topology

/-- The quotient `ω / (dx₁ dx₂)` of the bidifferential `ω = dU₁ dU₂ / (U₁ - U₂)²` at two points of a
curve with coordinate `U`, where `dx` is the derivative of `x` in `U`. -/
def ratio (dx : ℂ → ℂ) (u v : ℂ) : ℂ :=
  1 / ((u - v) ^ 2 * (dx u * dx v))

/-- The form `C = -(∂/∂x₁ + ∂/∂x₂) (ω / (dx₁ dx₂)) dx₁ dx₂` in the coordinate `U`. -/
def form (dx : ℂ → ℂ) (u v : ℂ) : ℂ :=
  -(deriv (fun t => ratio dx t v) u / dx u + deriv (fun t => ratio dx u t) v / dx v) *
    (dx u * dx v)

/-- The form in terms of the function `h = 1 / dx`. -/
theorem form_eq {dx h : ℂ → ℂ} {u v a b : ℂ} (huv : u ≠ v) (hu : h u ≠ 0) (hv : h v ≠ 0)
    (hdu : ∀ᶠ t in 𝓝 u, dx t = 1 / h t) (hdv : ∀ᶠ t in 𝓝 v, dx t = 1 / h t)
    (ha : HasDerivAt h a u) (hb : HasDerivAt h b v) :
    form dx u v = 2 * (h u - h v) / (u - v) ^ 3 - (a + b) / (u - v) ^ 2 := by
  have huv' := sub_ne_zero.2 huv
  have h1 : HasDerivAt (fun t => ratio dx t v)
      (((a * h v) * (u - v) ^ 2 - h u * h v * (2 * (u - v))) / ((u - v) ^ 2) ^ 2) u := by
    have h := (ha.mul_const (h v)).fun_div (((hasDerivAt_id u).sub_const v).fun_pow 2)
      (pow_ne_zero 2 huv')
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [hdu] with t ht
    rw [ratio, ht, hdv.self_of_nhds]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  have h2 : HasDerivAt (fun t => ratio dx u t)
      (((h u * b) * (u - v) ^ 2 - h u * h v * -(2 * (u - v))) / ((u - v) ^ 2) ^ 2) v := by
    have h := (hb.const_mul (h u)).fun_div (((hasDerivAt_id v).const_sub u).fun_pow 2)
      (pow_ne_zero 2 huv')
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [hdv] with t ht
    rw [ratio, ht, hdu.self_of_nhds]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [form, h1.deriv, h2.deriv, hdu.self_of_nhds, hdv.self_of_nhds]
  field_simp
  ring

/-- The derivative of `x = -log X` on the mirror curve, as a rational function. -/
theorem neg_logDeriv_mirrorX (P Q : ℤ) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0)
    (h2 : 1 + q * U ≠ 0) : -logDeriv (mirrorX P Q q) U =
      -(q * Q * U ^ 2 + (P + Q + q * (Q - P)) * U + Q) / (U * (1 + U) * (1 + q * U)) := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : HasDerivAt (mirrorV q)
      ((-1 * (1 + q * U) - -(1 + U) * (q * 1)) / (1 + q * U) ^ 2) U :=
    (((hasDerivAt_id U).const_add 1).fun_neg).fun_div
      (((hasDerivAt_id U).const_mul q).const_add 1) h2
  have hl : logDeriv (mirrorX P Q q) U = Q / U + P * logDeriv (mirrorV q) U := by
    refine (logDeriv_mul (f := fun t => t ^ Q) (g := fun t => mirrorV q t ^ P) U
      (zpow_ne_zero _ h0) (zpow_ne_zero _ hV) (differentiableAt_zpow.2 (Or.inl h0))
      (hd.differentiableAt.zpow (Or.inl hV))).trans ?_
    rw [logDeriv_zpow, logDeriv_fun_zpow hd.differentiableAt]
  have h3 : 1 + U * q ≠ 0 := by rwa [mul_comm]
  rw [hl, logDeriv_apply, hd.deriv, mirrorV]
  field_simp
  ring

/-- **The form as a sum over the ramification points**: if `a` and `b` are the two zeros of `dx` on
the mirror curve, then `C` is the sum of `dU₁ dU₂ / (x'' (c) (U₁ - c)² (U₂ - c)²)` over `c = a, b`.
So it has no pole on the diagonal. -/
theorem form_eq_add {P Q : ℤ} {q a b u v : ℂ} (hqQ : q * Q ≠ 0) (hab : a ≠ b)
    (hN : ∀ U, q * Q * U ^ 2 + (P + Q + q * (Q - P)) * U + Q = q * Q * ((U - a) * (U - b)))
    (hu : u * (1 + u) * (1 + q * u) ≠ 0) (hv : v * (1 + v) * (1 + q * v) ≠ 0)
    (ha : a * (1 + a) * (1 + q * a) ≠ 0) (hb : b * (1 + b) * (1 + q * b) ≠ 0)
    (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) (huv : u ≠ v) :
    form (fun U => -logDeriv (mirrorX P Q q) U) u v =
      1 / (deriv (fun U => -logDeriv (mirrorX P Q q) U) a * ((u - a) * (v - a)) ^ 2) +
        1 / (deriv (fun U => -logDeriv (mirrorX P Q q) U) b * ((u - b) * (v - b)) ^ 2) := by
  set dx : ℂ → ℂ := fun U => -logDeriv (mirrorX P Q q) U with hdx
  have hc : ∀ U : ℂ, ContinuousAt (fun U : ℂ => U * (1 + U) * (1 + q * U)) U := fun U => by
    fun_prop
  have hval : ∀ U, U * (1 + U) * (1 + q * U) ≠ 0 →
      dx U = -(q * Q * ((U - a) * (U - b))) / (U * (1 + U) * (1 + q * U)) := fun U hU => by
    rw [← hN, hdx]
    exact neg_logDeriv_mirrorX P Q (left_ne_zero_of_mul (left_ne_zero_of_mul hU))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hU)) (right_ne_zero_of_mul hU)
  have hab' := sub_ne_zero.2 hab
  -- the derivative of `dx` at a ramification point
  have hram : ∀ {c d : ℂ}, c * (1 + c) * (1 + q * c) ≠ 0 →
      (∀ U, (U - a) * (U - b) = (U - c) * (U - d)) →
        deriv dx c = -(q * Q * (c - d)) / (c * (1 + c) * (1 + q * c)) := fun {c d} hc0 hcd => by
    have hid := hasDerivAt_id c
    have h := (((((hid.sub_const c).fun_mul (hid.sub_const d)).const_mul (q * Q)).fun_neg).fun_div
      ((hid.fun_mul (hid.const_add 1)).fun_mul ((hid.const_mul q).const_add 1)) hc0)
    rw [(h.congr_of_eventuallyEq (((hc c).eventually_ne hc0).mono fun U hU => by
      rw [hval U hU, hcd]; rfl)).deriv]
    simp only [id, sub_self, zero_mul, mul_zero, neg_zero, sub_zero, one_mul, add_zero]
    rw [sq, mul_div_mul_right _ _ hc0]
  rw [hram ha fun U => rfl, hram hb fun U => mul_comm _ _]
  -- the partial fractions of `1 / dx`
  set k : ℂ := q * Q
  set r : ℂ := -(a * (1 + a) * (1 + q * a)) / (k * (a - b)) with hr
  set s : ℂ := (b * (1 + b) * (1 + q * b)) / (k * (a - b)) with hs
  set g : ℂ → ℂ := fun t =>
    -(1 + q + q * (a + b)) / k - q / k * t + r / (t - a) + s / (t - b) with hg
  have hpf : ∀ t, t ≠ a → t ≠ b → g t = -(t * (1 + t) * (1 + q * t)) / (k * ((t - a) * (t - b))) :=
    fun t h1 h2 => by
      have h1 := sub_ne_zero.2 h1
      have h2 := sub_ne_zero.2 h2
      simp only [hg, hr, hs]
      field_simp
      ring
  have hne : ∀ t, t * (1 + t) * (1 + q * t) ≠ 0 → t ≠ a → t ≠ b → g t ≠ 0 := fun t h h1 h2 => by
    rw [hpf t h1 h2]
    exact div_ne_zero (neg_ne_zero.2 h)
      (mul_ne_zero hqQ (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)))
  have hev : ∀ w, w * (1 + w) * (1 + q * w) ≠ 0 → w ≠ a → w ≠ b → ∀ᶠ t in 𝓝 w, dx t = 1 / g t :=
    fun w h h1 h2 => by
      filter_upwards [(hc w).eventually_ne h, eventually_ne_nhds h1, eventually_ne_nhds h2]
        with t ht h1 h2
      rw [hval t ht, hpf t h1 h2, one_div_div, div_neg, neg_div]
  have hd : ∀ w, w ≠ a → w ≠ b →
      HasDerivAt g (-(q / k) - r / (w - a) ^ 2 - s / (w - b) ^ 2) w := fun w h1 h2 => by
    have hid := hasDerivAt_id w
    have h := (((hid.const_mul (q / k)).const_sub (-(1 + q + q * (a + b)) / k)).fun_add
      (((hid.sub_const a).fun_inv (sub_ne_zero.2 h1)).const_mul r)).fun_add
        (((hid.sub_const b).fun_inv (sub_ne_zero.2 h2)).const_mul s)
    refine (h.congr_deriv ?_)
    simp only [id]
    ring
  rw [form_eq huv (hne u hu hua hub) (hne v hv hva hvb) (hev u hu hua hub) (hev v hv hva hvb)
    (hd u hua hub) (hd v hva hvb)]
  have hr' : ∀ X : ℂ, 1 / (-(k * (a - b)) / (a * (1 + a) * (1 + q * a)) * X) = r / X := fun X => by
    rw [hr, one_div, mul_inv, inv_div, div_neg, neg_div, div_eq_mul_inv _ X]
  have hs' : ∀ X : ℂ, 1 / (-(k * (b - a)) / (b * (1 + b) * (1 + q * b)) * X) = s / X := fun X => by
    rw [hs, one_div, mul_inv, inv_div, ← mul_neg, neg_sub, div_eq_mul_inv _ X]
  rw [hr', hs']
  simp only [hg]
  have e1 := sub_ne_zero.2 hua
  have e2 := sub_ne_zero.2 hub
  have e3 := sub_ne_zero.2 hva
  have e4 := sub_ne_zero.2 hvb
  have e5 := sub_ne_zero.2 huv
  generalize q / k = m
  generalize -(1 + q + q * (a + b)) / k = n
  clear_value r s
  have h1 : 2 * (r / (u - a) - r / (v - a)) / (u - v) ^ 3 +
      (r / (u - a) ^ 2 + r / (v - a) ^ 2) / (u - v) ^ 2 = r / ((u - a) * (v - a)) ^ 2 := by
    field_simp
    ring
  have h2 : 2 * (s / (u - b) - s / (v - b)) / (u - v) ^ 3 +
      (s / (u - b) ^ 2 + s / (v - b) ^ 2) / (u - v) ^ 2 = s / ((u - b) * (v - b)) ^ 2 := by
    field_simp
    ring
  have h3 : -2 * m * (u - v) / (u - v) ^ 3 + 2 * m / (u - v) ^ 2 = 0 := by
    field_simp
    ring
  rw [← h1, ← h2]
  linear_combination h3

/-- In a coordinate `η` with `X = η^Q` near `(U, V) = (0, -1)` one has `dx = -Q dη / η`. -/
theorem eventually_mul_deriv {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ} (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝 (0 : ℂ), η ≠ 0 →
      DifferentiableAt ℂ (fun U => -logDeriv (mirrorX P Q q) U) (ρ η) ∧
        -logDeriv (mirrorX P Q q) (ρ η) * (η * deriv ρ η) = -Q := by
  obtain ⟨-, han, h0, hder, hX⟩ := hρ
  have hρ0 : ∀ᶠ η in 𝓝 (0 : ℂ), η ≠ 0 → ρ η ≠ 0 := by
    have h := han.differentiableAt.hasDerivAt.eventually_ne (c := ρ 0) hder
    rwa [h0, eventually_nhdsWithin_iff] at h
  have hc : ∀ a : ℂ, ∀ᶠ η in 𝓝 (0 : ℂ), 1 + a * ρ η ≠ 0 := fun a =>
    (continuousAt_const.add (continuousAt_const.mul han.continuousAt)).eventually_ne
      (show 1 + a * ρ 0 ≠ 0 by simp [h0])
  filter_upwards [han.eventually_analyticAt, hX.eventually_nhds, hρ0, hc 1, hc q]
    with η hη hXη hU h1 h2 hne
  rw [one_mul] at h1
  have hD : ρ η * (1 + ρ η) * (1 + q * ρ η) ≠ 0 := mul_ne_zero (mul_ne_zero (hU hne) h1) h2
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun U : ℂ => U * (1 + U) * (1 + q * U)) (ρ η) := by fun_prop
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun U : ℂ =>
      -(q * (Q : ℤ) * U ^ 2 + (P + (Q : ℤ) + q * ((Q : ℤ) - P)) * U + (Q : ℤ)) /
        (U * (1 + U) * (1 + q * U))) (by fun_prop (disch := exact hD)) ?_
    filter_upwards [hcont.eventually_ne hD] with U hU
    exact neg_logDeriv_mirrorX P Q (left_ne_zero_of_mul (left_ne_zero_of_mul hU))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hU)) (right_ne_zero_of_mul hU)
  · have hV : mirrorV q (ρ η) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
    have hd : DifferentiableAt ℂ (mirrorX P Q q) (ρ η) := by
      refine DifferentiableAt.mul (differentiableAt_zpow.2 (Or.inl (hU hne)))
        (DifferentiableAt.zpow ?_ (Or.inl hV))
      unfold mirrorV
      fun_prop (disch := assumption)
    have he : (mirrorX P Q q ∘ ρ) =ᶠ[𝓝 η] fun t => t ^ Q := hXη
    have hlog : logDeriv (mirrorX P Q q) (ρ η) * deriv ρ η = Q / η := by
      rw [← logDeriv_comp hd hη.differentiableAt, logDeriv_apply, he.deriv_eq, he.eq_of_nhds,
        ← logDeriv_apply, logDeriv_pow]
    rw [neg_mul, mul_left_comm, hlog, mul_div_cancel₀ _ hne]

/-- **The pullback of the form** along a coordinate `η` with `X = η^Q` is the derivative of the
bidifferential along common scalings of `η₁` and `η₂`. -/
theorem form_mul_deriv {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ} (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), η 0 ≠ 0 → η 1 ≠ 0 → η 0 ≠ η 1 →
      form (fun U => -logDeriv (mirrorX P Q q) U) (ρ (η 0)) (ρ (η 1)) *
        (deriv ρ (η 0) * deriv ρ (η 1)) = scalingForm Q ρ η := by
  obtain ⟨φ, -, hφ, -⟩ := exists_ball_localInverse hρ.2.1 hρ.2.2.1 hρ.2.2.2.1
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hρ.1.ne'
  have h0 : ∀ i : Fin 2, Tendsto (fun t : Fin 2 → ℂ => t i) (𝓝 0) (𝓝 0) := fun i =>
    (continuous_apply i).tendsto' _ _ rfl
  have hev := (eventually_mul_deriv hρ).eventually_nhds.and
    (hρ.2.1.eventually_analyticAt.and hφ)
  filter_upwards [(h0 0).eventually hev, (h0 1).eventually hev]
    with η ⟨hx, hxa, hxφ⟩ ⟨hy, hya, hyφ⟩ hx0 hy0 hxy
  set dx : ℂ → ℂ := fun U => -logDeriv (mirrorX P Q q) U with hdx
  have hdiff := fun {z : ℂ} (h : ∀ᶠ w in 𝓝 z, w ≠ 0 → DifferentiableAt ℂ dx (ρ w) ∧
    dx (ρ w) * (w * deriv ρ w) = -Q) (hz : z ≠ 0) => h.self_of_nhds hz
  have hne : ∀ {z : ℂ}, (∀ᶠ w in 𝓝 z, w ≠ 0 → DifferentiableAt ℂ dx (ρ w) ∧
      dx (ρ w) * (w * deriv ρ w) = -Q) → z ≠ 0 → dx (ρ z) ≠ 0 := fun h hz e =>
    hQ (by simpa [e] using (hdiff h hz).2)
  have huv : ρ (η 0) ≠ ρ (η 1) := fun e => hxy (by rw [← hxφ, e, hyφ])
  set h : ℂ → ℂ := fun U => 1 / dx U with hh
  have hinv : ∀ U, dx U = 1 / h U := fun U => (one_div_one_div _).symm
  have hder : ∀ {z : ℂ}, (∀ᶠ w in 𝓝 z, w ≠ 0 → DifferentiableAt ℂ dx (ρ w) ∧
      dx (ρ w) * (w * deriv ρ w) = -Q) → z ≠ 0 → HasDerivAt h (deriv h (ρ z)) (ρ z) :=
    fun hz hz0 => ((differentiableAt_const _).div (hdiff hz hz0).1 (hne hz hz0)).hasDerivAt
  have hmul : ∀ {z : ℂ}, z ≠ 0 → dx (ρ z) * (z * deriv ρ z) = -Q →
      z * deriv ρ z = -Q * h (ρ z) := fun {z} hz e => by
    have : dx (ρ z) ≠ 0 := fun e' => hQ (by simpa [e'] using e)
    rw [hh, ← e]
    field_simp
  rw [form_eq (h := h) huv (one_div_ne_zero (hne hx hx0)) (one_div_ne_zero (hne hy hy0))
    (Eventually.of_forall hinv) (Eventually.of_forall hinv) (hder hx hx0) (hder hy hy0)]
  -- the derivative along scalings
  have hs : ∀ z : ℂ, Tendsto (fun s : ℂ => s * z) (𝓝 1) (𝓝 z) := fun z =>
    (continuous_id.mul continuous_const).tendsto' _ _ (one_mul z)
  have he : (fun s => s ^ 2 * (deriv ρ (s * η 0) * deriv ρ (s * η 1) /
      (ρ (s * η 0) - ρ (s * η 1)) ^ 2)) =ᶠ[𝓝 1] fun s => Q ^ 2 / (η 0 * η 1) *
        (h (ρ (s * η 0)) * h (ρ (s * η 1)) / (ρ (s * η 0) - ρ (s * η 1)) ^ 2) := by
    filter_upwards [(hs _).eventually hx, (hs _).eventually hy, eventually_ne_nhds one_ne_zero]
      with s h1 h2 h3
    have e1 := hmul (mul_ne_zero h3 hx0) (h1 (mul_ne_zero h3 hx0)).2
    have e2 := hmul (mul_ne_zero h3 hy0) (h2 (mul_ne_zero h3 hy0)).2
    have e3 : (Q : ℂ) ^ 2 * (h (ρ (s * η 0)) * h (ρ (s * η 1))) =
        η 0 * η 1 * (s ^ 2 * (deriv ρ (s * η 0) * deriv ρ (s * η 1))) := by
      linear_combination -(-Q * h (ρ (s * η 1))) * e1 - (s * η 0 * deriv ρ (s * η 0)) * e2
    rw [div_mul_div_comm, e3, mul_div_mul_left _ _ (mul_ne_zero hx0 hy0), mul_div_assoc']
  have hF : ∀ {z : ℂ}, AnalyticAt ℂ ρ z → (∀ᶠ w in 𝓝 z, w ≠ 0 → DifferentiableAt ℂ dx (ρ w) ∧
      dx (ρ w) * (w * deriv ρ w) = -Q) → z ≠ 0 →
        HasDerivAt (fun s => ρ (s * z)) (-Q * h (ρ z)) 1 ∧
        HasDerivAt (fun s => h (ρ (s * z))) (deriv h (ρ z) * (-Q * h (ρ z))) 1 :=
      fun {z} ha hz hz0 => by
    have h1 : HasDerivAt (fun s => ρ (s * z)) (-Q * h (ρ z)) 1 := by
      rw [← hmul hz0 (hdiff hz hz0).2, mul_comm]
      exact ha.differentiableAt.hasDerivAt.comp_of_eq (1 : ℂ)
        (by simpa using (hasDerivAt_id (1 : ℂ)).mul_const z) (one_mul z).symm
    exact ⟨h1, (hder hz hz0).comp_of_eq (1 : ℂ) h1 (by rw [one_mul])⟩
  obtain ⟨a1, a2⟩ := hF hxa hx hx0
  obtain ⟨b1, b2⟩ := hF hya hy hy0
  have hsub := sub_ne_zero.2 huv
  have hd := ((a2.fun_mul b2).fun_div ((a1.fun_sub b1).fun_pow 2)
    (by simpa using pow_ne_zero 2 hsub)).const_mul ((Q : ℂ) ^ 2 / (η 0 * η 1))
  simp only [one_mul] at hd
  have r1 : deriv ρ (η 0) = -Q * h (ρ (η 0)) / η 0 := by
    rw [← hmul hx0 (hdiff hx hx0).2, mul_div_cancel_left₀ _ hx0]
  have r2 : deriv ρ (η 1) = -Q * h (ρ (η 1)) / η 1 := by
    rw [← hmul hy0 (hdiff hy hy0).2, mul_div_cancel_left₀ _ hy0]
  rw [scalingForm, he.deriv_eq, hd.deriv, r1, r2]
  generalize deriv h (ρ (η 0)) = a
  generalize deriv h (ρ (η 1)) = b
  generalize h (ρ (η 0)) = c
  generalize h (ρ (η 1)) = d
  generalize ρ (η 0) = u at *
  generalize ρ (η 1) = v at *
  field_simp
  ring

/-- **The equation of the annulus potential**: `(η₁ ∂₁ + η₂ ∂₂) W₀,₂ = Q ∫∫ C` for the form `C` of
the mirror curve, the left side being the derivative along the common scaling of `η₁` and `η₂`. -/
theorem eventually_hasDerivAt_annulusPotential {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝 (0 : Fin 2 → ℂ), HasDerivAt (fun s => bidifferentialPotential ρ fun i => s * η i)
      (Q * potential (fun t => form (fun U => -logDeriv (mirrorX P Q q) U) (ρ (t 0)) (ρ (t 1)) *
        (deriv ρ (t 0) * deriv ρ (t 1))) η) 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (form_mul_deriv hρ)
  filter_upwards [eventually_deriv_annulusPotential hρ.2.1 hρ.2.2.1 hρ.2.2.2.1 hρ.1,
    Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hr] with η hη hηr
  refine hη.congr_deriv ?_
  congr 1
  simp only [potential]
  by_cases h0 : ∀ i, η i ≠ 0
  · congr 1
    refine MeasureTheory.integral_congr_ae ?_
    have ht0 : ∀ i : Fin 2, ∀ᵐ t : Fin 2 → ℝ, t i ≠ 0 := fun i =>
      MeasureTheory.ae_iff.2 <| by
        simpa [MeasureTheory.volume_pi] using MeasureTheory.Measure.pi_hyperplane
          (α := fun _ : Fin 2 => ℝ)
          (fun _ => MeasureTheory.volume) i 0
    filter_upwards [MeasureTheory.ae_restrict_of_ae (ae_mul_ne (h0 0)),
      MeasureTheory.ae_restrict_of_ae (ht0 0), MeasureTheory.ae_restrict_of_ae (ht0 1),
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 ht
    refine (hball ?_ (mul_ne_zero (Complex.ofReal_ne_zero.2 h2) (h0 0))
      (mul_ne_zero (Complex.ofReal_ne_zero.2 h3) (h0 1)) h1).symm
    refine lt_of_le_of_lt ?_ hηr
    rw [dist_zero_right, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2 i)).trans (norm_le_pi_norm η i)
  · obtain ⟨i, hi⟩ := not_forall.1 h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (not_not.1 hi), zero_mul, zero_mul]

end FurtherNotions.AnnulusForm
