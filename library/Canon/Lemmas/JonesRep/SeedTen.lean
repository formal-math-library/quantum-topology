import Canon.Lemmas.JonesRep.Seed

/-!
# The seed of the density argument for `r = 10`

For `r = 10` the element of `Seed.lean` has finite order, and another braid is used: with the
braid generators `s_i = A E_i + A⁻¹` of three Temperley–Lieb generators and `u = s₂ s₁ s₁ s₂`,
the commutator `g = s₃ u s₃⁻¹ u⁻¹`.

* `cubic_of_idempotents`: for idempotents `e`, `f` with `e f e = τ e`, `f e f = τ f` and numbers
  with `c + c' = c c' = m`, the element `g = (1 - c e) (1 - c' f)` is invertible and
  `(g - 1) (g + g⁻¹ - (2 - m (1 - τ))) = 0`.
* `tl_mul_braid_mul_tl`: `E₃ u E₃ = d (A⁴ + A⁻⁴ - 1) E₃` when `E₁ E₃ = 0 = E₃ E₁`.
* `cubic_of_temperleyLieb_three`: hence, when `E₁ E₃ = 0 = E₃ E₁`, the commutator `g` satisfies
  `(g - 1) (g + g⁻¹ - (2 - d² (1 - κ²))) = 0` with `κ = A⁴ + A⁻⁴ - 1`; here `e = E₃ / d` and
  `f = u e u⁻¹`.
* `not_commute_of_idempotents`, `not_commute_of_temperleyLieb_three`: in the same situation
  `X = g - g⁻¹` does not commute with `s₃⁻¹ X s₃`, provided `E₃ ≠ 0`, `A⁸ ≠ 1`, `κ ≠ 0` and
  `κ² ≠ 1`; at `r = 10` these hold (`kauffmanA_ten_pow_eight_ne_one`, ...).
* `eq_one_of_temperleyLieb_two`: when the third generator equals the first, `g = 1`.
* `two_sub_sq_mul_kauffmanA_ten`: at `r = 10` the number `2 - d² (1 - κ²)` is `2 - √5`.
* `sub_mem_lieSet_of_two_sub_sqrt_five`: an invertible `g` in a complex Banach algebra with
  `(g - 1) (g + g⁻¹ - (2 - √5)) = 0` has `g - g⁻¹` in `lieSet H` for every closed set `H` that
  contains the powers of `g`, because `2 cos θ = 2 - √5` forces `θ / π` to be irrational.
-/

namespace JonesRep

open NormedSpace

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Let `e`, `f` be idempotents with `e f e = τ e` and `f e f = τ f`, and let `c + c' = c c' = m`.
Then `g = (1 - c e) (1 - c' f)` has the inverse `g' = (1 - c f) (1 - c' e)`, and
`(g - 1) (g + g' - (2 - m (1 - τ))) = 0`. -/
theorem cubic_of_idempotents {e f : R} {c c' m τ : ℂ} (he : e * e = e) (hf : f * f = f)
    (hefe : e * f * e = τ • e) (hfef : f * e * f = τ • f) (hc : c + c' = m) (hcc : c * c' = m) :
    (1 - c • e) * (1 - c' • f) * ((1 - c • f) * (1 - c' • e)) = 1 ∧
    (1 - c • f) * (1 - c' • e) * ((1 - c • e) * (1 - c' • f)) = 1 ∧
    ((1 - c • e) * (1 - c' • f) - 1) *
      ((1 - c • e) * (1 - c' • f) + (1 - c • f) * (1 - c' • e) - (2 - m * (1 - τ)) • (1 : R)) =
        0 := by
  have hcc' : c * c' = c + c' := by rw [hc, hcc]
  have hinv : ∀ x : R, x * x = x →
      (1 - c • x) * (1 - c' • x) = 1 ∧ (1 - c' • x) * (1 - c • x) = 1 := by
    intro x hx
    constructor
    · simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hx, smul_smul,
        smul_sub]
      rw [mul_comm c' c, hcc']
      module
    · simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hx, smul_smul,
        smul_sub]
      rw [hcc']
      module
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (1 - c' • f), (hinv f hf).2, one_mul, (hinv e he).1]
  · rw [mul_assoc, ← mul_assoc (1 - c' • e), (hinv e he).2, one_mul, (hinv f hf).1]
  · have h1 : (1 - c • e) * (1 - c' • f) - 1 = -(c • e) - c' • f + m • (e * f) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
      rw [← hcc]
      module
    have h2 : (1 - c • e) * (1 - c' • f) + (1 - c • f) * (1 - c' • e) -
        (2 - m * (1 - τ)) • (1 : R) = (-m) • (e + f - e * f - f * e - (1 - τ) • (1 : R)) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
      rw [← hcc]
      linear_combination (norm := module) hcc' • (e + f)
    have he0 : e * (e + f - e * f - f * e - (1 - τ) • (1 : R)) = 0 := by
      simp only [mul_sub, mul_add, ← mul_assoc, he, hefe, mul_smul_comm, mul_one]
      module
    have hf0 : f * (e + f - e * f - f * e - (1 - τ) • (1 : R)) = 0 := by
      simp only [mul_sub, mul_add, ← mul_assoc, hf, hfef, mul_smul_comm, mul_one]
      module
    rw [h1, h2, mul_smul_comm, add_mul, sub_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, mul_assoc, he0, hf0, mul_zero]
    simp

/-- Let `e`, `f` be idempotents with `e f e = τ e` and `f e f = τ f`, and let `c c' = m`. For
`g = (1 - c e) (1 - c' f)`, `g' = (1 - c f) (1 - c' e)`, `h = (1 - c' f) (1 - c e)` and
`h' = (1 - c' e) (1 - c f)`, the differences `g - g'` and `h - h'` do not commute when `e ≠ 0`,
`c ≠ c'`, `m ≠ 0` and `τ` is neither `0` nor `1`. -/
theorem not_commute_of_idempotents {e f : R} {c c' m τ : ℂ} (he : e * e = e) (hf : f * f = f)
    (hefe : e * f * e = τ • e) (hfef : f * e * f = τ • f) (hcc : c * c' = m)
    (he0 : e ≠ 0) (hne : c ≠ c') (hm : m ≠ 0) (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) :
    ((1 - c • e) * (1 - c' • f) - (1 - c • f) * (1 - c' • e)) *
        ((1 - c' • f) * (1 - c • e) - (1 - c' • e) * (1 - c • f)) ≠
      ((1 - c' • f) * (1 - c • e) - (1 - c' • e) * (1 - c • f)) *
        ((1 - c • e) * (1 - c' • f) - (1 - c • f) * (1 - c' • e)) := by
  have h0 : (1 - c • e) * (1 - c' • f) - (1 - c • f) * (1 - c' • e) =
      (c' - c) • (e - f) + m • (e * f - f * e) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    rw [← hcc]
    module
  have h1 : (1 - c' • f) * (1 - c • e) - (1 - c' • e) * (1 - c • f) =
      (c' - c) • (e - f) - m • (e * f - f * e) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    rw [← hcc]
    module
  have h2 : (e - f) * (e * f - f * e) - (e * f - f * e) * (e - f) =
      (2 : ℂ) • (e * f + f * e) - (2 * τ) • (e + f) := by
    have e1 : e * (e * f) = e * f := by rw [← mul_assoc, he]
    have e2 : f * (f * e) = f * e := by rw [← mul_assoc, hf]
    have e3 : e * f * f = e * f := by rw [mul_assoc, hf]
    have e4 : f * e * e = f * e := by rw [mul_assoc, he]
    have e5 : e * (f * e) = τ • e := by rw [← mul_assoc, hefe]
    have e6 : f * (e * f) = τ • f := by rw [← mul_assoc, hfef]
    simp only [mul_sub, sub_mul, e1, e2, e3, e4, e5, e6, hefe, hfef]
    module
  have h3 : e * ((2 : ℂ) • (e * f + f * e) - (2 * τ) • (e + f)) * e = (2 * τ * (1 - τ)) • e := by
    have e1 : e * (e * f) * e = τ • e := by rw [← mul_assoc, he, hefe]
    have e2 : e * (f * e) * e = τ • e := by rw [← mul_assoc, hefe, smul_mul_assoc, he]
    have e3 : e * f * e = τ • e := hefe
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e1, e2, he,
      hefe]
    module
  intro h
  rw [h0, h1] at h
  have h4 : ((c' - c) * m) • ((e - f) * (e * f - f * e) - (e * f - f * e) * (e - f)) = 0 := by
    have h5 := sub_eq_zero.2 h
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
      smul_sub] at h5 ⊢
    linear_combination (norm := module) (-(1 / 2 : ℂ)) • h5
  have hcm : (c' - c) * m ≠ 0 := mul_ne_zero (sub_ne_zero.2 (Ne.symm hne)) hm
  have h6 := (smul_eq_zero.1 h4).resolve_left hcm
  rw [h2] at h6
  rw [h6, mul_zero, zero_mul] at h3
  have h7 : 2 * τ * (1 - τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hτ0) (sub_ne_zero.2 (Ne.symm hτ1))
  exact he0 ((smul_eq_zero.1 h3.symm).resolve_left h7)

/-- For Temperley–Lieb generators `E₁`, `E₂`, `E₃` with `E₁ E₃ = 0 = E₃ E₁` and
`u = s₂ s₁ s₁ s₂`, where `s_i = A E_i + A⁻¹` and `d = -A² - A⁻²`:
`E₃ u E₃ = d (A⁴ + A⁻⁴ - 1) E₃`. -/
theorem tl_mul_braid_mul_tl {E₁ E₂ E₃ : R} {A d : ℂ} (hA : A ≠ 0) (hd : A ^ 2 + A⁻¹ ^ 2 = -d)
    (h1 : E₁ * E₁ = d • E₁) (h2 : E₂ * E₂ = d • E₂) (h3 : E₃ * E₃ = d • E₃)
    (h212 : E₂ * E₁ * E₂ = E₂) (h323 : E₃ * E₂ * E₃ = E₃) (h13 : E₁ * E₃ = 0)
    (h31 : E₃ * E₁ = 0) :
    E₃ * ((A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
      (A • E₂ + A⁻¹ • (1 : R))) * E₃ = (d * (A ^ 4 + A⁻¹ ^ 4 - 1)) • E₃ := by
  have hd' : d = -(A ^ 2 + A⁻¹ ^ 2) := by rw [hd, neg_neg]
  have hsq : ∀ E : R, E * E = d • E → (A • E + A⁻¹ • (1 : R)) * (A • E + A⁻¹ • (1 : R)) =
      (A ^ 2 * d + 2) • E + A⁻¹ ^ 2 • (1 : R) := by
    intro E hE
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hE, smul_smul,
      smul_add]
    match_scalars
    · field_simp
      ring
    · ring
  have key1 : E₃ * (A • E₂ + A⁻¹ • (1 : R)) * E₁ * (A • E₂ + A⁻¹ • (1 : R)) * E₃ =
      A ^ 2 • E₃ := by
    have e1 : E₃ * (A • E₂ + A⁻¹ • (1 : R)) * E₁ = A • (E₃ * E₂ * E₁) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h31, smul_zero,
        add_zero, mul_assoc]
    have e2 : E₃ * E₂ * E₁ * (A • E₂ + A⁻¹ • (1 : R)) * E₃ = A • E₃ := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
      rw [mul_assoc (E₃ * E₂) E₁ E₃, h13, mul_zero, smul_zero, add_zero, mul_assoc E₃ E₂ E₁,
        mul_assoc E₃ (E₂ * E₁) E₂, h212, h323]
    rw [e1, smul_mul_assoc, smul_mul_assoc, e2, smul_smul]
    congr 1
    ring
  have key2 : E₃ * (A • E₂ + A⁻¹ • (1 : R)) * (A • E₂ + A⁻¹ • (1 : R)) * E₃ =
      ((A ^ 2 * d + 2) + A⁻¹ ^ 2 * d) • E₃ := by
    rw [mul_assoc E₃, hsq E₂ h2]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h323, h3, smul_smul]
    module
  have e : E₃ * ((A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
      (A • E₂ + A⁻¹ • (1 : R))) * E₃ =
      (A ^ 2 * d + 2) • (E₃ * (A • E₂ + A⁻¹ • (1 : R)) * E₁ * (A • E₂ + A⁻¹ • (1 : R)) * E₃) +
        A⁻¹ ^ 2 • (E₃ * (A • E₂ + A⁻¹ • (1 : R)) * (A • E₂ + A⁻¹ • (1 : R)) * E₃) := by
    rw [mul_assoc (A • E₂ + A⁻¹ • (1 : R)) (A • E₁ + A⁻¹ • (1 : R)), hsq E₁ h1]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
    module
  rw [e, key1, key2, smul_smul, smul_smul, ← add_smul, hd']
  congr 1
  field_simp
  ring

/-- The structure behind the seed for `r = 10`. Let `E₁`, `E₂`, `E₃` satisfy the Temperley–Lieb
relations with `d = -A² - A⁻²` and `E₁ E₃ = 0 = E₃ E₁`; let `s_i = A E_i + A⁻¹`, with the inverse
`s_i' = A⁻¹ E_i + A`, and `u = s₂ s₁ s₁ s₂`, `u' = s₂' s₁' s₁' s₂'`. Then `e = E₃ / d` and
`f = u e u'` are idempotents with `e f e = κ² e` and `f e f = κ² f`, where `κ = A⁴ + A⁻⁴ - 1`,
and with `c = 1 + A⁴`, `c' = 1 + A⁻⁴` the commutators of `s₃` and `u` are
`s₃ u s₃' u' = (1 - c e) (1 - c' f)`, `u s₃ u' s₃' = (1 - c f) (1 - c' e)`,
`u s₃' u' s₃ = (1 - c' f) (1 - c e)` and `s₃' u s₃ u' = (1 - c' e) (1 - c f)`. -/
theorem exists_idempotents_of_temperleyLieb_three {E₁ E₂ E₃ u u' : R} {A d : ℂ} (hA : A ≠ 0)
    (hd0 : d ≠ 0) (hd : A ^ 2 + A⁻¹ ^ 2 = -d) (h1 : E₁ * E₁ = d • E₁) (h2 : E₂ * E₂ = d • E₂)
    (h3 : E₃ * E₃ = d • E₃) (h212 : E₂ * E₁ * E₂ = E₂) (h323 : E₃ * E₂ * E₃ = E₃)
    (h13 : E₁ * E₃ = 0) (h31 : E₃ * E₁ = 0)
    (hu : u = (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
      (A • E₂ + A⁻¹ • (1 : R)))
    (hu' : u' = (A⁻¹ • E₂ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) *
      (A⁻¹ • E₂ + A • (1 : R))) :
    ∃ e f : R, E₃ = d • e ∧ e * e = e ∧ f * f = f ∧
      e * f * e = (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2 • e ∧ f * e * f = (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2 • f ∧
      (A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' =
        (1 - (1 + A ^ 4) • e) * (1 - (1 + A⁻¹ ^ 4) • f) ∧
      u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R)) =
        (1 - (1 + A ^ 4) • f) * (1 - (1 + A⁻¹ ^ 4) • e) ∧
      u * (A⁻¹ • E₃ + A • (1 : R)) * u' * (A • E₃ + A⁻¹ • (1 : R)) =
        (1 - (1 + A⁻¹ ^ 4) • f) * (1 - (1 + A ^ 4) • e) ∧
      (A⁻¹ • E₃ + A • (1 : R)) * u * (A • E₃ + A⁻¹ • (1 : R)) * u' =
        (1 - (1 + A⁻¹ ^ 4) • e) * (1 - (1 + A ^ 4) • f) := by
  have hd' : d = -(A ^ 2 + A⁻¹ ^ 2) := by rw [hd, neg_neg]
  -- `u` and `u'` are inverse to each other
  have hr : ∀ E : R, E * E = d • E → ∀ x : R,
      (A • E + A⁻¹ • (1 : R)) * ((A⁻¹ • E + A • (1 : R)) * x) = x := fun E hE x => by
    rw [← mul_assoc, mul_inv_of_temperleyLieb hA hd hE, one_mul]
  have hl : ∀ E : R, E * E = d • E → ∀ x : R,
      (A⁻¹ • E + A • (1 : R)) * ((A • E + A⁻¹ • (1 : R)) * x) = x := fun E hE x => by
    rw [← mul_assoc, inv_mul_of_temperleyLieb hA hd hE, one_mul]
  have huu' : u * u' = 1 := by
    rw [hu, hu']
    simp only [mul_assoc]
    rw [hr E₂ h2, hr E₁ h1, hr E₁ h1, mul_inv_of_temperleyLieb hA hd h2]
  have hu'u : u' * u = 1 := by
    rw [hu, hu']
    simp only [mul_assoc]
    rw [hl E₂ h2, hl E₁ h1, hl E₁ h1, inv_mul_of_temperleyLieb hA hd h2]
  -- the two sandwiches
  have hEuE : E₃ * u * E₃ = (d * (A ^ 4 + A⁻¹ ^ 4 - 1)) • E₃ := by
    rw [hu]
    exact tl_mul_braid_mul_tl hA hd h1 h2 h3 h212 h323 h13 h31
  have hEu'E : E₃ * u' * E₃ = (d * (A ^ 4 + A⁻¹ ^ 4 - 1)) • E₃ := by
    have h := tl_mul_braid_mul_tl (A := A⁻¹) (inv_ne_zero hA)
      (by rw [inv_inv, add_comm]; exact hd) h1 h2 h3 h212 h323 h13 h31
    rw [inv_inv] at h
    rw [hu', h, add_comm (A⁻¹ ^ 4)]
  -- the idempotents `e = E₃ / d` and `f = u e u'`
  have he : (d⁻¹ • E₃) * (d⁻¹ • E₃) = d⁻¹ • E₃ := by
    rw [smul_mul_assoc, mul_smul_comm, h3, smul_smul, smul_smul]
    congr 1
    field_simp
  have heue : (d⁻¹ • E₃) * u * (d⁻¹ • E₃) = (A ^ 4 + A⁻¹ ^ 4 - 1) • (d⁻¹ • E₃) := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hEuE, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  have heu'e : (d⁻¹ • E₃) * u' * (d⁻¹ • E₃) = (A ^ 4 + A⁻¹ ^ 4 - 1) • (d⁻¹ • E₃) := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hEu'E, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨e, hedef⟩ : ∃ e : R, e = d⁻¹ • E₃ := ⟨_, rfl⟩
  rw [← hedef] at he heue heu'e
  have hf : u * e * u' * (u * e * u') = u * e * u' := by
    calc u * e * u' * (u * e * u') = u * e * (u' * u) * e * u' := by simp only [mul_assoc]
      _ = u * (e * e) * u' := by rw [hu'u, mul_one, mul_assoc u e e]
      _ = u * e * u' := by rw [he]
  have hefe : e * (u * e * u') * e = (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2 • e := by
    calc e * (u * e * u') * e = e * u * e * u' * e := by simp only [mul_assoc]
      _ = (A ^ 4 + A⁻¹ ^ 4 - 1) • (e * u' * e) := by
        rw [heue, smul_mul_assoc, smul_mul_assoc]
      _ = (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2 • e := by rw [heu'e, smul_smul, pow_two]
  have hfef : u * e * u' * e * (u * e * u') = (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2 • (u * e * u') := by
    calc u * e * u' * e * (u * e * u') = u * (e * u' * e) * u * e * u' := by
          simp only [mul_assoc]
      _ = (A ^ 4 + A⁻¹ ^ 4 - 1) • (u * (e * u * e) * u') := by
        rw [heu'e]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2 • (u * e * u') := by
        rw [heue, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two]
  -- the braid generators in terms of `e`
  have hinv2 : A⁻¹ ^ 2 * A ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hA, one_pow]
  have hdA : 1 + A ^ 4 = -(d * A ^ 2) := by linear_combination A ^ 2 * hd - hinv2
  have hdA' : 1 + A⁻¹ ^ 4 = -(d * A⁻¹ ^ 2) := by linear_combination A⁻¹ ^ 2 * hd - hinv2
  have hs : A • E₃ + A⁻¹ • (1 : R) = A⁻¹ • (1 - (1 + A ^ 4) • e) := by
    have h : -(A⁻¹ * (1 + A ^ 4) * d⁻¹) = A := by
      rw [hdA]
      field_simp
    rw [hedef, smul_sub, smul_smul, smul_smul, ← neg_add_eq_sub, ← neg_smul, h]
  have hs' : A⁻¹ • E₃ + A • (1 : R) = A • (1 - (1 + A⁻¹ ^ 4) • e) := by
    have h : -(A * (1 + A⁻¹ ^ 4) * d⁻¹) = A⁻¹ := by
      rw [hdA']
      field_simp
    rw [hedef, smul_sub, smul_smul, smul_smul, ← neg_add_eq_sub, ← neg_smul, h]
  have hX : u * (1 - (1 + A ^ 4) • e) * u' = 1 - (1 + A ^ 4) • (u * e * u') := by
    rw [mul_sub, sub_mul, mul_one, huu', mul_smul_comm, smul_mul_assoc]
  have hY : u * (1 - (1 + A⁻¹ ^ 4) • e) * u' = 1 - (1 + A⁻¹ ^ 4) • (u * e * u') := by
    rw [mul_sub, sub_mul, mul_one, huu', mul_smul_comm, smul_mul_assoc]
  have hg : (A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' =
      (1 - (1 + A ^ 4) • e) * (1 - (1 + A⁻¹ ^ 4) • (u * e * u')) := by
    calc (A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u'
        = (A * A⁻¹) • ((1 - (1 + A ^ 4) • e) * (u * (1 - (1 + A⁻¹ ^ 4) • e) * u')) := by
          rw [hs, hs']
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (1 - (1 + A ^ 4) • e) * (1 - (1 + A⁻¹ ^ 4) • (u * e * u')) := by
          rw [mul_inv_cancel₀ hA, one_smul, hY]
  have hg' : u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R)) =
      (1 - (1 + A ^ 4) • (u * e * u')) * (1 - (1 + A⁻¹ ^ 4) • e) := by
    calc u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R))
        = (A * A⁻¹) • (u * (1 - (1 + A ^ 4) • e) * u' * (1 - (1 + A⁻¹ ^ 4) • e)) := by
          rw [hs, hs']
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (1 - (1 + A ^ 4) • (u * e * u')) * (1 - (1 + A⁻¹ ^ 4) • e) := by
          rw [mul_inv_cancel₀ hA, one_smul, hX]
  have hg3 : u * (A⁻¹ • E₃ + A • (1 : R)) * u' * (A • E₃ + A⁻¹ • (1 : R)) =
      (1 - (1 + A⁻¹ ^ 4) • (u * e * u')) * (1 - (1 + A ^ 4) • e) := by
    calc u * (A⁻¹ • E₃ + A • (1 : R)) * u' * (A • E₃ + A⁻¹ • (1 : R))
        = (A⁻¹ * A) • (u * (1 - (1 + A⁻¹ ^ 4) • e) * u' * (1 - (1 + A ^ 4) • e)) := by
          rw [hs, hs']
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (1 - (1 + A⁻¹ ^ 4) • (u * e * u')) * (1 - (1 + A ^ 4) • e) := by
          rw [inv_mul_cancel₀ hA, one_smul, hY]
  have hg4 : (A⁻¹ • E₃ + A • (1 : R)) * u * (A • E₃ + A⁻¹ • (1 : R)) * u' =
      (1 - (1 + A⁻¹ ^ 4) • e) * (1 - (1 + A ^ 4) • (u * e * u')) := by
    calc (A⁻¹ • E₃ + A • (1 : R)) * u * (A • E₃ + A⁻¹ • (1 : R)) * u'
        = (A⁻¹ * A) • ((1 - (1 + A⁻¹ ^ 4) • e) * (u * (1 - (1 + A ^ 4) • e) * u')) := by
          rw [hs, hs']
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (1 - (1 + A⁻¹ ^ 4) • e) * (1 - (1 + A ^ 4) • (u * e * u')) := by
          rw [inv_mul_cancel₀ hA, one_smul, hX]
  refine ⟨e, u * e * u', ?_, he, hf, hefe, hfef, hg, hg', hg3, hg4⟩
  rw [hedef, smul_smul, mul_inv_cancel₀ hd0, one_smul]

/-- The seed for `r = 10`, in algebraic form. Let `E₁`, `E₂`, `E₃` satisfy the Temperley–Lieb
relations with `d = -A² - A⁻²` and `E₁ E₃ = 0 = E₃ E₁`; let `s_i = A E_i + A⁻¹`, with the inverse
`s_i' = A⁻¹ E_i + A`, and `u = s₂ s₁ s₁ s₂`, `u' = s₂' s₁' s₁' s₂'`. Then `g = s₃ u s₃' u'` has the
inverse `g' = u s₃ u' s₃'`, and `(g - 1) (g + g' - (2 - d² (1 - κ²))) = 0` with
`κ = A⁴ + A⁻⁴ - 1`. -/
theorem cubic_of_temperleyLieb_three {E₁ E₂ E₃ u u' : R} {A d : ℂ} (hA : A ≠ 0)
    (hd0 : d ≠ 0) (hd : A ^ 2 + A⁻¹ ^ 2 = -d) (h1 : E₁ * E₁ = d • E₁) (h2 : E₂ * E₂ = d • E₂)
    (h3 : E₃ * E₃ = d • E₃) (h212 : E₂ * E₁ * E₂ = E₂) (h323 : E₃ * E₂ * E₃ = E₃)
    (h13 : E₁ * E₃ = 0) (h31 : E₃ * E₁ = 0)
    (hu : u = (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
      (A • E₂ + A⁻¹ • (1 : R)))
    (hu' : u' = (A⁻¹ • E₂ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) *
      (A⁻¹ • E₂ + A • (1 : R))) :
    (A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' *
        (u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R))) = 1 ∧
    u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R)) *
        ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u') = 1 ∧
    ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' - 1) *
      ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' +
        u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R)) -
          (2 - d ^ 2 * (1 - (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2)) • (1 : R)) = 0 := by
  obtain ⟨e, f, -, he, hf, hefe, hfef, hg, hg', -, -⟩ :=
    exists_idempotents_of_temperleyLieb_three hA hd0 hd h1 h2 h3 h212 h323 h13 h31 hu hu'
  have hd' : d = -(A ^ 2 + A⁻¹ ^ 2) := by rw [hd, neg_neg]
  have hc : (1 + A ^ 4) + (1 + A⁻¹ ^ 4) = d ^ 2 := by
    rw [hd']
    field_simp
    ring
  have hcc : (1 + A ^ 4) * (1 + A⁻¹ ^ 4) = d ^ 2 := by
    rw [hd']
    field_simp
    ring
  rw [hg, hg']
  exact cubic_of_idempotents he hf hefe hfef hc hcc

/-- In the situation of `cubic_of_temperleyLieb_three`, let `X = g - g'` be the difference of
the commutator `g = s₃ u s₃' u'` and its inverse. If `E₃ ≠ 0`, `A⁸ ≠ 1` and `κ = A⁴ + A⁻⁴ - 1`
satisfies `κ ≠ 0` and `κ² ≠ 1`, then `X` does not commute with its conjugate `s₃' X s₃`. -/
theorem not_commute_of_temperleyLieb_three {E₁ E₂ E₃ u u' : R} {A d : ℂ} (hA : A ≠ 0)
    (hd0 : d ≠ 0) (hd : A ^ 2 + A⁻¹ ^ 2 = -d) (h1 : E₁ * E₁ = d • E₁) (h2 : E₂ * E₂ = d • E₂)
    (h3 : E₃ * E₃ = d • E₃) (h212 : E₂ * E₁ * E₂ = E₂) (h323 : E₃ * E₂ * E₃ = E₃)
    (h13 : E₁ * E₃ = 0) (h31 : E₃ * E₁ = 0)
    (hu : u = (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
      (A • E₂ + A⁻¹ • (1 : R)))
    (hu' : u' = (A⁻¹ • E₂ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) *
      (A⁻¹ • E₂ + A • (1 : R)))
    (hE : E₃ ≠ 0) (hA8 : A ^ 8 ≠ 1) (hκ0 : A ^ 4 + A⁻¹ ^ 4 - 1 ≠ 0)
    (hκ1 : (A ^ 4 + A⁻¹ ^ 4 - 1) ^ 2 ≠ 1) :
    ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' -
        u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R))) *
      ((A⁻¹ • E₃ + A • (1 : R)) *
        ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' -
          u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R))) *
        (A • E₃ + A⁻¹ • (1 : R))) ≠
    (A⁻¹ • E₃ + A • (1 : R)) *
        ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' -
          u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R))) *
        (A • E₃ + A⁻¹ • (1 : R)) *
      ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' -
        u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R))) := by
  obtain ⟨e, f, hE3, he, hf, hefe, hfef, hg, hg', hg3, hg4⟩ :=
    exists_idempotents_of_temperleyLieb_three hA hd0 hd h1 h2 h3 h212 h323 h13 h31 hu hu'
  have hss : (A⁻¹ • E₃ + A • (1 : R)) * (A • E₃ + A⁻¹ • (1 : R)) = 1 :=
    inv_mul_of_temperleyLieb hA hd h3
  have hX1 : (A⁻¹ • E₃ + A • (1 : R)) *
        ((A • E₃ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₃ + A • (1 : R)) * u' -
          u * (A • E₃ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₃ + A • (1 : R))) *
        (A • E₃ + A⁻¹ • (1 : R)) =
      u * (A⁻¹ • E₃ + A • (1 : R)) * u' * (A • E₃ + A⁻¹ • (1 : R)) -
        (A⁻¹ • E₃ + A • (1 : R)) * u * (A • E₃ + A⁻¹ • (1 : R)) * u' := by
    rw [mul_sub, sub_mul]
    congr 1
    · simp only [← mul_assoc]
      rw [hss, one_mul]
    · simp only [mul_assoc]
      rw [hss, mul_one]
  have hd' : d = -(A ^ 2 + A⁻¹ ^ 2) := by rw [hd, neg_neg]
  have hcc : (1 + A ^ 4) * (1 + A⁻¹ ^ 4) = d ^ 2 := by
    rw [hd']
    field_simp
    ring
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hE (by rw [hE3, smul_zero])
  have hne : (1 + A ^ 4 : ℂ) ≠ 1 + A⁻¹ ^ 4 := by
    intro h
    apply hA8
    have h4 : A ^ 4 = A⁻¹ ^ 4 := add_left_cancel h
    calc A ^ 8 = A ^ 4 * A ^ 4 := by ring
      _ = A⁻¹ ^ 4 * A ^ 4 := by rw [← h4]
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hA, one_pow]
  rw [hX1, hg, hg', hg3, hg4]
  exact not_commute_of_idempotents he hf hefe hfef hcc he0 hne (pow_ne_zero 2 hd0)
    (pow_ne_zero 2 hκ0) hκ1

/-- The companion of `cubic_of_temperleyLieb_three` where the third generator equals the first:
`s₁` commutes with `u = s₂ s₁ s₁ s₂` by the braid relation, so `s₁ u s₁' u' = 1 = u s₁ u' s₁'`. -/
theorem eq_one_of_temperleyLieb_two {E₁ E₂ u u' : R} {A d : ℂ} (hA : A ≠ 0)
    (hd : A ^ 2 + A⁻¹ ^ 2 = -d) (h1 : E₁ * E₁ = d • E₁) (h2 : E₂ * E₂ = d • E₂)
    (h121 : E₁ * E₂ * E₁ = E₁) (h212 : E₂ * E₁ * E₂ = E₂)
    (hu : u = (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
      (A • E₂ + A⁻¹ • (1 : R)))
    (hu' : u' = (A⁻¹ • E₂ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) * (A⁻¹ • E₁ + A • (1 : R)) *
      (A⁻¹ • E₂ + A • (1 : R))) :
    (A • E₁ + A⁻¹ • (1 : R)) * u * (A⁻¹ • E₁ + A • (1 : R)) * u' = 1 ∧
      u * (A • E₁ + A⁻¹ • (1 : R)) * u' * (A⁻¹ • E₁ + A • (1 : R)) = 1 := by
  have hb := braid_of_temperleyLieb hA hd h1 h2 h121 h212
  have hr : ∀ E : R, E * E = d • E → ∀ x : R,
      (A • E + A⁻¹ • (1 : R)) * ((A⁻¹ • E + A • (1 : R)) * x) = x := fun E hE x => by
    rw [← mul_assoc, mul_inv_of_temperleyLieb hA hd hE, one_mul]
  have huu' : u * u' = 1 := by
    rw [hu, hu']
    simp only [mul_assoc]
    rw [hr E₂ h2, hr E₁ h1, hr E₁ h1, mul_inv_of_temperleyLieb hA hd h2]
  have hcomm : (A • E₁ + A⁻¹ • (1 : R)) * u = u * (A • E₁ + A⁻¹ • (1 : R)) := by
    rw [hu]
    calc (A • E₁ + A⁻¹ • (1 : R)) * ((A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
          (A • E₁ + A⁻¹ • (1 : R)) * (A • E₂ + A⁻¹ • (1 : R)))
        = (A • E₁ + A⁻¹ • (1 : R)) * (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
          (A • E₁ + A⁻¹ • (1 : R)) * (A • E₂ + A⁻¹ • (1 : R)) := by simp only [mul_assoc]
      _ = (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
          ((A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₂ + A⁻¹ • (1 : R))) := by
        rw [hb]
        simp only [mul_assoc]
      _ = (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) *
          (A • E₂ + A⁻¹ • (1 : R)) * (A • E₁ + A⁻¹ • (1 : R)) := by
        rw [← hb]
        simp only [mul_assoc]
  constructor
  · rw [hcomm, mul_assoc u, mul_inv_of_temperleyLieb hA hd h1, mul_one, huu']
  · rw [← hcomm, mul_assoc, mul_assoc, ← mul_assoc u, huu', one_mul,
      mul_inv_of_temperleyLieb hA hd h1]

end Algebra

/-- `(2 cos (π / 10))² = (5 + √5) / 2`. -/
theorem two_cos_pi_div_ten_sq :
    (2 * Real.cos (Real.pi / (10 : ℕ))) ^ 2 = (5 + Real.sqrt 5) / 2 := by
  have h := Real.cos_sq (Real.pi / (10 : ℕ))
  rw [show 2 * (Real.pi / (10 : ℕ)) = Real.pi / 5 by push_cast; ring, Real.cos_pi_div_five] at h
  rw [mul_pow, h]
  ring

/-- At `r = 10` the number `κ = A⁴ + A⁻⁴ - 1` for `A = kauffmanA 10` is `(√5 - 1) / 2`. -/
theorem kauffmanA_ten_pow_four_add_sub_one :
    kauffmanA 10 ^ 4 + (kauffmanA 10)⁻¹ ^ 4 - 1 = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
  have hA := kauffmanA_ne_zero 10
  have hd := kauffmanA_sq_add_inv_sq 10
  have hinv2 : (kauffmanA 10)⁻¹ ^ 2 * kauffmanA 10 ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hA, one_pow]
  have hκ : kauffmanA 10 ^ 4 + (kauffmanA 10)⁻¹ ^ 4 - 1 =
      ((2 * Real.cos (Real.pi / (10 : ℕ)) : ℝ) : ℂ) ^ 2 - 3 := by
    linear_combination (kauffmanA 10 ^ 2 + (kauffmanA 10)⁻¹ ^ 2 -
      ((2 * Real.cos (Real.pi / (10 : ℕ)) : ℝ) : ℂ)) * hd - 2 * hinv2
  rw [hκ, ← Complex.ofReal_pow, two_cos_pi_div_ten_sq]
  push_cast
  ring

/-- At `r = 10` the number `κ = A⁴ + A⁻⁴ - 1` is not zero. -/
theorem kauffmanA_ten_pow_four_add_sub_one_ne_zero :
    kauffmanA 10 ^ 4 + (kauffmanA 10)⁻¹ ^ 4 - 1 ≠ 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [kauffmanA_ten_pow_four_add_sub_one]
  intro h
  have h' : (Real.sqrt 5 - 1) / 2 = 0 := by exact_mod_cast h
  nlinarith

/-- At `r = 10` the square of the number `κ = A⁴ + A⁻⁴ - 1` is not one. -/
theorem kauffmanA_ten_pow_four_add_sub_one_sq_ne_one :
    (kauffmanA 10 ^ 4 + (kauffmanA 10)⁻¹ ^ 4 - 1) ^ 2 ≠ 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [kauffmanA_ten_pow_four_add_sub_one]
  intro h
  have h' : ((Real.sqrt 5 - 1) / 2) ^ 2 = 1 := by exact_mod_cast h
  nlinarith

/-- At `r = 10` the number `A = kauffmanA 10` is not an eighth root of unity. -/
theorem kauffmanA_ten_pow_eight_ne_one : kauffmanA 10 ^ 8 ≠ 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hκ := kauffmanA_ten_pow_four_add_sub_one
  intro h
  have hinv : (kauffmanA 10)⁻¹ ^ 4 = kauffmanA 10 ^ 4 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact h)
  rw [hinv] at hκ
  have h4 : kauffmanA 10 ^ 4 = (((Real.sqrt 5 + 1) / 4 : ℝ) : ℂ) := by
    push_cast at hκ ⊢
    linear_combination (1 / 2 : ℂ) * hκ
  have h8 : (((Real.sqrt 5 + 1) / 4 : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← h4, ← pow_mul]
    exact h
  have h8' : ((Real.sqrt 5 + 1) / 4) ^ 2 = 1 := by exact_mod_cast h8
  nlinarith

/-- At `r = 10`, with `d = 2 cos (π / 10)` and `κ = A⁴ + A⁻⁴ - 1` for `A = kauffmanA 10`, the
number `2 - d² (1 - κ²)` is `2 - √5`. -/
theorem two_sub_sq_mul_kauffmanA_ten :
    (2 : ℂ) - ((2 * Real.cos (Real.pi / (10 : ℕ)) : ℝ) : ℂ) ^ 2 *
        (1 - (kauffmanA 10 ^ 4 + (kauffmanA 10)⁻¹ ^ 4 - 1) ^ 2) =
      ((2 - Real.sqrt 5 : ℝ) : ℂ) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hreal : (2 : ℝ) - (2 * Real.cos (Real.pi / (10 : ℕ))) ^ 2 *
      (1 - ((Real.sqrt 5 - 1) / 2) ^ 2) = 2 - Real.sqrt 5 := by
    rw [two_cos_pi_div_ten_sq]
    linear_combination ((Real.sqrt 5 + 3) / 8) * h5
  rw [kauffmanA_ten_pow_four_add_sub_one, ← hreal]
  push_cast
  ring

/-- The seed for `r = 10` in a complex Banach algebra: if `g` is invertible with inverse `g'`,
`(g - 1) (g + g' - (2 - √5)) = 0` and a closed set `H` contains all powers of `g`, then `g - g'`
lies in `lieSet H`. -/
theorem sub_mem_lieSet_of_two_sub_sqrt_five {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {H : Set 𝔸} (hcl : IsClosed H) {g g' : 𝔸} (h1 : g * g' = 1)
    (h2 : g' * g = 1) (hH : ∀ k : ℕ, g ^ k ∈ H)
    (hg : (g - 1) * (g + g' - ((2 - Real.sqrt 5 : ℝ) : ℂ) • (1 : 𝔸)) = 0) :
    g - g' ∈ lieSet H := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hcos : 2 * Real.cos (Real.arccos ((2 - Real.sqrt 5) / 2)) = 2 - Real.sqrt 5 := by
    rw [Real.cos_arccos (by nlinarith) (by nlinarith)]
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, 2 * Real.cos θ = 2 - Real.sqrt 5 := ⟨_, hcos⟩
  refine sub_mem_lieSet_of_cubic_complex hcl h1 h2 hH (θ := θ) ?_
    (irrational_div_pi_of_two_mul_cos_eq_two_sub_sqrt_five hθ)
  have e : g * g - (2 * Real.cos θ : ℂ) • g + 1 =
      (g + g' - ((2 - Real.sqrt 5 : ℝ) : ℂ) • (1 : 𝔸)) * g := by
    rw [sub_mul, add_mul, h2, smul_mul_assoc, one_mul, ← hθ]
    push_cast
    abel
  rw [e, ← mul_assoc, hg, zero_mul]

end JonesRep
