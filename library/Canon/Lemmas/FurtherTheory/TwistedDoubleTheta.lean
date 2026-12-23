import Canon.Lemmas.TwistedQuantumDouble.Cocycle

/-!
# The scalars of the product of a twisted double

For a normalized 3-cocycle `ω` the scalars `θ` satisfy the identity behind associativity. At an
element `a` they restrict, on the centralizer of `a`, to the 2-cocycle
`(x, y) ↦ ω(a, x, y) ω(x, y, a) / ω(x, a, y)`, and they are symmetric in the way that makes the
sum of the `e (g, g)` central.
-/

namespace FurtherTheory.TwistedDouble

open groupCohomology TwistedQuantumDouble

variable {k : Type*} {G : Type*} [CommRing k] [Group G] {ω : G × G × G → kˣ}

/-- The identity behind associativity of the product. -/
theorem theta_assoc (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (g x y z : G) :
    theta ω g x y * theta ω g (x * y) z =
      theta ω (x⁻¹ * g * x) y z * theta ω g x (y * z) := by
  obtain ⟨h, hh⟩ : ∃ h, h = x⁻¹ * g * x := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = y⁻¹ * h * y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = z⁻¹ * l * z := ⟨_, rfl⟩
  have e1 := hω.1 g x y z
  have e2 := hω.1 x h y z
  have e3 := hω.1 x y l z
  have e4 := hω.1 x y z m
  simp only [theta, ← hh,
    show (x * y)⁻¹ * g * (x * y) = l by rw [hl, hh]; group,
    show (x * y * z)⁻¹ * g * (x * y * z) = m by rw [hm, hl, hh]; group,
    show (x * (y * z))⁻¹ * g * (x * (y * z)) = m by rw [hm, hl, hh]; group,
    show y⁻¹ * h * y = l from hl.symm,
    show (y * z)⁻¹ * h * (y * z) = m by rw [hm, hl]; group]
  simp only [show x * h = g * x by rw [hh]; group, show y * l = h * y by rw [hl]; group,
    show z * m = l * z by rw [hm]; group] at e1 e2 e3 e4
  apply Additive.ofMul.injective
  replace e1 := congrArg Additive.ofMul e1
  replace e2 := congrArg Additive.ofMul e2
  replace e3 := congrArg Additive.ofMul e3
  replace e4 := congrArg Additive.ofMul e4
  simp only [ofMul_mul, ofMul_inv] at e1 e2 e3 e4 ⊢
  linear_combination (norm := abel) -e1 + e2 - e3 + e4

/-- `θ_g(x, 1) = 1`. -/
theorem theta_one_snd (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (g x : G) :
    theta ω g x 1 = 1 := by
  simp [theta, omega_one_mid hω, omega_one_right hω]

/-- On the centralizer of `a` the scalar is the 2-cocycle of `a`. -/
theorem theta_centralizer {a x y : G} (hx : x * a = a * x) (hy : y * a = a * y) :
    theta ω a x y = ω (a, x, y) * ω (x, y, a) * (ω (x, a, y))⁻¹ := by
  have h1 : x⁻¹ * a * x = a := by rw [mul_assoc, ← hx, inv_mul_cancel_left]
  have h2 : (x * y)⁻¹ * a * (x * y) = a := by
    rw [mul_inv_rev, show y⁻¹ * x⁻¹ * a * (x * y) = y⁻¹ * (x⁻¹ * a * x) * y by group, h1,
      mul_assoc, ← hy, inv_mul_cancel_left]
  rw [theta, h1, h2]

/-- The symmetry behind the centrality of the sum of the `e (g, g)`. -/
theorem theta_self_comm (g x : G) : theta ω g g x = theta ω g x (x⁻¹ * g * x) := by
  simp only [theta, show (g * x)⁻¹ * g * (g * x) = x⁻¹ * g * x by group,
    show g⁻¹ * g * g = g by group,
    show (x * (x⁻¹ * g * x))⁻¹ * g * (x * (x⁻¹ * g * x)) = x⁻¹ * g * x by group]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The scalar at a power of the degree. -/
theorem theta_self_pow (a : G) (n : ℕ) : theta ω a a (a ^ n) = ω (a, a ^ n, a) := by
  rw [theta_centralizer rfl ((Commute.refl a).pow_left n).eq]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end FurtherTheory.TwistedDouble
