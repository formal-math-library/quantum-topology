/-
The quasi-Hopf algebra of functions on a finite group with the associator of a 3-cocycle.
-/
import Canon.Lemmas.Hadic.FunctionAssociator
import Canon.Lemmas.Hadic.QuasiAntipodeConst

/-!
# The quasi-Hopf algebra of functions on a finite group

For a finite group `G`, a commutative ring `k` and a function `ω` of three elements of `G` with
invertible values in `k`, the algebra `G → k` of functions on `G` has the coproduct
`Δ f = ∑ f (x y) δ_x ⊗ δ_y`, the counit `f ↦ f 1`, the antipode `S f = (x ↦ f x⁻¹)` and the
element `Φ_ω = ∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z`.  When `ω` is a normalised 3-cocycle, `Φ_ω` is an
associator and `G → k` is a quasi-Hopf algebra.

* `Hadic.FunctionMonoid.isQuasiAntipode_iff`: for two functions `α₀`, `β₀`, the triple
  `(S, α₀, β₀)` is an antipode for `Φ_ω` exactly when `ω(g, g⁻¹, g) β₀(g) α₀(g) = 1` and
  `ω(g⁻¹, g, g⁻¹)⁻¹ α₀(g) β₀(g) = 1` for all `g`.
* `Hadic.FunctionMonoid.isQuasiAntipode_of_cocycle`: for a normalised 3-cocycle `ω` the triple
  `(S, ∑ ω(g, g⁻¹, g)⁻¹ δ_g, 1)` is an antipode.
* `Hadic.FunctionMonoid.isQuasiAntipode_cocycle_self_iff`: for a normalised 3-cocycle `ω` the
  triple `(S, ∑ ω(g, g⁻¹, g) δ_g, 1)` is an antipode exactly when `ω(g, g⁻¹, g)² = 1` for all
  `g`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic.FunctionMonoid

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Functions on a finite group.**  For a function `ω` of three elements of a finite group
`G` with invertible values in `k` and two functions `α₀`, `β₀` on `G`, the antipode
`f ↦ (x ↦ f x⁻¹)` of the algebra of functions, applied to the coefficients of series, with the
constant series `α₀` and `β₀` is an antipode for the coproduct and the counit of functions and
the associator `Φ_ω = ∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z` if and only if
`ω(g, g⁻¹, g) β₀(g) α₀(g) = 1` and `ω(g⁻¹, g, g⁻¹)⁻¹ α₀(g) β₀(g) = 1` for all `g` in `G`. -/
theorem isQuasiAntipode_iff (ω : G → G → G → kˣ) (α₀ β₀ : G → k) :
    FormalSeries.IsQuasiAntipode k (PowerSeries.map (comulFin k G).toRingHom)
        (PowerSeries.map (Pi.evalAlgHom k (fun _ : G => k) 1).toRingHom)
        (C (assoc k G fun x y z => (ω x y z : k)))
        (FormalSeries.mapLinear (antipode k G).toLinearMap) (FormalSeries.const α₀)
        (FormalSeries.const β₀) ↔
      (∀ g : G, (ω g g⁻¹ g : k) * (β₀ g * α₀ g) = 1) ∧
        ∀ g : G, ((ω g⁻¹ g g⁻¹)⁻¹ : kˣ) * (α₀ g * β₀ g) = 1 := by
  rw [FormalSeries.isQuasiAntipode_const_iff]
  constructor
  · rintro ⟨-, -, -, -, -, hΦ, Ψ₀, hΦΨ, -, hΨ⟩
    rw [eq_assoc_inv ω Ψ₀ hΦΨ] at hΨ
    exact ⟨(mulLegsPlain_assoc_eq_one_iff _ α₀ β₀).1 hΦ,
      (mulLegsPlain_assoc_inv_eq_one_iff _ α₀ β₀).1 hΨ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨map_one (antipode k G), fun a b => by
        rw [AlgHom.toLinearMap_apply, map_mul, mul_comm]; rfl,
      antipode_involutive.bijective, antipode_mulLegsPlain_comulFin α₀,
      mulLegsPlain_antipode_comulFin β₀, (mulLegsPlain_assoc_eq_one_iff _ α₀ β₀).2 h1,
      assoc k G (fun x y z => ((ω x y z)⁻¹ : kˣ)), (assoc_units_mul ω).1, (assoc_units_mul ω).2,
      (mulLegsPlain_assoc_inv_eq_one_iff _ α₀ β₀).2 h2⟩

/-- **The quasi-Hopf algebra of functions on a finite group.**  Let `ω` be a normalised
3-cocycle of a finite group `G` with values in the units of `k`:
`ω(g₁ g₂, g₃, g₄) ω(g₁, g₂, g₃ g₄) = ω(g₁, g₂, g₃) ω(g₁, g₂ g₃, g₄) ω(g₂, g₃, g₄)` and
`ω(g, 1, h) = 1`.  Then the antipode `f ↦ (x ↦ f x⁻¹)` of functions with
`α = ∑ ω(g, g⁻¹, g)⁻¹ δ_g` and `β = 1` is an antipode for the associator
`Φ_ω = ∑ ω(x, y, z) δ_x ⊗ δ_y ⊗ δ_z`. -/
theorem isQuasiAntipode_of_cocycle (ω : G → G → G → kˣ)
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (hω1 : ∀ g h : G, ω g 1 h = 1) :
    FormalSeries.IsQuasiAntipode k (PowerSeries.map (comulFin k G).toRingHom)
      (PowerSeries.map (Pi.evalAlgHom k (fun _ : G => k) 1).toRingHom)
      (C (assoc k G fun x y z => (ω x y z : k)))
      (FormalSeries.mapLinear (antipode k G).toLinearMap)
      (FormalSeries.const fun g => ((ω g g⁻¹ g)⁻¹ : kˣ)) 1 := by
  rw [← map_one (FormalSeries.const : (G → k) →+* FormalSeries (G → k)), isQuasiAntipode_iff]
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [Pi.one_apply, one_mul, Units.mul_inv]
  · rw [Pi.one_apply, mul_one, ← Units.val_mul, ← mul_inv, mul_comm, cocycle_mul_inv ω hω hω1,
      inv_one, Units.val_one]

/-- For a normalised 3-cocycle `ω` of a finite group `G` with values in the units of `k`, the
antipode `f ↦ (x ↦ f x⁻¹)` of functions with `α = ∑ ω(g, g⁻¹, g) δ_g`, without the inverse, and
`β = 1` is an antipode for the associator `Φ_ω` if and only if `ω(g, g⁻¹, g)² = 1` for all `g`
in `G`. -/
theorem isQuasiAntipode_cocycle_self_iff (ω : G → G → G → kˣ)
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (hω1 : ∀ g h : G, ω g 1 h = 1) :
    FormalSeries.IsQuasiAntipode k (PowerSeries.map (comulFin k G).toRingHom)
        (PowerSeries.map (Pi.evalAlgHom k (fun _ : G => k) 1).toRingHom)
        (C (assoc k G fun x y z => (ω x y z : k)))
        (FormalSeries.mapLinear (antipode k G).toLinearMap)
        (FormalSeries.const fun g => (ω g g⁻¹ g : k)) 1 ↔
      ∀ g : G, ω g g⁻¹ g ^ 2 = 1 := by
  have hinv : ∀ g : G, (ω g⁻¹ g g⁻¹)⁻¹ = ω g g⁻¹ g := fun g =>
    (eq_inv_of_mul_eq_one_left (cocycle_mul_inv ω hω hω1 g)).symm
  rw [← map_one (FormalSeries.const : (G → k) →+* FormalSeries (G → k)), isQuasiAntipode_iff]
  simp only [Pi.one_apply, one_mul, mul_one, hinv, ← sq, and_self]
  exact forall_congr' fun g => by rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]

end Hadic.FunctionMonoid
