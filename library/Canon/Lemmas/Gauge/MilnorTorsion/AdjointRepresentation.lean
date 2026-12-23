/-
The adjoint representation of a group of matrices, pulled back along a homomorphism.
-/
import Canon.Lemmas.Gauge.Stabilizer
import Mathlib.RepresentationTheory.Basic

/-!
# The adjoint representation

A homomorphism `ρ` from a group `Γ` to a group `G` of matrices makes `Γ` act on the Lie algebra of
`G` by `X ↦ ρ(g) X ρ(g)⁻¹`.

## Main definition

* `Gauge.conjRepresentation ρ`
-/

namespace Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {Γ : Type*} [Group Γ]

/-- The representation of a group `Γ` on the Lie algebra of `G`, the real span of
`Gauge.lieAlgebra G`, given by a homomorphism `ρ : Γ → G` and the adjoint representation: `g` acts
by `X ↦ ρ(g) X ρ(g)⁻¹`, where `ρ(g)⁻¹` is `ρ(g⁻¹)`. -/
noncomputable def conjRepresentation (ρ : Γ →* G) :
    Representation ℝ Γ (Submodule.span ℝ (lieAlgebra G)) where
  toFun g := (LinearMap.mulLeftRight ℝ ((ρ g : 𝔸), (ρ g⁻¹ : 𝔸))).restrict fun X hX => by
    have hi : ((Units.map (G.subtype : G →* 𝔸) (ρ.toHomUnits g))⁻¹ : 𝔸ˣ).1 = ρ g⁻¹ := by
      rw [← map_inv, ← map_inv]
      rfl
    have h := units_conj_mem_span_lieAlgebra (Units.map (G.subtype : G →* 𝔸) (ρ.toHomUnits g))
      (ρ g).2 (hi ▸ (ρ g⁻¹).2) hX
    rw [hi] at h
    simpa using h
  map_one' := by ext X; simp
  map_mul' g g' := by ext X; simp [mul_assoc]

/-- The value of the adjoint representation. -/
theorem coe_conjRepresentation_apply (ρ : Γ →* G) (g : Γ)
    (X : Submodule.span ℝ (lieAlgebra G)) :
    (conjRepresentation ρ g X : 𝔸) = ρ g * X * ρ g⁻¹ := by
  simp [conjRepresentation]

end Gauge
