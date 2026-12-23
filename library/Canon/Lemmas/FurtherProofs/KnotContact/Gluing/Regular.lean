/-
The setting of gluing, regular discs, and the directions of necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Stretch

/-!
# Regular discs

Gluing needs more of a setting than compactness: discs stay in a ball, they tend to their ends with
one exponent, and there are displacements along the boundary.  A disc is regular when equations that
read its values make its linearised equations invertible.  A rule for the directions of discs gives
that of a neck, in which it gets longer.

## Main definitions

* `KnotContact.Gluing.IsGluingSetting 𝒯 L R V N δ`: the setting of gluing.
* `KnotContact.Gluing.MarkedDisc.IsRegular 𝒯 L N D`: regular discs.
* `KnotContact.Gluing.IsNeckDirection`: the direction in which a neck gets longer.
* `KnotContact.Gluing.IsNearlyAffine A T T' W`: symmetries that carry maps nearly to `W` nearly fix
  infinity.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target TendstoTarget Cylinders IsSetting IsConfined)

/-- The setting of compactness with displacements `N` along the boundary, where discs stay in the
ball of radius `R` and tend to their ends with the exponent `δ`. -/
structure IsGluingSetting (𝒯 : Set Target) (L : Set Phase) (R : ℝ) {ν : Type*} (V : Cylinders ν)
    (N : Phase → Phase) (δ : ℝ) : Prop extends IsSetting 𝒯 L R V where
  isConfined : IsConfined 𝒯 L R V
  isRetraction : IsRetraction L N
  pos : 0 < δ
  hasRate : HasRate 𝒯 L R V δ
  /-- The covectors of a cylinder grow if and only if its action is positive. -/
  exists_exponent : ∀ i, ∃ κ : ℝ, 0 < κ * V.action i ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
    V.map i (a * z) = scaleFibre (a ^ κ) (V.map i z)

/-- The equations of the disc make its linearised equations invertible, both with sections that
decay at infinity and with all bounded ones, for all small exponents. -/
def MarkedDisc.IsRegular (𝒯 : Set Target) (L : Set Phase) (N : Phase → Phase) {k n : ℕ}
    (D : MarkedDisc k n) : Prop :=
  D.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
    (∃ m C M, D.closedPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ δ)) ∧
      ∃ m C M, D.openPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ 0)

/-- By the rule `κ` the arcs in `A` near the building of the discs `D` and `E i` along which the
neck gets longer have the direction `σ`. -/
def IsNeckDirection (N : Phase → Phase) {ι : Type*} {k n : ℕ} {k' n' : ι → ℕ} (D : MarkedDisc k n)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k) (S₀ S₁ : Subgroup ℝˣ) (A : Set HalfMap)
    (κ : HalfMap → (ℍ → Phase) → ℤ) (σ : ℤ) : Prop :=
  ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ (γ : ℝ → HalfMap) (t R a b c : ℝ) (a' b' : ι → ℝ) (r : ℝ),
    IsSmoothArcAt γ t → (∀ᶠ s in 𝓝 t, γ s ∈ A) → IsCrossing (S₀ ⊓ S₁) (γ t) (arcVelocity γ t) →
      HasNeckAt N ρ D E p S₀ S₁ ε (γ t) R a b c a' b' →
        IsNeckVelocity N ρ D E S₀ S₁ γ t R a b c a' b' r →
          0 < (σ * κ (γ t) (arcVelocity γ t) : ℝ) * r

/-- Möbius transformations that carry discs in `A` for the target `T` nearly to the disc `W` for the
target `T'`, with the covectors multiplied by positive numbers, are nearly affine. -/
def IsNearlyAffine (A : Set HalfMap) (T T' : Target) (W : HalfMap) : Prop :=
  ∀ (u : ℕ → HalfMap) (g : ℕ → SL(2, ℝ)) (s : ℕ → ℝ), (∀ n, u n ∈ A) → (∀ n, 0 < s n) →
    TendstoTarget (fun n => T.scale (s n)⁻¹) T' →
      Tendsto (fun n => (u n).move (g n) (s n)) atTop (𝓝 W) →
        ∃ k : ℕ → SL(2, ℝ), (∀ n, k n 1 0 = 0) ∧ Tendsto (fun n => (g n)⁻¹ * k n) atTop (𝓝 1)

end KnotContact.Gluing

end
