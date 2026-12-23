/-
Lefschetz functions on Stein domains.
-/
import Canon.Manifold3.SteinFillable

/-!
# Lefschetz functions on Stein domains

A complex function on a Stein domain is a Lefschetz function if its critical points are those of
the product of two complex coordinates, with distinct arguments, and if it is well placed with
respect to the boundary.  Its argument on the boundary is the projection of an open book whose
monodromy is a product of positive twists.

## Main definition

* `FurtherProofs.ContactClass.IsLefschetzFunction ρ c F C`: the function `F` is a Lefschetz
  function on `{ρ ≤ c}` with critical points `C`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.ContactClass

/-- The smooth function `F` is a *Lefschetz function* on the domain `{ρ ≤ c}` with the finite set
`C` of critical points.  On the boundary some outward vector stretches `F` radially, and `ρ` has
no local maximum on the fibres of `F`. -/
structure IsLefschetzFunction {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    (ρ : V → ℝ) (c : ℝ) (F : V → ℂ) (C : Finset V) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F
  /-- The function is a submersion off the critical points. -/
  surjective : ∀ x ∉ C, ρ x ≤ c → Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x)
  /-- The critical points are interior points of the domain. -/
  lt : ∀ p ∈ C, ρ p < c
  /-- The critical values are neither zero nor negative numbers. -/
  mem_slitPlane : ∀ p ∈ C, F p ∈ Complex.slitPlane
  /-- Distinct critical values have distinct arguments. -/
  injOn_arg : InjOn (fun p => (F p).arg) C
  /-- Near a critical point the function is the exponential of a product of two complex
  coordinates, and `ρ` has no local maximum there on an axis. -/
  exists_chart : ∀ p ∈ C, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V, p ∈ φ.source ∧
    φ p = 0 ∧ (∀ x ∈ φ.source, F x = F p * Complex.exp ((φ x).1 * (φ x).2)) ∧
      ¬IsLocalMaxOn ρ {x ∈ φ.source | (φ x).1 = 0} p ∧
        ¬IsLocalMaxOn ρ {x ∈ φ.source | (φ x).2 = 0} p
  /-- At the boundary some outward vector stretches the function radially. -/
  outward : ∀ y, ρ y = c → ∃ v : TangentSpace 𝓘(ℝ, ℂ × ℂ) y,
    (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F y v) = F y ∧
      0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ y v)
  /-- There is no local maximum of `ρ` on a fibre. -/
  not_isLocalMaxOn : ∀ x ∉ C, ρ x ≤ c → ¬IsLocalMaxOn ρ (F ⁻¹' {F x}) x

end FurtherProofs.ContactClass
