/-
Gluing carries loxodromic elements to loxodromic elements.
-/
import Canon.Lemmas.Kleinian.Gluing.JoinAlgebra
import Canon.Lemmas.Kleinian.Gluing.Oriented

/-!
# Carried loxodromic elements

The pairing map keeps the parity of the elements that it carries, and a homeomorphism of the
sphere that intertwines them conjugates a loxodromic element to the carried one, which is then
loxodromic as well: loxodromy is topological.  The homeomorphism is the gluing map of the setting.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.isLoxodromic_of_carries`: the statement.
-/

open Hyperbolic

noncomputable section

namespace Kleinian.Gluing.GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- **A carried loxodromic element is loxodromic**, given homeomorphisms of the sphere which
intertwine the elements carried by the pairing maps. -/
theorem IsValid.isLoxodromic_of_carries (hv : 𝒢.IsValid) (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hequiv : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x))
    {j : J} {y y' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hy : IsLoxodromic y) (hys : y ∈ 𝒢.stab j) (hy's : y' ∈ 𝒢.stab (𝒢.τ j))
    (hc : 𝒢.Carries j y y') : IsLoxodromic y' :=
  hy.of_semiconj ((hv.parity hys hc).1 hy.mem_orientationPreserving) (Φ j)
    (hequiv j y y' hys hy's hc)

/-- The form in which a step of gluing at the disc `j` asks for it. -/
theorem IsValid.isLoxodromic_of_carries_partner (hv : 𝒢.IsValid)
    (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hequiv : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x)) (j : J) :
    ∀ y ∈ 𝒢.stab (𝒢.τ j), IsLoxodromic y → ∀ y' ∈ 𝒢.stab j, 𝒢.Carries (𝒢.τ j) y y' →
      IsLoxodromic y' :=
  fun _ hys hy _ hy's hc =>
    hv.isLoxodromic_of_carries Φ hequiv hy hys (by rwa [hv.τ_τ]) hc

end Kleinian.Gluing.GluingData
