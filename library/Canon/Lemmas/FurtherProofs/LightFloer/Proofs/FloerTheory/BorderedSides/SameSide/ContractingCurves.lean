/-
Lemmas of `ContractingCurves`, with lighter imports.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopValues

/-!
# Contracting curves

The lemmas of `FloerTheory.BorderedSides.Proofs.SameSide.ContractingCurves`
that the proofs of the Floer groups use.

## Main results

* `FloerTheory.BorderedSides.holonomy_of_gauge'`
-/

open Set Filter Topology Metric FloerAnalysis IsLocalCocycle

open scoped unitInterval

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {X : Type} {Y : Type*} {κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  {S : Set Y} {A : κ → Set X}

/-- The value of a loop for a cocycle is, up to the potential at its base point, that of its
image for the extension. -/
theorem holonomy_of_gauge' {G : Type*} [Group G] {ψ : S → S → G} (hψ : IsLocalCocycle ψ)
    {φ : X → X → G} (hφ : IsLocalCocycle φ) (hf : Continuous f) (hfS : ∀ x, f x ∈ S) {u : X → G}
    (hu : ∀ x, ∀ᶠ y in 𝓝 x, ψ ⟨f x, hfS x⟩ ⟨f y, hfS y⟩ = (u x)⁻¹ * φ x y * u y) {x : X}
    (c : Path x x) :
    hψ.holonomy ⟨f x, hfS x⟩ (Path.Homotopic.Quotient.mk (c.map (hf.subtype_mk hfS))) =
      (u x)⁻¹ * hφ.holonomy x (Path.Homotopic.Quotient.mk c) * u x :=
  hψ.holonomy_map'_of_gauge hφ (hf.subtype_mk hfS).continuousOn fun t => hu (c t)

end FloerTheory.BorderedSides

end
