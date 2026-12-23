/-
Loops in a part of a surface and functions with their peaks on them.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopSystem

/-!
# Functions with their peaks on loops

In the part of a closed surface where a function is positive there are loops through a point.  A
function that has its peaks exactly on them and only saddles elsewhere in this part shows how loops
are added.

## Main definitions

* `FurtherProofs.ContactClass.IsPositiveSystem h g w χ a S`: loops where `h` is positive.
* `FurtherProofs.ContactClass.IsPeakFunction h Γ c ν`: a function `ν` with its peaks on `Γ`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The loops `g i` lie where `h` is positive, and the rest of this part is joined to the zeros of
`h` off them. -/
structure IsPositiveSystem {κ : Type*} (h : X → ℝ) (g : κ → ℝ → X) (w : X) (χ : ℂ → X)
    (a : κ × Bool → ℂ) (S : κ → ℝ × ℝ → X) : Prop extends
    IsLoopSystem (E := EuclideanSpace ℝ (Fin 2)) g w χ a S where
  /-- The loops lie in the positive part. -/
  pos : ∀ i u, 0 < h (g i u)
  /-- The rest of this part is joined to the zeros. -/
  exists_reaching : ∀ x, 0 < h x → x ∉ ⋃ i, g i '' Icc 0 1 →
    ∃ C ⊆ {y | 0 ≤ h y} \ ⋃ i, g i '' Icc 0 1, IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, h y = 0

/-- The function `ν` takes its largest value `c` exactly on `Γ`, agrees with `h` where `h` is not
positive, and has only saddles between. -/
structure IsPeakFunction (h : X → ℝ) (Γ : Set X) (c : ℝ) (ν : X → ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous ν
  /-- Its values are at most `c`. -/
  le : ∀ x, ν x ≤ c
  /-- The largest value is taken on `Γ`. -/
  eq_iff : ∀ x, ν x = c ↔ x ∈ Γ
  /-- The function is smooth off `Γ`. -/
  contMDiffAt : ∀ x ∉ Γ, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ ν x
  /-- It agrees with `h` where `h` is not positive. -/
  eventuallyEq : ∀ x, h x ≤ 0 → ν =ᶠ[𝓝 x] h
  /-- It is positive where `h` is positive. -/
  pos : ∀ x, 0 < h x → 0 < ν x
  /-- At a critical point between it is, in a complex coordinate, its value plus the real part of the
  square. -/
  exists_saddle : ∀ q, 0 < h q → q ∉ Γ → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ν q = 0 → ∃ c : ℂ → X,
    (∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z) ∧ c 0 = q ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0) ∧ ∀ᶠ z in 𝓝 0, ν (c z) = ν q + (z ^ 2).re

end FurtherProofs.ContactClass
