import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous square roots on subsets

For a complex function `u` on a topological space and a subset `Y`, a continuous square root of
`u` on `Y` is a function `σ`, continuous on `Y`, with `σ² = u` there.  Whether one exists is the
simplest obstruction read off the double covering `z ↦ z²` of the punctured plane: a closed curve
along which `u` has no continuous square root is a curve along which `u` winds an odd number of
times around the origin.

This file contains what is needed to compute with this obstruction on sets glued from simple
pieces, without homology.

## Main definitions

* `SqrtSection.IsSqrtOn u σ Y`, `SqrtSection.HasSqrtOn u Y`: continuous square roots on a set.
* `SqrtSection.IsHandle u B τ e e'`: the set `τ` is a handle on `B` with ends `e` and `e'`.
-/

open Set Topology Metric

namespace FurtherProofs.DInvariant.SqrtSection

variable {X : Type*} [TopologicalSpace X]

variable {u σ σ' : X → ℂ} {Y Z P Q : Set X}

/-! ### Handles -/

/-! ### Existence of square roots -/

/-- A function on the image of a compact set under a continuous map into a Hausdorff space is
continuous on the image as soon as its composition with the map is continuous on the compact
set. -/
theorem continuousOn_image_of_comp {V Z : Type*} [TopologicalSpace V] [TopologicalSpace Z]
    [T2Space X] {K : Set V} (hK : IsCompact K) {g : V → X} (hg : ContinuousOn g K) {σ : X → Z}
    (h : ContinuousOn (σ ∘ g) K) : ContinuousOn σ (g '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g' : K → g '' K := fun v => ⟨g v, mem_image_of_mem g v.2⟩
  have hg' : Continuous g' := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  have hsurj : Function.Surjective g' := by
    rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  have hq : IsQuotientMap g' := hg'.isClosedMap.isQuotientMap hg' hsurj
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact continuousOn_iff_continuous_domRestrict.mp h

end FurtherProofs.DInvariant.SqrtSection
