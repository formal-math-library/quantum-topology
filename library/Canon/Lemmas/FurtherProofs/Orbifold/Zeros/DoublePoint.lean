/-
Points of an orbifold whose local group has order at most two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Double

/-!
# Points with small local groups

Near a point whose local group has order at most two an orbifold is a manifold or the quotient of
one by an involution.

## Main definition

* `FurtherProofs.Orbifold.IsDoubleAt y`: the point `y` of the manifold is such a point.

## Main result

* `FurtherProofs.Orbifold.IsDoubleAt.prod`: cylinders.
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

variable (I) in
/-- Near the point `y` of the manifold at most two points are over the same point. -/
def IsDoubleAt (y : Cover I X) : Prop :=
  ∃ W ∈ 𝓝 y, ∀ u ∈ W, (W ∩ proj ⁻¹' {proj u}).encard ≤ 2

theorem IsLocallyDouble.isDoubleAt (h : IsLocallyDouble I X) (y : Cover I X) : IsDoubleAt I y := h y

/-- **Cylinders** have the local groups of their slices. -/
theorem IsDoubleAt.prod {y : Cover I X} (h : IsDoubleAt I y) (t : ℝ) :
    IsDoubleAt (X := ℝ × X) (𝓘(ℝ, ℝ).prod I) (t, y) := by
  obtain ⟨W, hW, h1⟩ := h
  refine ⟨univ ×ˢ W, prod_mem_nhds Filter.univ_mem hW, fun u hu => le_trans ?_ (h1 u.2 hu.2)⟩
  refine encard_le_encard_of_injOn (f := Prod.snd) (fun z hz => ⟨hz.1.2, congrArg Prod.snd hz.2⟩)
    fun z hz w hw e => Prod.ext ?_ e
  exact (congrArg Prod.fst hz.2).trans (congrArg Prod.fst hw.2).symm

end FurtherProofs.Orbifold
