/-
The 4-manifold of a composite of relative 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.StackBody
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Union

/-!
# The total space of a composite

The total space of a composite of relative 2-handlebodies consists of the total spaces of its parts,
as disjoint open subsets, and of the wall between them, which is the frontier of each of them.  So
the total spaces of the parts are glued along the wall, a copy of the 3-dimensional handlebody at
the top of the first part and at the bottom of the second.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.isUnion_stack`: the two parts.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_maps_stack`: this description.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_stack`: given total spaces of the
  parts, the composite has a total space of this kind.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {s t u : ℕ}

/-- A composite consists of its two parts, the second one on top of the first. -/
theorem isUnion_stack (W : Handlebody s t) (W' : Handlebody t u) :
    IsUnion W W' (W.stack W') id (raise W.height) where
  body := W.isBodyEmbedding_id W'.toOneHandlebody
  body' := W.isBodyEmbedding_raise W'.toOneHandlebody
  front := W.isEmbedding_id W'.toOneHandlebody
  front' := W.isEmbedding_raise W'.toOneHandlebody
  disjoint := W.disjoint_range_bodyMap _
  link_eq := rfl

variable {W : Handlebody s t} {W' : Handlebody t u}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) 1 X'] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) 1 Y] {o : Manifold.Orientation (𝓡∂ 4) X}
  {o' : Manifold.Orientation (𝓡∂ 4) X'} {oY : Manifold.Orientation (𝓡∂ 4) Y} {n n' : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
  {T' : Fin n' → Circle × EuclideanHalfSpace 3 → W'.region.Body} {f' : W'.region.Body → X'}
  {h' : Fin n' → ℂ × Kirby.UnknotZeroTrace.Disc → X'} {k : (W.stack W').region.Body → Y}
  {l : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y}

/-- **The total space of a composite** contains the total spaces of its parts as disjoint open
subsets, and the rest is the wall, the frontier of each of them. -/
theorem IsTotalSpace.exists_maps_stack (hW : W.IsTotalSpace o T f h)
    (hW' : W'.IsTotalSpace o' T' f' h')
    (hY : (W.stack W').IsTotalSpace oY ((W.isUnion_stack W').tubes T T') k l) :
    ∃ (g : X → Y) (g' : X' → Y),
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ Injective g ∧ o.Preserves oY g ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g' ∧ Injective g' ∧ o'.Preserves oY g' ∧
      Disjoint (range g) (range g') ∧ (range g ∪ range g')ᶜ = k '' W.wall W'.toOneHandlebody ∧
      frontier (range g) = k '' W.wall W'.toOneHandlebody ∧
      frontier (range g') = k '' W.wall W'.toOneHandlebody := by
  have h : (W.isUnion_stack W').rest = W.wall W'.toOneHandlebody := W.compl_range_union_range _
  obtain ⟨g, g', h1, h2, h3, h4, h5, h6, -, -, h7⟩ := (W.isUnion_stack W').exists_maps hW hW' hY
    (h.le.trans (W.wall_subset_closure_id _)) (h.le.trans (W.wall_subset_closure_raise _))
  rw [h] at h7
  exact ⟨g, g', h1, h2, h3, h4, h5, h6, h7⟩

/-- The composite has a total space with the half tubes of its parts. -/
theorem IsTotalSpace.exists_stack (hW : W.IsTotalSpace o T f h)
    (hW' : W'.IsTotalSpace o' T' f' h') :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 4) Y)
      (_ : IsManifold (𝓡∂ 4) ∞ Y) (_ : IsManifold (𝓡∂ 4) 1 Y) (_ : T2Space Y)
      (oY : Manifold.Orientation (𝓡∂ 4) Y) (k : (W.stack W').region.Body → Y)
      (l : Fin (n + n') → ℂ × Kirby.UnknotZeroTrace.Disc → Y),
      (W.stack W').IsTotalSpace oY ((W.isUnion_stack W').tubes T T') k l :=
  (W.isUnion_stack W').exists_isTotalSpace hW hW'

end FurtherNotions.RelativeHandlebody.Handlebody

end
