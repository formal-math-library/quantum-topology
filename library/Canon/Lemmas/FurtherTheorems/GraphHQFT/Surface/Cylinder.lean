/-
Cylinders over coloured surfaces.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.SegmentsUnion

/-!
# Cylinders over coloured surfaces

The cylinder over a coloured surface, with the segments over its marked points, is a coloured
cobordism.

## Main definitions

* `FurtherTheorems.GraphHQFT.LabelledSurface.cylinder`: the coloured cobordism.

## Main results

* `FurtherTheorems.GraphHQFT.LabelledSurface.isCylinder_cylinder`: it is a cylinder.
* `FurtherTheorems.GraphHQFT.LabelledSurface.isUnion_cylinder`: the cylinder over a disjoint union.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.LabelledSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  (M : LabelledSurface S φ)

/-- **The cylinder** over a coloured surface. -/
def cylinder : GraphCobordism M M where
  toExactGraph := M.segments
  source :=
    { toIso := XManifold.XHomeomorph.refl M.bare
      tip := M.postEnd false rfl
      tip_snd _ := rfl
      tile_eq a q _ := slice_tile a false rfl q
      map_eq _ _ := rfl
      colourIso γ h := postColourIso γ h }
  target :=
    { toIso := XManifold.XHomeomorph.refl M.bare
      tip := M.postEnd true rfl
      tip_snd _ := rfl
      tile_eq a q _ := slice_tile a true rfl q
      map_eq _ _ := rfl
      colourIso γ h := postColourIso γ h }

/-- **The cylinder is a cylinder.** -/
theorem isCylinder_cylinder : M.cylinder.IsCylinder := by
  refine ⟨M.bare.cylinderData, M.postGraph.rep, fun _ => rfl, fun _ => rfl, rfl,
    fun r => ⟨r, fun q _ t => congrArg (fun t => M.bare.slice t (M.tile r q)) ?_⟩,
    fun m t h => rfl, fun {a r e p} γ hγ {p'} γ' hγ' β hβ h₁ => ?_⟩
  · cases M.sign r
    · exact projIcc_of_mem _ (turned_mem (ε := false) t.2)
    · exact projIcc_val _ t
  · obtain rfl := arc_of_carries hγ
    exact (splitIso_unitIso _ _ _ _).symm

variable {M} {N L : LabelledSurface S φ}

/-- The cylinder over a disjoint union is the disjoint union of the cylinders. -/
theorem isUnion_cylinder (D : M.DisjointUnion N L) :
    GraphCobordism.IsUnion M.cylinder N.cylinder L.cylinder D D := by
  refine ⟨D.segments, ⟨fun _ => rfl, ?_⟩, ⟨fun _ => rfl, ?_⟩, ⟨fun _ => rfl, ?_⟩,
    ⟨fun _ => rfl, ?_⟩⟩
  · intro a b _ hc p r γ hγ p' r' γ' hγ' hr h₁
    exact D.isPart_i.postColourIso_eq (t := 0) hc γ hγ γ' hγ' hr h₁
  · intro a b _ hc p r γ hγ p' r' γ' hγ' hr h₁
    exact D.isPart_j.postColourIso_eq (t := 0) hc γ hγ γ' hγ' hr h₁
  · intro a b _ hc p r γ hγ p' r' γ' hγ' hr h₁
    exact D.isPart_i.postColourIso_eq (t := 1) hc γ hγ γ' hγ' hr h₁
  · intro a b _ hc p r γ hγ p' r' γ' hγ' hr h₁
    exact D.isPart_j.postColourIso_eq (t := 1) hc γ hγ γ' hγ' hr h₁

end FurtherTheorems.GraphHQFT.LabelledSurface

end
