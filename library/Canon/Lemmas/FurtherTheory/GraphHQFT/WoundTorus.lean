/-
The cylinder over the torus, with a map that runs along a loop.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.Strand

/-!
# The cylinder over the torus with a map that runs along a loop

## Main definitions

* `FurtherTheory.GraphHQFT.woundTorus`: the product of the torus and an interval as a coloured
  cobordism without graph, with the map that runs along a given loop over the interval.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open DefectTQFT.SurfaceModel (torusX)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
  (α : Path x x)

/-- The cylinder over the torus with the map that runs along `α` over the interval. -/
def wound : XCobordism.{0} X x 2 :=
  { (torusX x).cylinderCobordism.toCobordism with
    charMap := ⟨fun w => α (pair (M := torusX x) w).1, by fun_prop⟩
    charMap_basepoint₀ := fun _ _ => α.source
    charMap_basepoint₁ := fun _ _ => α.target }

/-- This cylinder as a coloured cobordism from the torus with the constant map to itself. -/
def woundTorus :
    ColouredCobordism (.ofXManifold S φ (torusX x)) (.ofXManifold S φ (torusX x)) :=
  .ofXCobordism S φ (wound α)
    { toDiffeomorph := .refl _ _ _
      isPreserving := (torusX x).orientation.isPreserving_id
      image_basepoints := image_id _
      charMap_comp := fun _ => α.source }
    { toDiffeomorph := .refl _ _ _
      isPreserving := (torusX x).orientation.isPreserving_id
      image_basepoints := image_id _
      charMap_comp := fun _ => α.target }

end FurtherTheory.GraphHQFT

end
