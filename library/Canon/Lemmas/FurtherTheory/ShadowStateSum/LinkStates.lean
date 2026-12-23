/-
The states of polyhedra without boundary.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.ModularStateSum

/-!
# The state sum of a closed polyhedron

On a simple polyhedron without boundary there is no link, so all colourings of the regions are
states.

## Main results

* `FurtherTheory.shadowStateSum_of_boundary`: the state sum without a link.
* `FurtherTheory.shadowStateSum_of_closed`: the state sum of a closed simple polyhedron.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory hiding ConnectedComponents
open MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}

/-- Without a link all colourings are states. -/
theorem linkStates_eq_univ {ι : Type*} (h : (T.boundary 2).space = ∅)
    (b : ConnectedComponents (T.boundary 2).space → ι) : linkStates T b = Set.univ :=
  Set.eq_univ_of_forall fun _ x => (Set.eq_empty_iff_forall_notMem.1 h _ x.2).elim

variable [DecidableEq E] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hC : IsModular k θ) {r : TensorCat.SimpleClass C → k}
  (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a)
  (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
  (b : ConnectedComponents (T.boundary 2).space → TensorCat.SimpleClass C)

/-- The state sum without a link. -/
theorem shadowStateSum_of_boundary (h : (T.boundary 2).space = ∅) :
    haveI := hC.1.1
    shadowStateSum hC r ε F g b = ∑ᶠ φ : Regions T.space → TensorCat.SimpleClass C,
      (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        contraction k hC.1.2 TensorCat.SimpleClass.out r ε F
          (faceColour φ (TensorCat.SimpleClass.unit k C)) := by
  rw [shadowStateSum, linkStates_eq_univ h, finsum_mem_univ]

/-- **The state sum of a closed simple polyhedron** runs over all colourings of its regions. -/
theorem shadowStateSum_of_closed (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) :
    haveI := hC.1.1
    shadowStateSum hC r ε F g b = ∑ᶠ φ : Regions T.space → TensorCat.SimpleClass C,
      (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        contraction k hC.1.2 TensorCat.SimpleClass.out r ε F
          (faceColour φ (TensorCat.SimpleClass.unit k C)) :=
  shadowStateSum_of_boundary hC hr hr' ε F g b (SimpleComplex.space_boundary_eq_empty hT hX)

end FurtherTheory
