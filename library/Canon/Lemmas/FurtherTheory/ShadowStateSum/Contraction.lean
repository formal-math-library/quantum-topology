/-
The contraction of a shadow state sum for the pairing of a ribbon category.
-/
import Canon.Lemmas.FurtherTheory.DualityPairing
import Canon.Topology.PiecewiseLinear.Shadow.ModularStateSum

/-!
# The contraction and the vertex-and-edge factor

The duality pairing for the pivotal structure of a ribbon category is the value of the theta graph,
so the contraction of a colouring is its vertex-and-edge factor.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex

universe w v u

namespace FurtherTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] (k : Type w) [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : ι → C) (r : ι → k)

/-- The duality pairing of two opposite germs is the value of their theta graph. -/
theorem germPairing_eq {x y z : ι × Bool} (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    germPairing k hθ V f g = multiplicityPairing k θ V f g :=
  DualityPairing.dualityPairing_twistPivotal V k hθ.1 f g

/-- Dual vectors for the one pairing are those for the other. -/
theorem dualVector_eq {x y z : ι × Bool} {κ : Type*}
    (b : Module.Basis κ k (multiplicitySpace V x y z)) (i : κ) :
    dualVector k hθ V b i = dualGermVector k θ V b i := by
  have h : germPairing k hθ V (x := x) (y := y) (z := z) = multiplicityPairing k θ V :=
    funext fun f => funext fun g => germPairing_eq k hθ V f g
  unfold dualVector dualGermVector
  rw [h]

variable (ε : T.RegionOrientation) (F : T.GermFrame) (col : Finset E → ι)

/-- The vectors of the germs agree. -/
theorem edgeVector_eq (s : EdgeStates k V ε F col) (w x : E) :
    edgeVector k hθ V r ε F col s w x = germVector k θ V r ε F col s w x := by
  simp only [edgeVector, germVector, dualVector_eq]

/-- The contraction is the vertex-and-edge factor. -/
theorem contraction_eq :
    contraction k hθ V r ε F col = vertexEdgeFactor k θ V r ε F col := by
  simp only [contraction, vertexEdgeFactor, arcValue, pairValue, vertexValue, quadValue,
    germPairing_eq, edgeVector_eq]

end FurtherTheory
