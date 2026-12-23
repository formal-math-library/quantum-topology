import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.HigherCat.Extension
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.TensorCat.TC.Presentation

/-!
# Composable loops in extended discrete simplicial spaces

In the 3-uple simplicial space obtained by two extensions from the discrete simplicial space of a
simplicial set, a loop at a vertex whose composite with itself is itself gives a triangle whose
three faces are its edge.

## Main results

* `HigherCat.discreteSpace.nonempty_compStruct_of_isCompositeArrow_extension`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

universe w

namespace HigherCat.discreteSpace

variable (N : SSet.{w})

/-- The level of arrows of the twice extended discrete space of `N` mapped to the constant
space on the set of edges of `N`. -/
noncomputable def extensionEdges : (discreteSpace.obj N).extension.extension.curry _⦋1⦌ ⟶
    NUpleSimplicialSpace.const 2 (discrete.obj (N _⦋1⦌)) where
  app k := 𝟙 _
  naturality k k' φ := by
    have h : ((discreteSpace.obj N).extension.extension.curry.obj (op ⦋1⦌)).map φ = 𝟙 _ := by
      change (N ⋙ discrete).map (𝟙 (op ⦋1⦌)) = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    rw [h]
    rfl

variable {N} {x : N _⦋0⦌}

/-- In the twice extended discrete space of `N` an endomorphism of a vertex that is a composite
of itself with itself gives a triangle of `N` all of whose faces are its edge. -/
theorem nonempty_compStruct_of_isCompositeArrow_extension
    (u : ((discreteSpace.obj N).extension.extension.homSpace x x).Obj)
    (h : IsCompositeArrow (discreteSpace.obj N).extension.extension u u u) :
    Nonempty (SSet.Edge.CompStruct (discreteSpace.homObjEquiv N x x u)
      (discreteSpace.homObjEquiv N x x u) (discreteSpace.homObjEquiv N x x u)) := by
  have key : ∀ {a b : ((discreteSpace.obj N).extension.extension.homSpace x x).Obj},
      IsEquivalentObj _ a b → (discreteSpace.homObjEquiv N x x a).edge =
        (discreteSpace.homObjEquiv N x x b).edge := fun h =>
    eq_of_isEquivalentObj_const_discrete (isEquivalentObj_objMap
      (homSpaceArrow (discreteSpace.obj N).extension.extension x x ≫ extensionEdges N) h)
  obtain ⟨t, h₁, h₂, h₃⟩ := h
  refine (discreteSpace.exists_comp_iff N x x x u u u).1 ⟨t, ?_, ?_, ?_⟩
  all_goals refine (discreteSpace.π₀_mk_eq_iff N x x _ _).2 (SSet.Edge.ext ?_)
  exacts [key h₁, key h₂, key h₃]

end HigherCat.discreteSpace
