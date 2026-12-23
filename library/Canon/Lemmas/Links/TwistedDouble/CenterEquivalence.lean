/-
The functor from the Drinfeld centre of twisted graded vector spaces to the modules over the twisted
quantum double is an equivalence.
-/
import Canon.Published.TwistedDouble.CenterEquivalence

/-!
# The centre is braided equivalent to the modules over the twisted quantum double

The braided functor `centerRepFunctor` from the Drinfeld centre of `Vec_G^ω` to the modules over the
twisted quantum double `D^ω(G)` is linear and an equivalence.

* `Published.TwistedDouble.isEquivalence_centerRepFunctor`: it is an equivalence.
* `Published.TwistedDouble.isTensorFunctor_centerRepFunctor`: it is a tensor functor.
* `Published.TwistedDouble.centerRepFunctorDualIso`: the module that it gives for a dual object.
* `Published.TwistedDouble.isBraidedEquivalent_center_rep`: the two categories are braided
  equivalent.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology Opposite

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The functor from the centre to modules is an equivalence. -/
theorem isEquivalence_centerRepFunctor : (centerRepFunctor hω).IsEquivalence := by
  have := isEquivalence_centerModuleFunctor hω
  have : (unmopFunctor (DrinfeldCenter (VecG k ω))).IsEquivalence := {}
  exact inferInstanceAs (opOp (DrinfeldCenter (VecG k ω)) ⋙
    (rightDualOpFunctor _ ⋙ unmopFunctor _).op ⋙ centerModuleFunctor hω).IsEquivalence

/-- The functor from the centre to modules is additive. -/
instance : (centerRepFunctor hω).Additive where
  map_add {X Y f g} := Subtype.ext <| LinearMap.ext fun v => by
    refine (congrArg (Matrix.mulVec · v) (congrArg VecG.mat
      (congrArg (DrinfeldCenter.forget _).map (rightAdjointMate_add f g)))).trans ?_
    refine (congrArg (Matrix.mulVec · v) ((congrArg VecG.mat
      (DrinfeldCenter.forget_map_add _ _)).trans (VecG.mat_add _ _))).trans ?_
    exact Matrix.add_mulVec _ _ v

/-- The functor from the centre to modules is linear. -/
instance : (centerRepFunctor hω).Linear k where
  map_smul {X Y} f r := Subtype.ext <| LinearMap.ext fun v => by
    refine (congrArg (Matrix.mulVec · v) (congrArg VecG.mat
      (congrArg (DrinfeldCenter.forget _).map (rightAdjointMate_smul k r f)))).trans ?_
    refine (congrArg (Matrix.mulVec · v) ((congrArg VecG.mat
      (DrinfeldCenter.forget_map_smul k r _)).trans (VecG.mat_smul _ _))).trans ?_
    exact Matrix.smul_mulVec _ _ v

/-- The functor from the centre to modules is a tensor functor. -/
theorem isTensorFunctor_centerRepFunctor : IsTensorFunctor k (centerRepFunctor hω) := by
  have := isEquivalence_centerRepFunctor hω
  exact IsTensorFunctor.of_isEquivalence _

/-- The module of the dual of an object `X` of the centre consists of the linear functions on
`X`. -/
def centerRepFunctorDualIso (X : DrinfeldCenter (VecG k ω)) :
    (centerRepFunctor hω).obj Xᘁ ≅ centerModule hω X :=
  (centerModuleFunctor hω).mapIso (rightDualIso HasRightDual.exact
    (BraidedCategory.exactPairing_swap X Xᘁ)).symm.op

/-- The Drinfeld centre of `Vec_G^ω` is braided equivalent to the category of modules over the
twisted quantum double `D^ω(G)`. -/
theorem isBraidedEquivalent_center_rep : IsBraidedEquivalent k (DrinfeldCenter (VecG k ω))
    (TwistedQuantumDouble.Rep (onTriples ω) hω) :=
  ⟨centerRepFunctor hω, inferInstance, isTensorFunctor_centerRepFunctor hω,
    isEquivalence_centerRepFunctor hω⟩

end Published.TwistedDouble
