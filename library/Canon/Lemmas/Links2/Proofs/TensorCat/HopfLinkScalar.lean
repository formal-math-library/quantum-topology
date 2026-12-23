import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Other.Proofs.Category.Modular.Basic

/-!
# The scalar of the Hopf link and the entries of the S-matrix

In a braided category with duals the pivotal structures correspond to the twists: the twist `θ`
has the pivotal structure `u ∘ θ`, with `u` the Drinfeld morphism.  The scalar
`Canon.hopfLinkScalar` of a Hopf link labelled by two objects is taken for a pivotal structure,
the entry `TensorCat.sPairing` of the S-matrix for a twist.  For corresponding structures the
entry is the endomorphism of the unit object that multiplies by this scalar.

## Main results

* `Published2.Links.TensorCat.pivotalEquivTwist`: pivotal structures correspond to twists.
* `Published2.Links.TensorCat.hopfLinkScalar_smul_id`,
  `Published2.Links.TensorCat.hopfLinkScalar_eq_endScalar_sPairing`: the two invariants of a pair
  of objects agree.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

section Structures

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A pivotal structure in the sense of `Canon.PivotalCategory` is the same as one in the sense of
`CategoryTheory.PivotalCategoryB`: the natural isomorphisms to the double duals are kept. -/
def pivotalEquiv : Canon.PivotalCategory C ≃ PivotalCategoryB C where
  toFun P :=
    { pivotalIso := P.pivotalIso
      pivotalIso_naturality := P.pivotalIso_naturality
      pivotalIso_tensor := P.pivotalIso_tensor }
  invFun _ := PivotalCategoryB.toOther C
  left_inv _ := rfl
  right_inv _ := rfl

/-- In a braided category with duals a pivotal structure `ψ` in the sense of
`Canon.PivotalCategory` is the same as a twist `θ`, through `ψ = u ∘ θ` with `u` the Drinfeld
morphism. -/
noncomputable def pivotalEquivTwist [BraidedCategory C] :
    Canon.PivotalCategory C ≃ {θ : 𝟭 C ≅ 𝟭 C // IsTwist θ} :=
  (pivotalEquiv C).trans
    { toFun := fun _ => ⟨_, isTwist_pivotalTwist C⟩
      invFun := fun θ => twistPivotal θ.1 θ.2
      left_inv := fun _ => twistPivotal_pivotalTwist
      right_inv := fun θ => by
        refine Subtype.ext (Iso.ext (NatTrans.ext (funext fun X => ?_)))
        rw [← cancel_mono (drinfeldMorphism X)]
        exact @pivotalTwist_hom_app_comp_drinfeldMorphism C _ _ _ _ (twistPivotal θ.1 θ.2) X }

end Structures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The trace of an endomorphism for a pivotal structure is its trace for the corresponding
twist. -/
theorem catTrace_eq_ribbonTrace [P : Canon.PivotalCategory C] {X : C} (f : X ⟶ X) :
    Canon.catTrace f = ribbonTrace (pivotalEquivTwist C P).1 f :=
  congrArg (fun g => quantumTraceB (f ≫ g))
    (@pivotalTwist_hom_app_comp_drinfeldMorphism C _ _ _ _ (pivotalEquiv C P) X).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [Canon.HasScalarEnd_o k (𝟙_ C)]

/-- For a pivotal structure and the corresponding twist, the entry of the S-matrix at two objects
is the multiple of the identity of the unit object by the scalar of the Hopf link labelled by
them. -/
theorem hopfLinkScalar_smul_id [P : Canon.PivotalCategory C] (X Y : C) :
    Canon.hopfLinkScalar k X Y • 𝟙 (𝟙_ C) = sPairing (pivotalEquivTwist C P).1 X Y := by
  rw [Canon.hopfLinkScalar, Canon.endScalar_smul_id, catTrace_eq_ribbonTrace, sPairing]

/-- For a twist and the corresponding pivotal structure, the scalar of the Hopf link labelled by
two objects is the scalar of the entry of the S-matrix at them. -/
theorem hopfLinkScalar_eq_endScalar_sPairing (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) (X Y : C) :
    letI := (pivotalEquivTwist C).symm ⟨θ, h⟩
    Canon.hopfLinkScalar k X Y = endScalar k (sPairing θ X Y) := by
  let P := (pivotalEquivTwist C).symm ⟨θ, h⟩
  rw [Canon.hopfLinkScalar, otherEndScalar_eq, catTrace_eq_ribbonTrace, sPairing,
    Equiv.apply_symm_apply]

end Published2.Links.TensorCat
