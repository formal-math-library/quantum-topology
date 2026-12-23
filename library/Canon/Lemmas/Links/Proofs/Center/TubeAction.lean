import Canon.Lemmas.Center.Coloop
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Published.TubeAlgebra.CenterActionLaws

/-!
# Loops around a half-braided object and the action of the tube algebra

Let `C` be a pivotal linear monoidal category. An object `X` with a half-braiding and a morphism
`g : S ⊗ T ⟶ T ⊗ S` give the operator `CategoryTheory.HalfBraiding.coloopEnd` on `Hom (T, X)`. It is
the operator `Published.TubeAlgebra.actionOnHomTo` of the string net on the annulus with the strand
`S` across the radius and `g` in the rectangle. The operator `CenterInduction.tubeEnd` on
`Hom (Z, 𝟙)` is the case of the unit object `X = 𝟙`.

The strand `S` is closed to a loop with a two-sided dual of `S`. In the action of the tube algebra
this is the right dual with its pivotal structure. Any other two-sided dual of `S` differs from it
by an automorphism of `S`, which is then put on the strand.

## Main definitions

* `Published.Links.TubeAction.dualShift`: the automorphism by which two two-sided duals differ.
* `Published.Links.TubeAction.bend`: bending of strands.

## Main results

* `Published.Links.TubeAction.coloopEnd_rightDual`, `Published.Links.TubeAction.coloopEnd_eq`: the
  operators on `Hom (T, X)`, for the right dual and for any two-sided dual.
* `Published.Links.TubeAction.tubeEnd_rightDual`, `Published.Links.TubeAction.tubeEnd_eq`: the
  operators on `Hom (Z, 𝟙)`, for the right dual and for any two-sided dual.
-/

universe w v u

namespace Published.Links.TubeAction

open CategoryTheory MonoidalCategory TensorCat Pivotal Published.TubeAlgebra CenterInduction

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (S S' S'' : C) [ExactPairing S S']
  [ExactPairing S' S] [ExactPairing S S''] [ExactPairing S'' S]

/-- The automorphism of `S` by which the two-sided duals `S'` and `S''` of `S` differ. -/
def dualShift : S ≅ S where
  hom := rightMate S' S S'' S (rightMate S S'' S S' (𝟙 S))
  inv := rightMate S'' S S' S (rightMate S S' S S'' (𝟙 S))
  hom_inv_id := by
    rw [← rightMate_comp, ← rightMate_comp, Category.comp_id, rightMate_id, rightMate_id]
  inv_hom_id := by
    rw [← rightMate_comp, ← rightMate_comp, Category.comp_id, rightMate_id, rightMate_id]

/-- Two two-sided duals of `S` differ by the identity exactly when the two mates of the identity
agree. -/
theorem dualShift_eq_refl_iff :
    dualShift S S' S'' = Iso.refl S ↔ MatesAgree S S'' S S' (𝟙 S) :=
  Iso.ext_iff.trans (rightMateEquiv S' S S'' S).eq_symm_apply.symm

/-- The partial traces over `S` for two two-sided duals of `S` differ by an automorphism of `S`. -/
theorem leftPartialTrace_eq {V W : C} (h : S ⊗ V ⟶ S ⊗ W) :
    leftPartialTrace S S' h = leftPartialTrace S S'' ((dualShift S S' S'').hom ▷ V ≫ h) := by
  have h₁ := coevaluation_leftMate S S'' S S' (dualShift S S' S'').hom
  have h₂ := rightMate_evaluation S S'' S S' (𝟙 S)
  rw [dualShift, leftMate_rightMate] at h₁
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h₂
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ η_ S' S ▷ V ⊗≫ (S' ◁ h ≫ rightMate S S'' S S' (𝟙 S) ▷ (S ⊗ W)) ⊗≫
          ε_ S S'' ▷ W ⊗≫ 𝟙 _ := by
      rw [← h₂]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ S' S ≫ rightMate S S'' S S' (𝟙 S) ▷ S) ▷ V ⊗≫ S'' ◁ h ⊗≫
          ε_ S S'' ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h₁]; dsimp only [dualShift]; monoidal

end Duals

section Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Z Z' P P' : C) [ExactPairing Z' Z]
  [ExactPairing P P'] [ExactPairing P' P]

/-- Bending the strand `Z'` of a morphism `P ⟶ Z' ⊗ P ⊗ Z` down and turning the strand `P` around
gives a morphism `P' ⊗ Z ⟶ Z ⊗ P'`. -/
def bend : (P ⟶ Z' ⊗ P ⊗ Z) ≃ (P' ⊗ Z ⟶ Z ⊗ P') :=
  (tensorLeftHomEquiv P Z' Z (P ⊗ Z)).symm.trans <|
    (tensorRightHomEquiv Z P P' (P ⊗ Z)).trans <|
      ((α_ P Z P').homToEquiv).trans (tensorLeftHomEquiv Z P P' (Z ⊗ P')).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The operator `CenterInduction.tubeEnd` on `Hom (Z, 𝟙)` is the operator
`CategoryTheory.HalfBraiding.coloopEnd` of a loop around the unit object. -/
theorem tubeEnd_eq_coloopEnd (c : P ⟶ Z' ⊗ P ⊗ Z) : tubeEnd k Z Z' P P' c =
    HalfBraiding.coloopEnd k (𝟙_ (Center C)).2 P' P (bend Z Z' P P' c) := by
  refine LinearMap.ext fun γ => ?_
  have h : (λ_ Z).inv ≫ η_ P P' ▷ Z ≫ (α_ P P' Z).hom ≫ P ◁ bend Z Z' P P' c =
      (ρ_ Z).inv ≫ Z ◁ η_ P P' ≫ Z ◁ c ▷ P' ⊗≫ ε_ Z' Z ▷ (P ⊗ Z ⊗ P') ⊗≫ 𝟙 _ :=
    ((tensorLeftHomEquiv Z P P' (Z ⊗ P')).apply_symm_apply _).trans (by
      simp only [tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Iso.homToEquiv_apply]
      monoidal)
  calc
    _ = tubeOp Z Z' P P' c γ := rfl
    _ = ((λ_ Z).inv ≫ η_ P P' ▷ Z ≫ (α_ P P' Z).hom ≫ P ◁ bend Z Z' P P' c) ⊗≫
          P ◁ γ ▷ P' ⊗≫ ε_ P' P := by
      rw [h, tubeOp]; monoidal
    _ = (λ_ Z).inv ≫ η_ P P' ▷ Z ≫ (α_ P P' Z).hom ≫
          P ◁ (bend Z Z' P P' c ≫ γ ▷ P' ≫ (λ_ P').hom ≫ (ρ_ P').inv) ≫ (α_ P P' (𝟙_ C)).inv ≫
          ε_ P' P ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
      monoidal
    _ = _ := rfl

end Bend

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- **Loops around a half-braided object.** The operator `CategoryTheory.HalfBraiding.coloopEnd` on
`Hom (T, X)`, with the strand `S` closed by its right dual, is the operator of the tube algebra
`Published.TubeAlgebra.actionOnHomTo` for the string net with `S` across the radius and `g` in the
rectangle. -/
theorem coloopEnd_rightDual {X : C} (b : HalfBraiding X) (S : C) {T : C} (g : S ⊗ T ⟶ T ⊗ S) :
    b.coloopEnd k S (Sᘁ : C) g = actionOnHomTo k (DrinfeldCenter.mk X b) T T (Tube.mk k S g) :=
  LinearMap.ext fun h => (actionOnHomTo_mk k (DrinfeldCenter.mk X b) S g h).symm

/-- The operator `CategoryTheory.HalfBraiding.coloopEnd` with the strand `S` closed by any two-sided
dual `S'` is an operator `Published.TubeAlgebra.actionOnHomTo` as well: the automorphism of `S` by
which `S'` differs from the right dual is put on the strand. -/
theorem coloopEnd_eq {X : C} (b : HalfBraiding X) (S S' : C) [ExactPairing S S']
    [ExactPairing S' S] {T : C} (g : S ⊗ T ⟶ T ⊗ S) :
    b.coloopEnd k S S' g = actionOnHomTo k (DrinfeldCenter.mk X b) T T
      (Tube.mk k S ((dualShift S S' (Sᘁ : C)).hom ▷ T ≫ g)) := by
  refine LinearMap.ext fun h => .trans ?_ (actionOnHomTo_mk k (DrinfeldCenter.mk X b) S _ h).symm
  rw [Category.assoc]
  exact leftPartialTrace_eq S S' (Sᘁ : C) _

/-- The operator `CenterInduction.tubeEnd` with the strand `P` closed by any two-sided dual `P'` is
an operator `Published.TubeAlgebra.actionOnHomTo` as well: the automorphism of `P'` by which its two
duals `P` and `P'ᘁ` differ is put on the strand. -/
theorem tubeEnd_eq (Z Z' P P' : C) [ExactPairing Z' Z] [ExactPairing P P'] [ExactPairing P' P]
    (c : P ⟶ Z' ⊗ P ⊗ Z) :
    tubeEnd k Z Z' P P' c = actionOnHomTo k (𝟙_ (DrinfeldCenter C)) Z Z
      (Tube.mk k P' ((dualShift P' P (P'ᘁ : C)).hom ▷ Z ≫ bend Z Z' P P' c)) := by
  rw [tubeEnd_eq_coloopEnd]
  exact coloopEnd_eq k (𝟙_ (Center C)).2 P' P (bend Z Z' P P' c)

/-- **The tube algebra on `Hom (Z, 𝟙)`.** The operator `CenterInduction.tubeEnd`, with the strand
`P` closed by its right dual, is the operator `Published.TubeAlgebra.actionOnHomTo` on the morphisms
into the unit object for the string net which is obtained from `c` by bending strands. -/
theorem tubeEnd_rightDual (Z Z' P : C) [ExactPairing Z' Z] (c : P ⟶ Z' ⊗ P ⊗ Z) :
    tubeEnd k Z Z' P (Pᘁ : C) c = actionOnHomTo k (𝟙_ (DrinfeldCenter C)) Z Z
      (Tube.mk k (Pᘁ : C) (bend Z Z' P (Pᘁ : C) c)) := by
  rw [tubeEnd_eq, (dualShift_eq_refl_iff _ _ _).2, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  exact matesAgree_id_symm (PivotalCategoryB.matesAgree_id_rightDual P)

end Published.Links.TubeAction
