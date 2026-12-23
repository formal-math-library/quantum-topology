/-
Turning tensor factors around an object of the Drinfeld centre: loops, their composition, and
the full turn.
-/
import Canon.FrobeniusSchur.Generalized
import Canon.Lemmas.Center.Rotate
import Canon.Lemmas.FrobeniusSchur.AxisTurn
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Loops around an object with a half-braiding

Let `b` be a half-braiding on an object `X` of a monoidal category, `L` an object with a
two-sided dual `L'`, and `g : P ⊗ L ⟶ L ⊗ P` a morphism that carries a strand `L` across `P`.

* `HalfBraiding.loop b L L' g f : X ⟶ P`, for `f : X ⟶ P`: the strand `L` is created on the left
  of `X`, crosses `X` by the inverse half-braiding, passes `P` through `g` above `f`, and is
  closed by the left partial trace.  So `L` runs once around `X`, below `f`.
* `HalfBraiding.loop_coupleRight`: the loop of `L₁ ⊗ L₂` through `Pivotal.coupleRight g₁ g₂` is
  the loop of `L₁` followed by the loop of `L₂`.
* `HalfBraiding.loop_unit`: the loop of the unit object through the unitors does nothing.
* `HalfBraiding.loop_id`: the loop of `P` itself through the identity of `P ⊗ P` composes `f`
  with the kink of the inverse half-braiding of `X` at `X` (a full turn).
* `HalfBraiding.loop_eq_of_matesAgree`: the loop does not depend on the two-sided dual.

For the rotation of the generalized Frobenius–Schur indicators in a pivotal category:

* `FrobeniusSchur.genIndicator.rotate_eq_loop`: the rotation is the loop of `V` through the
  reassociation `V^{⊗m} ⊗ V ≅ V ⊗ V^{⊗m}`;
* `FrobeniusSchur.genIndicator.loop_regroup`: its `l`-th iterate is the loop of `V^{⊗l}`
  through the reassociation `FrobeniusSchur.regroup V m l`;
* `FrobeniusSchur.genIndicator.iterate_rotate_eq_leftPartialTrace_comp`: its `m`-th iterate on
  `Hom(X, V^{⊗m})` composes with the kink of the inverse half-braiding of `X` at `X`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} (b : HalfBraiding X)

/-- The morphism whose left partial trace over `L` is `HalfBraiding.loop`: on `L ⊗ X`, the
strand `L` crosses `X` by the inverse half-braiding, then `f` is applied to `X`, then `g`
carries `L` back across `P`. -/
def loopCore (L : C) {P : C} (g : P ⊗ L ⟶ L ⊗ P) (f : X ⟶ P) : L ⊗ X ⟶ L ⊗ P :=
  (b.β L).inv ≫ f ▷ L ≫ g

/-- The morphism `X ⟶ P` obtained from `f : X ⟶ P` by letting a strand `L`, closed on the left
with a two-sided dual `L'`, run once around `X` below `f` and cross `P` through `g`. -/
def loop (L L' : C) [ExactPairing L L'] [ExactPairing L' L] {P : C} (g : P ⊗ L ⟶ L ⊗ P)
    (f : X ⟶ P) : X ⟶ P :=
  Pivotal.leftPartialTrace L L' (b.loopCore L g f)

/-- The inverse of a half-braiding at a tensor product: `X` crosses the second factor, then
the first. -/
theorem β_tensor_inv (U U' : C) :
    (b.β (U ⊗ U')).inv =
      (α_ U U' X).hom ≫ U ◁ (b.β U').inv ≫ (α_ U X U').inv ≫ (b.β U).inv ▷ U' ≫
        (α_ X U U').hom := by
  rw [← cancel_epi (b.β (U ⊗ U')).hom, Iso.hom_inv_id, b.monoidal]
  simp

/-- Composition of loops: the loop of `L₁ ⊗ L₂` through `Pivotal.coupleRight g₁ g₂`, closed with
the tensor pairings, is the loop of `L₁` through `g₁` followed by the loop of `L₂` through
`g₂`. -/
theorem loop_coupleRight {P : C} (L₁ L₁' L₂ L₂' : C) [ExactPairing L₁ L₁'] [ExactPairing L₁' L₁]
    [ExactPairing L₂ L₂'] [ExactPairing L₂' L₂] (g₁ : P ⊗ L₁ ⟶ L₁ ⊗ P) (g₂ : P ⊗ L₂ ⟶ L₂ ⊗ P)
    (f : X ⟶ P) :
    b.loop (L₁ ⊗ L₂) (L₂' ⊗ L₁') (Pivotal.coupleRight g₁ g₂) f =
      b.loop L₂ L₂' g₂ (b.loop L₁ L₁' g₁ f) := by
  have key : (α_ L₁ L₂ X).inv ≫ b.loopCore (L₁ ⊗ L₂) (Pivotal.coupleRight g₁ g₂) f ≫
        (α_ L₁ L₂ P).hom =
      L₁ ◁ (b.β L₂).inv ≫ ((α_ L₁ X L₂).inv ≫ b.loopCore L₁ g₁ f ▷ L₂ ≫ (α_ L₁ P L₂).hom) ≫
        L₁ ◁ g₂ := by
    dsimp only [loopCore, Pivotal.coupleRight]
    rw [β_tensor_inv]
    monoidal
  dsimp only [loop]
  rw [Pivotal.leftPartialTrace_tensor, key, Pivotal.leftPartialTrace_comp_left,
    Pivotal.leftPartialTrace_comp_right, Pivotal.leftPartialTrace_whiskerRight]
  rfl

/-- The loop does not depend on the two-sided dual that closes it: two duals for which the two
mates of the identity agree give the same loop. -/
theorem loop_eq_of_matesAgree (L L' L'' : C) [ExactPairing L L'] [ExactPairing L' L]
    [ExactPairing L L''] [ExactPairing L'' L] (h : Pivotal.MatesAgree L L' L L'' (𝟙 L)) {P : C}
    (g : P ⊗ L ⟶ L ⊗ P) (f : X ⟶ P) : b.loop L L' g f = b.loop L L'' g f :=
  Pivotal.leftPartialTrace_eq_of_matesAgree L L' L'' h _

/-- The loop of the unit object, as its own dual, through the unitors does nothing. -/
theorem loop_unit {P : C} (f : X ⟶ P) :
    b.loop (𝟙_ C) (𝟙_ C) ((ρ_ P).hom ≫ (λ_ P).inv) f = f := by
  have hβ : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, b.β_unit_hom]
    simp
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  dsimp only [loop, loopCore, Pivotal.leftPartialTrace]
  rw [hβ, hη, hε]
  monoidal

/-- A full turn: the loop of `P` itself through the identity of `P ⊗ P` composes `f : X ⟶ P`
with the left partial trace of the inverse half-braiding `X ⊗ X ⟶ X ⊗ X` of `X` at `X`,
provided that the two mates of `f` agree. -/
theorem loop_id (X' P P' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing P P']
    [ExactPairing P' P] (f : X ⟶ P) (hf : Pivotal.MatesAgree X X' P P' f) :
    b.loop P P' (𝟙 (P ⊗ P)) f = Pivotal.leftPartialTrace X X' (b.β X).inv ≫ f := by
  have h := b.rotateEquiv_unit X' P P' f hf
  rw [rotateEquiv_apply] at h
  have h2 : b.loop P P' (𝟙 (P ⊗ P)) f =
      ((λ_ X).inv ≫ η_ P' P ▷ X ≫ (α_ P' P X).hom ≫
        P' ◁ ((b.β P).inv ≫ (f ≫ (ρ_ P).inv) ▷ P ≫ (α_ P (𝟙_ C) P).hom) ≫
        (α_ P' P (𝟙_ C ⊗ P)).inv ≫ ε_ P P' ▷ (𝟙_ C ⊗ P) ≫ (λ_ (𝟙_ C ⊗ P)).hom) ≫
        (λ_ P).hom := by
    dsimp only [loop, loopCore, Pivotal.leftPartialTrace]
    monoidal
  rw [h2, h]
  simp

end HalfBraiding

end CategoryTheory

namespace FrobeniusSchur

namespace genIndicator

open BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The rotation of the generalized Frobenius–Schur indicators is the loop of `V` around `X`
through the reassociation `V^{⊗m} ⊗ V ≅ V ⊗ V^{⊗m}`, closed with the two-sided dual `Vᘁ` that
the pivotal structure gives. -/
theorem rotate_eq_loop (X : Center C) (V : C) (m : ℕ) (f : X.1 ⟶ tensorPow V m) :
    rotate X V m f = X.2.loop V (Vᘁ : C) (tensorPowShift V m).hom f := by
  unfold rotate
  dsimp only [HalfBraiding.loop, HalfBraiding.loopCore, Pivotal.leftPartialTrace]
  rw [PivotalCategoryB.leftDualPairing_coevaluation]

/-- The `l`-th iterate of the rotation on `Hom(X, V^{⊗m})` is the loop of `V^{⊗l}` around `X`
through the reassociation `V^{⊗m} ⊗ V^{⊗l} ≅ V^{⊗l} ⊗ V^{⊗m}`. -/
theorem loop_regroup (X : Center C) (V : C) (m l : ℕ) (f : X.1 ⟶ tensorPow V m) :
    X.2.loop (tensorPow V l) ((tensorPow V l)ᘁ : C) (regroup V m l) f =
      (rotate X V m)^[l] f := by
  induction l generalizing f with
  | zero =>
    rw [regroup_zero_right, Function.iterate_zero_apply]
    exact (@HalfBraiding.loop_eq_of_matesAgree C _ _ X.1 X.2 (𝟙_ C) (𝟙_ C) _ _ _
      (RightRigidCategory.rightDual (𝟙_ C)).exact (PivotalCategoryB.leftDualPairing (𝟙_ C))
      PivotalCategoryB.matesAgree_id_unit _ _ f).symm.trans (X.2.loop_unit f)
  | succ l ih =>
    rw [regroup_succ_right, Function.iterate_succ_apply, ← ih, rotate_eq_loop]
    have h := PivotalCategoryB.matesAgree_id_tensor
      (CenterInduction.matesAgree_id V (Vᘁ : C))
      (CenterInduction.matesAgree_id (tensorPow V l) ((tensorPow V l)ᘁ : C))
    exact (X.2.loop_eq_of_matesAgree (V ⊗ tensorPow V l) (((tensorPow V l)ᘁ : C) ⊗ (Vᘁ : C))
      ((V ⊗ tensorPow V l)ᘁ : C) h _ f).symm.trans
      (X.2.loop_coupleRight V (Vᘁ : C) (tensorPow V l) ((tensorPow V l)ᘁ : C) _ _ f)

/-- **The full turn.**  The `m`-th iterate of the rotation on `Hom(X, V^{⊗m})` composes a
morphism with the left partial trace of the inverse half-braiding `X ⊗ X ⟶ X ⊗ X` of `X` at
`X`, closed with the two-sided dual `Xᘁ` that the pivotal structure gives. -/
theorem iterate_rotate_eq_leftPartialTrace_comp (X : Center C) (V : C) (m : ℕ)
    (f : X.1 ⟶ tensorPow V m) :
    (rotate X V m)^[m] f =
      Pivotal.leftPartialTrace X.1 (X.1ᘁ : C) (X.2.β X.1).inv ≫ f := by
  refine (loop_regroup X V m m f).symm.trans ?_
  rw [regroup_self]
  exact X.2.loop_id (X.1ᘁ : C) (tensorPow V m) ((tensorPow V m)ᘁ : C) f
    (PivotalCategoryB.matesAgree f)

end genIndicator

end FrobeniusSchur
