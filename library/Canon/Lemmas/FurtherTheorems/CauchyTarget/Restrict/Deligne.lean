/-
The Deligne product of finite semisimple categories that a completed tensor product gives.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Monoidal

/-!
# The Deligne product of a completed tensor product

A symmetric monoidal structure `V` on the Cauchy complete linear categories by the completed tensor
product restricts to the finite semisimple categories.  The restriction is a symmetric monoidal
structure by the Deligne product: the pure tensors are those of `V`.

## Main definitions

* `restriction V`: the Deligne symmetric monoidal structure that `V` restricts to.
-/

universe u

open CategoryTheory Bicategory HandleCalculus.CompletedTensor

attribute [local instance 10000] Bicategory.toCategoryStruct Bicategory.homCategory

noncomputable section

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] {S : TensorAssociator (TwoVect.{u, u, u + 1} k)}
  (hS : IsClosedUnder S.tensor) (B : CompletedBox S) {C C' D D' : SemisimpleLinCat k}

/-- The pure tensors of finite semisimple categories. -/
def resBox : FinSemisimpleLinCat.DeligneBox (resTensorAssociator hS) where
  box C D := B.box (incl C) (incl D)
  isDeligneProduct C D := B.isCompletedProduct (incl C) (incl D)
  boxMap F G := B.boxMap (inclHom F) (inclHom G)
  boxMap_map₂ η θ x y := B.boxMap_map₂ (inclCell η) (inclCell θ) x y
  boxMap_id C D x y := B.boxMap_id (incl C) (incl D) x y
  boxMap_comp F F' G G' x y := B.boxMap_comp (inclHom F) (inclHom F') (inclHom G) (inclHom G') x y

/-- A pure tensor of objects is the given one. -/
theorem pure_resBox (x : C) (y : D) :
    (resBox hS B).pure x y = B.pure (C := incl C) (D := incl D) x y := rfl

/-- A pure tensor of morphisms is the given one. -/
theorem pureHom_resBox {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    (resBox hS B).pureHom f g = B.pureHom (C := incl C) (D := incl D) f g := rfl

/-- The value of a tensor product of functors at a pure tensor is the given one. -/
theorem mapPure_resBox (F : C ⟶ C') (G : D ⟶ D') (x : C) (y : D) :
    (resBox hS B).mapPure F G x y = B.mapPure (inclHom F) (inclHom G) x y := rfl

/-- A 1-morphism of finite semisimple categories has the functor of its image. -/
theorem functor_eq (F : C ⟶ D) : F.functor = linFunctor (inclHom F) := rfl

variable [IsAlgClosed k] (V : CompletedSymMonBicat k)

-- The laws on pure tensors are compared with those of `V` by unfolding the restricted cells.
set_option maxHeartbeats 1000000 in
/-- The restriction of a symmetric monoidal structure by the completed tensor product to the finite
semisimple categories. -/
def restriction : FinSemisimpleLinCat.DeligneSymMonBicat.{u, u, u + 1} k where
  monoidal := resMonoidal V
  symmetric := resSymmetric V
  box := resBox (isClosedUnder_tensor V) V.box
  unitObj := V.unitObj
  unitObj_scalar := smul_id_unitObj_bijective V
  unitObj_generates z := by
    obtain ⟨D⟩ := nonempty_decomposition_unitObj V z
    obtain ⟨b, hb, hbil⟩ := D.exists_bicone
    exact ⟨D.n, b, hbil, ⟨eqToIso hb⟩⟩
  assocPure {C D E} x y z := V.assocPure (C := incl C) (D := incl D) (E := incl E) x y z
  assocPure_natural {C D E} _ _ _ _ _ _ f g h :=
    V.assocPure_natural (C := incl C) (D := incl D) (E := incl E) f g h
  assocPure_map F G K x y z := V.assocPure_map (inclHom F) (inclHom G) (inclHom K) x y z
  leftPure {C} x := V.leftPure (C := incl C) x
  leftPure_natural {C} _ _ f := V.leftPure_natural (C := incl C) f
  leftPure_map F x := V.leftPure_map (inclHom F) x
  rightPure {C} x := V.rightPure (C := incl C) x
  rightPure_natural {C} _ _ f := V.rightPure_natural (C := incl C) f
  rightPure_map F x := V.rightPure_map (inclHom F) x
  braidPure {C D} x y := V.braidPure (C := incl C) (D := incl D) x y
  braidPure_natural {C D} _ _ _ _ f g := V.braidPure_natural (C := incl C) (D := incl D) f g
  braidPure_map F G x y := V.braidPure_map (inclHom F) (inclHom G) x y
  pentagonator_pure {A A' C D} x y z t := by
    dsimp only [resMonoidal]
    dsimp only [↓pure_resBox, ↓pureHom_resBox, ↓mapPure_resBox, ↓functor_eq, inclHom_tensorHom,
      inclHom_assocApp, inclHom_id, incl_tensorObj]
    exact V.pentagonator_pure (A := incl A) (A' := incl A') (C := incl C) (D := incl D) x y z t
  leftUnitor_pure {A A'} x y := V.leftUnitor_pure (A := incl A) (A' := incl A') x y
  middleUnitor_pure {A A'} x y := V.middleUnitor_pure (A := incl A) (A' := incl A') x y
  rightUnitor_pure {A A'} x y := V.rightUnitor_pure (A := incl A) (A' := incl A') x y
  hexR_pure {A A' C} x y z := by
    dsimp only [resMonoidal, resSymmetric]
    dsimp only [↓pure_resBox, ↓pureHom_resBox, ↓mapPure_resBox, ↓functor_eq, inclHom_tensorHom,
      inclHom_assocApp, inclHom_id, inclHom_bApp, incl_tensorObj]
    exact V.hexR_pure (A := incl A) (A' := incl A') (C := incl C) x y z
  hexS_pure {A A' C} x y z := by
    dsimp only [resMonoidal, resSymmetric]
    dsimp only [↓pure_resBox, ↓pureHom_resBox, ↓mapPure_resBox, ↓functor_eq, inclHom_tensorHom,
      inclHom_assocInvApp, inclHom_id, inclHom_bApp, incl_tensorObj]
    exact V.hexS_pure (A := incl A) (A' := incl A') (C := incl C) x y z
  syllepsis_pure {A A'} x y := V.syllepsis_pure (A := incl A) (A' := incl A') x y

end FurtherTheorems.CauchyTarget
