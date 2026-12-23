/-
Field theories of signature type take values in finite semisimple categories.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Dualizable.Surface
import Canon.Lemmas.BordismPresentation.Signature.OneBound
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Reach
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine
import Canon.Lemmas.FurtherTheorems.CauchyTarget.FiniteSemisimple
import Canon.FurtherTheorems.CauchyTarget

/-!
# Values of field theories in `2Vect_k` are finite semisimple

A closed oriented 1-manifold has a dual in the oriented bordism bicategory.  In a
componentwise-signature bordism bicategory 1-cells with isomorphic bordisms are isomorphic, so
there every object has a dual too.  A symmetric monoidal homomorphism carries it to a dual of the
value, which is therefore a finite semisimple category.

## Main results

* `FurtherTheorems.CauchyTarget.exists_dualPair`: every object has a dual.
* `FurtherTheorems.CauchyTarget.isFiniteSemisimpleCategory_value`: the values are finite semisimple.
-/

open CategoryTheory Bicategory Bordism BordismB HandleCalculus.CompletedTensor
open BordismPresentation.Signature

noncomputable section

namespace FurtherTheorems.CauchyTarget

variable (B : ComponentwiseSignatureBordismBicategory)

/-- Every bordism between the manifolds of two objects is that of a 1-cell. -/
theorem exists_bord_eq {a b : B.toSymMonBicat.carrier} {X Y : (BordismBicat 1).carrier}
    (hx : (B.obj a).manifold = X) (hy : (B.obj b).manifold = Y) (w : X ⟶ Y) :
    ∃ f : a ⟶ b, B.cells.bord hx hy f = w := by
  subst hx hy
  obtain ⟨f, hf⟩ := CSig.exists_hom (B.obj a) (B.obj b) w
  refine ⟨B.hom.symm f, ?_⟩
  show (B.hom (B.hom.symm f)).bordism = w
  rw [Equiv.apply_symm_apply, hf]

/-- **Every object of a componentwise-signature bordism bicategory has a dual.** -/
theorem exists_dualPair (a : B.toSymMonBicat.carrier) :
    ∃ P : B.toSymMonBicat.monoidal.DualPair, P.left = a := by
  obtain ⟨P, hP, -, -⟩ :=
    HandleCalculus.isFullyDualizableObject_closedManifold (B.obj a).manifold
  obtain ⟨A', hA'⟩ := CSig.Obj.exists_manifold_eq P.right
  obtain ⟨a', rfl⟩ := B.obj.surjective A'
  have hL : (B.obj a).manifold = P.left := hP.symm
  let K := B.cells
  obtain ⟨ev, hev⟩ := exists_bord_eq B (K.obj_tensor_eq hL hA') K.obj_unit_eq P.ev
  obtain ⟨coev, hcoev⟩ := exists_bord_eq B K.obj_unit_eq (K.obj_tensor_eq hA' hL) P.coev
  have hinv := invertibleOverCylinders_bicategory B
  obtain ⟨α⟩ := nonempty_iso_of_bord_iso hinv hL hL
    (f := B.toSymMonBicat.monoidal.leftCuspPath ev coev) (g := 𝟙 a)
    (K.compCmp (K.rightUnitorInvCmp hL) (K.compCmp (K.tensorCmp (K.idIso hL) (eqToIso hcoev))
      (K.compCmp (K.assocInvCmp hL hA' hL) (K.compCmp (K.tensorCmp (eqToIso hev) (K.idIso hL))
        (K.leftUnitorCmp hL)))) ≪≫ P.cuspLeft ≪≫ (K.idIso hL).symm)
  obtain ⟨β⟩ := nonempty_iso_of_bord_iso hinv hA' hA'
    (f := B.toSymMonBicat.monoidal.rightCuspPath ev coev) (g := 𝟙 a')
    (K.compCmp (K.leftUnitorInvCmp hA') (K.compCmp (K.tensorCmp (eqToIso hcoev) (K.idIso hA'))
      (K.compCmp (K.assocCmp hA' hL hA') (K.compCmp (K.tensorCmp (K.idIso hA') (eqToIso hev))
        (K.rightUnitorCmp hA')))) ≪≫ P.cuspRight ≪≫ (K.idIso hA').symm)
  exact ⟨⟨a, a', ev, coev, α, β⟩, rfl⟩

/-- **The values of a field theory in `2Vect_k` are finite semisimple categories.** -/
theorem isFiniteSemisimpleCategory_value {k : Type} [Field k] [IsAlgClosed k]
    (V : CompletedSymMonBicat k)
    (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat)
    (a : B.toSymMonBicat.carrier) : IsFiniteSemisimpleCategory (value V Z a).carrier k := by
  obtain ⟨P, rfl⟩ := exists_dualPair B a
  obtain ⟨Φ⟩ := HandleCalculus.nonempty_snake_of_dualPair
    (C := V.toSymMonBicat) (Z.toMonoidalHomomorphism.mapDualPair P)
  exact HandleCalculus.isFiniteSemisimpleCategory_of_snake _ _ Φ

end FurtherTheorems.CauchyTarget

end
