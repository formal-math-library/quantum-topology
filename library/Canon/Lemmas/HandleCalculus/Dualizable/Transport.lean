/-
Duals with an adjointable coevaluation from full dualizability.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal
import Canon.Lemmas.Bicategory.MapDualPair
import Canon.Lemmas.HandleCalculus.Dualizable.Dual
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals from full dualizability

A dual pair of a symmetric monoidal bicategory, composed with the braiding, is a dual pair with
the two objects exchanged: in the homotopy category this is the exchange of an exact pairing in
a braided category.  So a fully dualizable object has a dual with an adjointable coevaluation,
and so has its image under a symmetric monoidal homomorphism.

* `HandleCalculus.nonempty_snake_of_dualPair`: the snake of the exchanged pair.
* `HandleCalculus.dualIf_of_isFullyDualizableObject`: the dual.
* `HandleCalculus.dualIf_obj`: the dual of the image.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v u w' v' u'

namespace HandleCalculus

variable {C : SymMonBicat.{w, v, u}}

/-- A dual pair, composed with the braiding, has the snake of the pair with the two objects
exchanged. -/
theorem nonempty_snake_of_dualPair (P : C.monoidal.DualPair) :
    Nonempty (C.monoidal.tensorHom (P.coev ≫ C.symmetric.braiding.bApp P.right P.left)
        (𝟙 P.left) ≫ C.monoidal.assocApp P.left P.right P.left ≫
      C.monoidal.tensorHom (𝟙 P.left) (C.symmetric.braiding.bApp P.right P.left ≫ P.ev) ≫
        C.monoidal.tensorUnit.rApp P.left ≅ C.monoidal.tensorUnit.lApp P.left) := by
  refine Ho.nonempty_iso_of_homMk_eq ?_
  let := Ho.monoidalCategory C.monoidal
  let := Ho.braidedCategory C
  let := Ho.exactPairing P
  let := BraidedCategory.exactPairing_swap (⟨P.right⟩ : Ho C.carrier) ⟨P.left⟩
  have hz := congrArg (· ≫ (MonoidalCategoryStruct.rightUnitor (⟨P.left⟩ : Ho C.carrier)).hom)
    (ExactPairing.evaluation_coevaluation (⟨P.left⟩ : Ho C.carrier) ⟨P.right⟩)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hz
  exact hz

/-- A fully dualizable object has a dual with an adjointable coevaluation. -/
theorem dualIf_of_isFullyDualizableObject {A : C.carrier}
    (h : C.monoidal.IsFullyDualizableObject A) : DualIf C A := by
  obtain ⟨P, rfl, -, hc⟩ := h
  let b := C.symmetric.braiding.bApp P.right P.left
  let e : C.monoidal.tensorObj P.right P.left ≌ C.monoidal.tensorObj P.left P.right :=
    Bicategory.Equivalence.mkOfAdjointifyCounit
      (C.symmetric.syllepsis.fullTwistIso P.right P.left).symm
      (C.symmetric.syllepsis.fullTwistIso P.left P.right)
  obtain ⟨Q, hQ, hPQ⟩ := hc.comp (HasAllAdjoints.hom e)
  obtain ⟨-, R, -, ⟨adj⟩⟩ := hQ (P.coev ≫ b) hPQ
  exact ⟨P.right, P.coev ≫ b, b ≫ P.ev, R, adj.unit, adj.counit, adj.left_triangle,
    nonempty_snake_of_dualPair P⟩

/-- The image of a fully dualizable object under a symmetric monoidal homomorphism has a dual
with an adjointable coevaluation. -/
theorem dualIf_obj {D : SymMonBicat.{w', v', u'}} (E : SymmetricMonoidalHomomorphism C D)
    {A : C.carrier} (h : C.monoidal.IsFullyDualizableObject A) :
    DualIf D (E.toPseudofunctor.obj A) :=
  dualIf_of_isFullyDualizableObject (E.toMonoidalHomomorphism.isFullyDualizableObject_obj h)

end HandleCalculus
