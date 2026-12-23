/-
Universal objects of composites over `Vect`; tensor categories as bimodule categories over
`Vect`.
-/
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.Dual.VectBimodule
import Canon.TensorCat.TC.Composite

/-!
# Universal objects, and the regular bimodule categories over `Vect`

* `FusionFieldTheory.IsUniversalRight`, `FusionFieldTheory.IsUniversalLeft`: an object of a
  composite `L ⊠ M` that is universal for 2-morphisms out of either factor.
* `FusionFieldTheory.vectRegular`, `FusionFieldTheory.regularVect`: a finite tensor category as a
  bimodule category between `Vect` and itself.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {E : FinTensorCat.{w, w, w + 1} k}
  {L : FinBimodCat k (FinTensorCat.vect k) E} {M : FinBimodCat k E (FinTensorCat.vect k)}
  {GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}

/-- The object `ω` of the composite `GF` of `L` and `M` is universal on the right: every object
of every composite `N ⊠ M` is, up to isomorphism, the image of `ω` under the functor induced by
some bimodule functor `f : L ⟶ N` and the identity of `M`. -/
def IsUniversalRight (c : Composite L M GF) (ω : GF.carrier) : Prop :=
  ∀ (N : FinBimodCat k (FinTensorCat.vect k) E)
    (Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (d : Composite N M Q)
    (q : Q.carrier), ∃ (f : L ⟶ N) (H : GF ⟶ Q),
      c.IsInduced d f (𝟙 M) H ∧ Nonempty (H.toFunctor.obj ω ≅ q)

/-- The object `ω` of the composite `GF` of `L` and `M` is universal on the left: every object
of every composite `L ⊠ K` is, up to isomorphism, the image of `ω` under the functor induced by
the identity of `L` and some bimodule functor `g : M ⟶ K`. -/
def IsUniversalLeft (c : Composite L M GF) (ω : GF.carrier) : Prop :=
  ∀ (K : FinBimodCat k E (FinTensorCat.vect k))
    (Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (d : Composite L K Q)
    (q : Q.carrier), ∃ (g : M ⟶ K) (H : GF ⟶ Q),
      c.IsInduced d (𝟙 L) g H ∧ Nonempty (H.toFunctor.obj ω ≅ q)

/-- A finite tensor category as a bimodule category from `Vect` to itself: it acts on itself
from the right and vector spaces act by tensoring. -/
noncomputable def vectRegular (E : FinTensorCat.{w, w, w + 1} k) :
    FinBimodCat k (FinTensorCat.vect k) E :=
  letI : MonoidalLeftAction (FinTensorCat.vect k).carrier E.carrier :=
    vectLeftActionOfTensoring E.isRightExactBilinear_vectTensoring E.vectTensoringUnit
      E.vectTensoringUnit_naturality
  letI : MonoidalLeftAction (FGModuleCat.{w} k) E.carrier :=
    vectLeftActionOfTensoring E.isRightExactBilinear_vectTensoring E.vectTensoringUnit
      E.vectTensoringUnit_naturality
  letI : BimoduleCategory (FinTensorCat.vect k).carrier E.carrier E.carrier :=
    vectBimoduleCategoryLeft (k := k)
      (isRightExactBilinear_vectLeftActionOfTensoring E.isRightExactBilinear_vectTensoring
        E.vectTensoringUnit E.vectTensoringUnit_naturality)
      fun a => E.tensor_bilinear.2 a
  { carrier := E.carrier
    leftAction := vectLeftActionOfTensoring E.isRightExactBilinear_vectTensoring
      E.vectTensoringUnit E.vectTensoringUnit_naturality
    isFiniteAbelian := E.isFiniteAbelian
    leftAction_bilinear := isRightExactBilinear_vectLeftActionOfTensoring
      E.isRightExactBilinear_vectTensoring E.vectTensoringUnit E.vectTensoringUnit_naturality
    rightAction_bilinear := ⟨E.tensor_bilinear.2, E.tensor_bilinear.1⟩ }

/-- A finite tensor category as a bimodule category from itself to `Vect`: it acts on itself
from the left and vector spaces act by tensoring. -/
noncomputable def regularVect (E : FinTensorCat.{w, w, w + 1} k) :
    FinBimodCat k E (FinTensorCat.vect k) :=
  letI : MonoidalRightAction (FinTensorCat.vect k).carrier E.carrier :=
    vectRightActionOfTensoring E.isRightExactBilinear_vectTensoring E.vectTensoringUnit
      E.vectTensoringUnit_naturality
  letI : MonoidalRightAction (FGModuleCat.{w} k) E.carrier :=
    vectRightActionOfTensoring E.isRightExactBilinear_vectTensoring E.vectTensoringUnit
      E.vectTensoringUnit_naturality
  letI : BimoduleCategory E.carrier (FinTensorCat.vect k).carrier E.carrier :=
    vectBimoduleCategoryRight (k := k) (fun a => E.tensor_bilinear.1 a)
      (isRightExactBilinear_vectRightActionOfTensoring E.isRightExactBilinear_vectTensoring
        E.vectTensoringUnit E.vectTensoringUnit_naturality)
  { carrier := E.carrier
    rightAction := vectRightActionOfTensoring E.isRightExactBilinear_vectTensoring
      E.vectTensoringUnit E.vectTensoringUnit_naturality
    isFiniteAbelian := E.isFiniteAbelian
    leftAction_bilinear := E.tensor_bilinear
    rightAction_bilinear := isRightExactBilinear_vectRightActionOfTensoring
      E.isRightExactBilinear_vectTensoring E.vectTensoringUnit E.vectTensoringUnit_naturality }

end FusionFieldTheory
