import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Cells
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# A tensor category as a module category over itself

The proofs use a finite tensor category `E` as a bimodule category between `E` and `Vect` in two
ways: `E` acts on itself from the left or from the right, and vector spaces act by tensoring on the
other side.  These are the official regular modules, up to equivalence.

## Main results

* `Published2.Links.RegularVect.isLeftRegular_iff`: the left module.
* `Published2.Links.RegularVect.isRegularModule_iff`: the right module.
-/

open CategoryTheory HigherFusion TensorCat FusionFieldTheory

universe w

namespace Published2.Links.RegularVect

variable {k : Type w} [Field k] {E : FinTensorCat.{w, w, w + 1} k}

/-- **The official regular left modules** are the bimodule categories with an equivalence to the
bimodule category of the proofs that is linear over `E`. -/
theorem isLeftRegular_iff (M : FinBimodCat k E (FinTensorCat.vect k)) :
    BimodCatC.IsLeftRegular (finBimodToCatC M) ↔
      ∃ (e : M.carrier ≌ (regularVect E).carrier) (_ : e.functor.LeftLinear E.carrier),
        IsRightExactLinear k e.functor :=
  Iff.rfl

/-- **The official regular right modules** are the bimodule categories with an equivalence to the
bimodule category of the proofs that is linear over `E`. -/
theorem isRegularModule_iff (M : FinBimodCat k (FinTensorCat.vect k) E) :
    IsRegularModule M ↔
      ∃ (e : M.carrier ⥤ (vectRegular E).carrier) (_ : e.RightLinear E.carrier),
        e.IsEquivalence ∧ IsRightExactLinear k e :=
  Iff.rfl

variable (E)

/-- The bimodule category `E` with the left action on itself is a regular left module. -/
theorem isLeftRegular_regularVect :
    BimodCatC.IsLeftRegular (finBimodToCatC (regularVect E)) :=
  (isLeftRegular_iff _).2 ⟨.refl, leftLinearId, isRightExactLinear_id⟩

/-- The bimodule category `E` with the right action on itself is a regular right module. -/
theorem isRegularModule_vectRegular : IsRegularModule (vectRegular E) :=
  (isRegularModule_iff _).2 ⟨𝟭 _, rightLinearId, inferInstance, isRightExactLinear_id⟩

end Published2.Links.RegularVect
