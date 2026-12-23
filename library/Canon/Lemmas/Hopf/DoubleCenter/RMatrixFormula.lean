/-
The R-matrix of induction to the double by the formula of the double of a Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix
import Canon.Lemmas.Hopf.DoubleCenter.CentralIso

/-!
# The canonical family of the double by its defining formula

Bruguières and Virelizier define the R-matrix of the double of a Hopf monad by the unit, the
coevaluation and the universal dinatural transformation of the centralizer. For the identity
monad of `H`-mod the double is the central Hopf monad `Z`, and that formula,
`(η_Y ⊗ i^X_Y)(coev_Y ⊗ X ⊗ Y)`, goes to the family of the canonical R-matrix of `D(H)` under the
isomorphism of monads `Z ≅ D(H) ⊗_H -`.

## Main results

* `Hopf.DoubleCenter.exists_iso_rMatrix_formula`.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite Hopf.DrinfeldDouble

noncomputable section

namespace Hopf.DoubleCenter

universe u

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The formula by `η`, the coevaluation and the legs gives the family of the canonical R-matrix,
in the monoidal opposite, through an isomorphism of bimonads. -/
theorem exists_iso_rMatrix_formula [RigidCategory (FDRep k H)ᴹᵒᵖ]
    {Z : Centralizer (FDRep k H)ᴹᵒᵖ} (s : Z.Structure) :
    ∃ e : s.toMonad ≅ (doubleMonad k H).mop, Monad.IsBimonadHom e.hom ∧
      ∀ X Y : (FDRep k H)ᴹᵒᵖ,
        (𝟙 (X ⊗ Y) ⊗≫ η_ Y Yᘁ ▷ (X ⊗ Y) ⊗≫
            MonoidalCategoryStruct.tensorHom (X₁ := Y) (s.η.app Y) (Z.ι X Y)) ≫
          (e.hom.app Y ⊗ₘ e.hom.app X) = (doubleMonadRMatrix k H Y.unmop X.unmop).mop := by
  obtain ⟨e, he, hR, -⟩ := exists_iso_inductionMonad s
  refine ⟨e, he, fun X Y => ?_⟩
  rw [← hR X Y, Centralizer.Structure.rMatrix]

end Hopf.DoubleCenter
