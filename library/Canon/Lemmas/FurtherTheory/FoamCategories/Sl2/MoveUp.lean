/-
Complexes of 1-morphisms of foams moved in both gradings.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.BarNatan.Cone
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# Complexes moved in both gradings

* `FurtherTheory.Sl2Homology.moved`: multiplication by `q ^ n` and a move up by `n` in the
  homological degree, as an additive functor, with the values of `FoamCat.Sl2.moveUp`.
* `FurtherTheory.Sl2Homology.nonempty_moved`: it keeps homotopy equivalences.
* `FurtherTheory.Sl2Homology.movedSingleIso`: its value on a web in one degree.
-/

open CategoryTheory Bicategory Limits
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.Sl2Homology

variable {m : ℕ} {a b : FoamZero m} (n : ℤ)

/-- Multiplication by `q ^ n` and a move up by `n` in the homological degree, as a functor. -/
def moved : CochainComplex (a ⟶ b) ℤ ⥤ CochainComplex (a ⟶ b) ℤ :=
  (FoamZero.shift a b (-n)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ shiftFunctor _ (-n)

instance : (moved (a := a) (b := b) n).Additive :=
  inferInstanceAs ((FoamZero.shift a b (-n)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    shiftFunctor _ (-n)).Additive

/-- Homotopy equivalent complexes are so when they are moved. -/
theorem nonempty_moved {K L : CochainComplex (a ⟶ b) ℤ} (e : HomotopyEquiv K L) :
    Nonempty (HomotopyEquiv ((moved n).obj K) ((moved n).obj L)) :=
  haveI : HasZeroObject (a ⟶ b) := hasZeroObject_of_hasFiniteBiproducts _
  haveI := hasBinaryBiproducts_of_finite_biproducts (a ⟶ b)
  CochainComplex.nonempty_homotopyEquiv_shift
    ⟨(FoamZero.shift a b (-n)).mapHomotopyEquiv e⟩ (-n)

/-- A moved web in one degree. -/
def movedSingleIso [HasZeroObject (a ⟶ b)] (X : a ⟶ b) {p p' : ℤ} (hp : p + n = p') :
    (moved n).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) p).obj X) ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) p').obj ((FoamZero.shift a b (-n)).obj X) :=
  (shiftFunctor _ (-n)).mapIso ((HomologicalComplex.singleMapHomologicalComplex _ _ p).app X) ≪≫
    ((CochainComplex.singleFunctors (a ⟶ b)).shiftIso (-n) p' p (by omega)).app _

end FurtherTheory.Sl2Homology

end
