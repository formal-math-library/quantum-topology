import Canon.LanglandsSatake.Torus.Convolution
import Canon.Lemmas.LanglandsSatake.Torus.DualTorusRepresentations

/-!
# The plain symmetry of convolution on the Satake category of a torus

Taking stalks is monoidal from convolution to the graded tensor product, so the exchange of stalks
is a symmetry for convolution.  For it the equivalences with graded vector spaces and with the
representations of the dual torus are symmetric monoidal.

## Main definitions

* `LanglandsSatake.Torus.plainConvolutionSymmetric`: the symmetric category.
* `LanglandsSatake.Torus.toGradedVecConvolutionBraided`: the functor to graded vector spaces.
* `LanglandsSatake.Torus.toDualTorusRepConvolutionBraided`: the functor to representations.
-/

noncomputable section

set_option maxSynthPendingDepth 4

universe u

open CategoryTheory MonoidalCategory LanglandsStatement
open Functor.LaxMonoidal Functor.Monoidal

namespace LanglandsSatake.Torus

open scoped Classical

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- Convolution with the exchange of stalks, without signs. -/
@[implicit_reducible]
def plainConvolutionSymmetric :
    letI := convolutionMonoidal k M
    SymmetricCategory (TorusSatakeCat k M) :=
  letI := convolutionMonoidal k M
  letI := stalksMonoidal (k := k) (M := M)
  SymmetricCategory.ofFullyFaithful (D := Stalks k M) (stalks k M)

set_option maxHeartbeats 1600000 in
/-- The stalks respect the exchange. -/
@[implicit_reducible]
def stalksConvolutionBraided :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    (stalks k M).Braided :=
  letI := convolutionMonoidal k M
  letI := stalksMonoidal (k := k) (M := M)
  letI := plainConvolutionSymmetric k M
  { braided := fun A B => by
      simp +instances [plainConvolutionSymmetric, SymmetricCategory.ofFullyFaithful,
        SymmetricCategory.ofFaithful, BraidedCategory.ofFullyFaithful,
        BraidedCategory.ofFaithful] }

/-- The stalks of the exchange for convolution, through the comparison with the graded tensor
product, are the exchange of graded spaces. -/
theorem stalksTensorConvolveIso_map_braiding (A B : TorusSatakeCat k M) :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    (stalksTensorConvolveIso A B).hom ≫ (stalks k M).map (β_ A B).hom ≫
        (stalksTensorConvolveIso B A).inv =
      (GradedObject.Monoidal.braiding ((stalks k M).obj A) ((stalks k M).obj B)).hom := by
  let := convolutionMonoidal k M
  let := plainConvolutionSymmetric k M
  let := stalksConvolutionBraided k M
  have h := Functor.LaxBraided.braided (F := stalks k M) A B
  refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_)
  exact h

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The stalks at the points `t^λ` respect convolution and the exchange. -/
@[implicit_reducible]
def cocharacterStalksConvolutionBraided :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    (TorusSatakeCat.cocharacterStalks (k := k) (M := M)).Braided :=
  letI := convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  letI := stalksConvolutionBraided k M
  letI : (GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M) :
      GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k) ⥤
        GradedObject (M →+ ℤ) (ModuleCat.{u} k)).Braided :=
    GradedObject.reindexBraided (k := k) (I := M →+ ℤ) (J := TorusGrassmannianPoints k M)
      (cocharacterEquiv k M)
  (inferInstance :
    (stalks k M ⋙ GradedObject.comap (ModuleCat.{u} k) (cocharacterEquiv k M)).Braided)

/-- The functor to graded vector spaces is symmetric monoidal for convolution and the plain
exchange. -/
@[implicit_reducible]
def toGradedVecConvolutionBraided :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    (TorusSatakeCat.toGradedVec (k := k) (M := M)).Braided :=
  letI := convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  letI := cocharacterStalksConvolutionBraided k M
  letI : (TorusSatakeCat.toGradedVec (k := k) (M := M)).Monoidal :=
    ObjectProperty.liftMonoidal _ _ _
  { braided := fun A B => ObjectProperty.hom_ext _
      (Functor.LaxBraided.braided (F := TorusSatakeCat.cocharacterStalks (k := k) (M := M)) A B) }

/-- The functor to representations of the dual torus is symmetric monoidal for convolution and
the plain exchange. -/
@[implicit_reducible]
def toDualTorusRepConvolutionBraided :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    (toDualTorusRep k M).Braided :=
  letI := convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  letI := toGradedVecConvolutionBraided k M
  letI : (FDComod.ofFamily k (M →+ ℤ)).Braided := gradedRepBraided
  inferInstanceAs (TorusSatakeCat.toGradedVec ⋙ FDComod.ofFamily k (M →+ ℤ)).Braided

end LanglandsSatake.Torus

end
