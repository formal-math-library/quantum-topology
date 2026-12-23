import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transport
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.ConstantFamily

/-!
# Sections of constant families

The maps out of triples of the families constant at a section `σ` of `W`, and so their sections
over a diagram, are the values of `σ`.

## Main result

* `InfinityCat.mappingFibration.toSections_constantsSection`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} (N : Over S) {W : Over S} (σ : Over.mk (𝟙 S) ⟶ W)

/-- **The constant families are the values of the section on triples.** -/
theorem curriedMap_constantsSection (T : Over S) :
    (curriedMap T N W).app _ (sectionCylinderPoint (constantsSection N σ) T.hom) =
      sectionCylinderPoint σ (arrowTriples.hom T.hom N.hom) := by
  refine Subtype.ext ?_
  let k : cylinderOver T (SSet.stdSimplex.obj ⦋0⦌) ⟶ Over.mk (𝟙 S) :=
    Over.homMk (fst _ _ ≫ T.hom) (Category.comp_id _)
  let f : cylinderOver T (SSet.stdSimplex.obj ⦋0⦌) ⟶ mappingFibration N W :=
    cylinderHom (n := op ⦋0⦌) (sectionCylinderPoint (constantsSection N σ) T.hom)
  have e : f = k ≫ constantsSection N σ := Over.OverMorphism.ext (Category.assoc _ _ _).symm
  change cylinderAdjunct f = fst _ _ ≫ arrowTriples.hom T.hom N.hom ≫ σ.left
  rw [cylinderAdjunct, e, adjunctMap_comp, constantsSection, adjunctMap_ofAdjunct]
  refine (congrArg (cylinderTriple T.hom N.hom _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ σ.left) (arrowTriplesMap_hom k.left (Over.w k) N.hom)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ.left) ?_)).trans (Category.assoc _ _ _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.hom)
    (cylinderTriple_end T.hom N.hom _)).trans (Category.assoc _ _ _))

variable {N} {K T : Over S} (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S)) (u : K ⟶ N)
  (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

/-- **The sections of the constant families are the values of the section.** -/
theorem toSections_constantsSection :
    (toSections W ρ hρ u α β hα hβ hαβ).app _
        (sectionCylinderPoint (constantsSection N σ) T.hom) =
      sectionCylinderPoint σ (α ≫ arrowTarget S) :=
  (congrArg ((mapOver.precomp _ (sectionsTriple_hom ρ hρ u α β hα hβ hαβ) W.hom).app _)
    (curriedMap_constantsSection N σ T)).trans
      (precomp_sectionCylinderPoint σ _ (sectionsTriple_hom ρ hρ u α β hα hβ hαβ))

end InfinityCat.mappingFibration

end
