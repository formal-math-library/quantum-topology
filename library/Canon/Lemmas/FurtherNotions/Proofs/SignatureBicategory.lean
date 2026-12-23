/-
Any two componentwise-signature bordism bicategories are equivalent.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleAnomaly
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RelationsHold
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Faithful
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Reach
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ZeroLift
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Equivalence
import Canon.Lemmas.FurtherTheory.SignatureBicategory.Unique

/-!
# The componentwise-signature bordism bicategory is determined up to equivalence

Every class of 3-dimensional bordisms carries a bounding 4-manifold of signature zero, and
signatures determine bounding 4-manifolds up to bordism.  So the choices of gluings do not matter:
the description `Bordism.ComponentwiseSignatureBordismBicategory` determines the bicategory up to
equivalence.  That there is one is
`BordismPresentation.Signature.nonempty_componentwiseSignatureBordismBicategory`.

The bicategory is the one that the source names: it is equivalent, as a symmetric monoidal
bicategory, to the free one `F(M)`, with both hexagon equations in `M`.

## Main results

* `FurtherNotions.SignatureBicategory.exists_pseudofunctor_bijective`: one bicategory receives from
  every componentwise-signature bordism bicategory a pseudofunctor which is bijective on the cells.
* `FurtherNotions.SignatureBicategory.exists_model_isBiequivalence`: the generators and relations of
  the braided presentation present the bicategory.
* `FurtherNotions.SignatureBicategory.exists_isEquivalence_of_isFree`: the equivalence with `F(M)`.
* `FurtherNotions.SignatureBicategory.exists_isEquivalence`: any two are equivalent as symmetric
  monoidal bicategories.

## See more

* B. Bartlett, C. L. Douglas, C. J. Schommer-Pries, J. Vicary, *Extended 3-dimensional bordism as
  the theory of modular objects*.
-/

open CategoryTheory Bicategory Function Bordism BordismB.CSig
open BordismPresentation BordismPresentation.Signature BordismPresentation.Model

namespace FurtherNotions.SignatureBicategory

/-- **Any two componentwise-signature bordism bicategories are equivalent**: one bicategory
receives from each of them a pseudofunctor which is bijective on objects, on 1-cells and on
2-cells. -/
theorem exists_pseudofunctor_bijective :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D),
      ∀ B : ComponentwiseSignatureBordismBicategory, ∃ F : B.carrier ⥤ᵖ D,
        Bijective F.obj ∧ (∀ a b : B.carrier, Bijective fun f : a ⟶ b => F.map f) ∧
          ∀ (a b : B.carrier) (f g : a ⟶ b), Bijective fun η : f ⟶ g => F.map₂ η :=
  FurtherTheory.SignatureBicategory.exists_pseudofunctor_bijective
    exists_hasZeroSignature weightsDetermine

variable (B : ComponentwiseSignatureBordismBicategory)

/-- **The braided presentation presents the bicategory.**  The circle with its pairs of pants and
discs is a model of the presentation whose words reach every object and every surface, whose
paragraphs reach every 2-cell, and in which two paragraphs agree only if they agree in every
model. -/
theorem exists_model_isBiequivalence :
    ∃ φ : braidedPresentation.{0}.Model B.toSymMonBicat, φ.IsBiequivalence := by
  have hinv := invertibleOverCylinders_bicategory B
  obtain ⟨P, hP⟩ := exists_circlePseudomonoid B
  obtain ⟨D, -, hD, hG, I, hI, hx, em, ec, eu, ee, hF, hC⟩ := exists_isModular_data hP
  obtain ⟨x, hx₀⟩ := Quot.exists_rep (B.hom₂ (dataValue D anomalyCylinder.{0}))
  have hn : IsUnit (-1 : ℤ) := isUnit_one.neg
  have hξ : dataValue D anomalyCylinder.{0} = D.bubble D.twist.hom (𝟙 _) :=
    (dataValue_bubble D _ _).trans
      (congrArg (D.bubble D.twist.hom) (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _))
  have hsig := hG.isSignature_bubble_twist (fun _ _ => weightsDetermine _ _)
    (hasGoodStructureCells B) hF hI hC (hx₀.trans (congrArg B.hom₂ hξ))
  refine ⟨modularModelOfData D hD, exists_equivalence_evalWord hinv hx, fun a b g => ?_,
    fun _ _ γ => hF.exists_paragraph_eq hI hD hx₀ hn hsig γ, fun _ _ =>
      ⟨fun e _ ψ => hF.paragraph_eq hI hD hx₀ hn hsig ψ e, Universal.paragraph_eq_of_forall _⟩⟩
  let ha := B.cells.obj_evalWord (o' := fun _ => circleObj) (fun _ => hx) a
  let hb := B.cells.obj_evalWord (o' := fun _ => circleObj) (fun _ => hx) b
  obtain ⟨s, ⟨i⟩⟩ := Surfaces.exists_model_sentence_iso
    (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) rfl
    (heq_of_eq (Generation.classOf_mul hI)) (heq_of_eq (Generation.classOf_comul hI))
    (heq_of_eq (Generation.classOf_unit hI)) (heq_of_eq (Generation.classOf_counit hI))
    (B.cells.bord ha hb g)
  exact ⟨s, nonempty_iso_of_bord_iso hinv ha hb
    (B.cells.sentenceCmp (fun _ => hx) (ForwardsData.genCmp hx em ec eu ee) s ≪≫ i)⟩

/-- **The bicategory is `F(M)`**: a free symmetric monoidal bicategory on the braided presentation
is equivalent to it. -/
theorem exists_isEquivalence_of_isFree {F : SymMonBicat.{0, 0, 0}}
    (hF : braidedPresentation.{0}.IsFree F) :
    ∃ H : SymmetricMonoidalHomomorphism F B.toSymMonBicat, H.IsEquivalence :=
  let ⟨_, hφ⟩ := exists_model_isBiequivalence B
  Universal.exists_isEquivalence_of_isFree hF hφ

/-- **Any two componentwise-signature bordism bicategories are equivalent as symmetric monoidal
bicategories.** -/
theorem exists_isEquivalence (B' : ComponentwiseSignatureBordismBicategory) :
    ∃ H : SymmetricMonoidalHomomorphism B.toSymMonBicat B'.toSymMonBicat, H.IsEquivalence :=
  let ⟨_, hφ⟩ := exists_model_isBiequivalence B
  let ⟨_, hψ⟩ := exists_model_isBiequivalence B'
  Universal.exists_isEquivalence_of_isBiequivalence hφ hψ

end FurtherNotions.SignatureBicategory
