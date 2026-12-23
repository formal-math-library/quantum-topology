/-
Field theories with values in finite semisimple categories and their modular categories with roots
of the anomaly.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Final
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleAnomaly
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RelationsHold
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Faithful
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Reach
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Classification.Assembly
import Canon.FurtherTheorems.CauchyTarget

/-!
# The modular category with roots of a field theory

The circle of a componentwise-signature bordism bicategory is part of a modular object. A symmetric
monoidal homomorphism to the finite semisimple linear categories makes the category of the circle a
modular category, and the anomaly on the cylinder acts on its factors by roots of the anomaly. This
gives a bijection on classes.

## Main results

* `FurtherTheorems.CauchyTarget.IsRootedCategoryOf V hD Z Q`: the relation.
* `FurtherTheorems.CauchyTarget.exists_isRootedCategoryOf_classification`: **the bijection**.
-/

universe uC

open CategoryTheory Bicategory TensorCat Bordism BordismB.CSig
open FinSemisimpleLinCat DeligneSymMonBicat
open BordismPresentation BordismPresentation.Classification BordismPresentation.Model
open BordismPresentation.Signature

noncomputable section

namespace FurtherTheorems.CauchyTarget

section

variable {k : Type} [Field k] [IsAlgClosed k] (V : DeligneSymMonBicat.{0, 0, uC} k)
  {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}

/-- The modular category `Q` with a root of the anomaly in each factor is made of the image under
`Z` of a modular object, whose anomaly acts on each factor by its root. -/
def IsRootedCategoryOf (hD : D.IsModular)
    (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat)
    (Q : AnomalyRootedModularCat.{0, 0, uC} k) : Prop :=
  let P := balancedPart hD.1
  RootedCellsMake V Q (Z.obj D.obj) (Z.mapMul P.toPseudomonoid) (Z.mapOne P.toPseudomonoid)
    (Z.mapAssoc P.toPseudomonoid) (Z.mapLeftUnit P.toPseudomonoid)
    (Z.mapRightUnit P.toPseudomonoid) (Z.mapBraid P.braid) (Z.mapTwist P.twist)
    (Z.mapTwist (anomalyIso D hD))

end

/-- **The bijection**: a homomorphism has a category with roots, every category with roots is that
of a homomorphism, and homomorphisms are equivalent exactly when their categories with roots
are. -/
theorem exists_isRootedCategoryOf_classification {B : ComponentwiseSignatureBordismBicategory}
    {P : BalancedPseudomonoid B.toSymMonBicat} (hP : B.IsCirclePseudomonoid P) :
    ∃ (D : ModularObjectData B.toSymMonBicat) (hD : D.IsModular), balancedPart hD.1 = P ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (V : DeligneSymMonBicat.{0, 0, uC} k),
        (∀ Z, ∃ Q, IsRootedCategoryOf V hD Z Q) ∧ (∀ Q, ∃ Z, IsRootedCategoryOf V hD Z Q) ∧
          ∀ Z Z' Q Q', IsRootedCategoryOf V hD Z Q → IsRootedCategoryOf V hD Z' Q' →
            (Z.IsEquivalentTo Z' ↔ Q.IsEquivalent Q') := by
  obtain ⟨D, hext, hD, hG, I, hI, hx, em, ec, eu, ee, hF, hC⟩ := exists_isModular_data hP
  refine ⟨D, hD, ?_, fun k _ _ V => ?_⟩
  · obtain ⟨co, ce, e₁, e₂, e₁', e₂', ν, μ, ν', μ', rfl⟩ := hext
    rfl
  obtain ⟨x, hx₀⟩ := Quot.exists_rep (B.hom₂ (dataValue D anomalyCylinder.{0}))
  have hn : IsUnit (-1 : ℤ) := isUnit_one.neg
  have hξ : dataValue D anomalyCylinder.{0} = D.bubble D.twist.hom (𝟙 _) :=
    (dataValue_bubble D _ _).trans
      (congrArg (D.bubble D.twist.hom) (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _))
  have hsig := hG.isSignature_bubble_twist (fun _ _ => weightsDetermine _ _)
    (hasGoodStructureCells B) hF hI hC (hx₀.trans (congrArg B.hom₂ hξ))
  let M := braidedPresentation.{0}
  let φ₀ := modularModelOfData _ hD
  have hW := carriesTo_freeCoordinates M φ₀
  obtain ⟨hobj, hhom⟩ := reaches_of_circleComparisons hx em ec eu ee hI
    (invertibleOverCylinders_bicategory B) (bijective_word_freeModel M).2 hW
  have hfull := Generation.exists_map₂_eq_of_carriesTo (isBiequivalence_freeModel M) hW
    fun f g γ => hF.exists_paragraph_eq hI hD hx₀ hn hsig γ
  obtain ⟨S, J, hJ⟩ := Universal.exists_presentation_of_reaches hobj hhom hfull
  have hiff : ∀ (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat) φ,
      (((freeCoordinates M).homomorphism φ₀).comp Z).IsEquivalentTo
        ((freeCoordinates M).homomorphism φ) → ∀ Q,
      (IsRootedCategoryOf V hD Z Q ↔ IsRootedCategoryOfData V φ.braidedData Q) :=
    fun Z φ hZ Q => (isRootedCategoryOfData_image_iff hJ Z hZ).symm
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := M.freeQuotient) (M' := V.toSymMonBicat)
  have hsecond := fun φ : M.Model V.toSymMonBicat =>
    hexagonLaw'_of_isRibbon (isModular_braidedData φ).1
  have hcomp : ∀ {Z Z' : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat},
      Z.IsEquivalentTo Z' → (((freeCoordinates M).homomorphism φ₀).comp Z).IsEquivalentTo
        (((freeCoordinates M).homomorphism φ₀).comp Z') := fun h =>
    (SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo.refl _).comp_congr h
  refine ⟨fun Z => ?_, fun Q => ?_, fun Z Z' Q Q' hQ hQ' => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_isEquivalentTo_freeCoordinates _
      (((freeCoordinates M).homomorphism φ₀).comp Z)
    obtain ⟨Q, hQ⟩ := exists_rootedCat_of_data V _ (isModular_braidedData φ) (hsecond φ)
    exact ⟨Q, (hiff Z φ hφ Q).2 hQ⟩
  · obtain ⟨ψ, -, hQ⟩ := exists_model_of_rootedCat V Q
    obtain ⟨Z, hZ⟩ := Universal.exists_comp_isEquivalentTo_of_carriesTo
      (isBiequivalence_freeModel M) (bijective_word_freeModel M).2 hW
      (carriesTo_freeCoordinates _ ψ) hobj hhom hfull
      fun p q h => hF.paragraph_eq hI hD hx₀ hn hsig ψ h
    exact ⟨Z, (hiff Z ψ hZ Q).2 hQ⟩
  · obtain ⟨φ, hφ⟩ := exists_isEquivalentTo_freeCoordinates _
      (((freeCoordinates M).homomorphism φ₀).comp Z)
    obtain ⟨φ', hφ'⟩ := exists_isEquivalentTo_freeCoordinates _
      (((freeCoordinates M).homomorphism φ₀).comp Z')
    constructor
    · intro h
      exact isEquivalent_of_isRootedCategoryOfData V (isModular_braidedData φ) (hsecond φ)
        ((hiff Z φ hφ Q).1 hQ) ((hiff Z' φ (e.trans (e.symm (hcomp h)) hφ) Q').1 hQ')
    · intro h
      exact Universal.isEquivalentTo_of_comp_isEquivalentTo hobj hhom hfull (e.trans hφ (e.trans
        (isEquivalentTo_of_isEquivalent V _ _ ((hiff Z φ hφ Q).1 hQ) ((hiff Z' φ' hφ' Q').1 hQ') h)
          (e.symm hφ')))

end FurtherTheorems.CauchyTarget
