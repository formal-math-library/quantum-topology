/-
The componentwise-signature bordism bicategory from the classical facts on bordism groups.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Assembly
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.CompanionExists
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.RegroupNatural
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumLaws
import Canon.Lemmas.FurtherTheory.SignatureGluing.Existence

/-!
# Existence of the componentwise-signature bordism bicategory

The symmetric monoidal bicategory needs no more than the bicategory of
`Canon.Lemmas.FurtherTheory.SignatureGluing.Existence`: a bounding 4-manifold of weight zero over
every class of 3-dimensional bordisms (the third bordism group vanishes) and that signatures
determine bounding 4-manifolds up to bordism (the fourth is detected by the signature).

## Main results

* `FurtherTheory.SignatureBicategory.nonempty_componentwiseSignatureBordismBicategory`.
-/

noncomputable section

namespace FurtherTheory.SignatureBicategory

open BordismB BordismB.CSig BordismPresentation.Signature

/-- Gluings of the cells can be chosen as soon as every class of 3-dimensional bordisms has weight
zero over it. -/
theorem nonempty_gluingData_of_zero
    (hzero : ∀ {A B : Obj} (f g : CSig.Hom A B) (K : TwoBordism.Class f.bordism g.bordism),
      ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature) : Nonempty GluingData :=
  nonempty_gluingData
    (fun {A B C} f g => by
      obtain ⟨K, eI, eS, eO, hK, V, hV, k₁, k₂, h⟩ :=
        exists_hom_isCollaredGluing f g (isGluing_glueL_glueR f.bordism g.bordism)
      exact ⟨⟨K, eI, eS, eO, hK, V, hV⟩, k₁, k₂, h⟩)
    hzero SignatureGluing.exists_stackedGluing
    fun hh hh' x y => SignatureGluing.exists_horizontalGluing hh hh' x y

/-- **The bicategory exists**, given the two facts on bordism groups: weight zero over every class
of 3-dimensional bordisms, and signatures determine the classes. -/
theorem nonempty_componentwiseSignatureBordismBicategory
    (hzero : ∀ {A B : Obj} (f g : CSig.Hom A B) (K : TwoBordism.Class f.bordism g.bordism),
      ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature)
    (hdet : ∀ A B : Obj, WeightsDetermine A B) :
    Nonempty Bordism.ComponentwiseSignatureBordismBicategory := by
  obtain ⟨G⟩ := nonempty_gluingData_of_zero hzero
  have hL : IsLocal := ⟨hdet, stackedLocality, horizontalLocality⟩
  obtain ⟨T⟩ := nonempty_companionData G.operations
  exact ⟨bordismBicategory (G.isClosedFamilies (hO := G.operationLaws hL isNeutral isZeroGluing)
    (G.isClosedCompanion T (G.isClosedMonoidal hL isNeutral isZeroGluing))
    (G.sumLaws hL isNeutral) hL isNeutral)⟩

end FurtherTheory.SignatureBicategory

end
