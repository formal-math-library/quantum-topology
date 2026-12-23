import Canon.Lemmas.Bicategory.CompositeAssociatorTransformation
import Canon.Lemmas.Bicategory.UnitsAlongImage
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Composite

/-!
# Composites of weak compatible monoidal equivalences up to equivalence

Composition of weak compatible monoidal equivalences respects equivalence and is associative up to
equivalence.

## Main results

* `HigherFusion.IdentifiedMultifusion.WeakHom.comp_congr`: composites of equivalent factors.
* `HigherFusion.IdentifiedMultifusion.WeakHom.comp_assoc`: associativity.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

open LinearGrayCat

variable {k : Type w} [Field k]

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

namespace IdentifiedMultifusion

variable {W X Y Z : IdentifiedMultifusion.{w, u} (k := k) π}

namespace WeakHom

open MonoidalTransformationData

namespace Equivalence

section Post

variable {G G' : WeakHom W X} (θ : Equivalence G G') (H : WeakHom X Y)

/-- The image of a transformation under a fixed factor after it. -/
def postTrans : MonoidalTransformation (G.comp H).hom (G'.comp H).hom :=
  .ofData (SymBicatTri.postMTD θ.trans.toMonoidalTransformationData
    H.hom.toMonoidalHomomorphismData) (θ.trans.isMonoidalTransformation.postMTD _)

/-- The compatibilities on central endomorphisms correspond along the image. -/
theorem central_postTrans (e : E) : (θ.postTrans H).toMonoidalTransformationData.UnitsAlong
    ((G.comp H).centralSquare e) ((G'.comp H).centralSquare e) := by
  have h := (θ.central_along e).postMTD H.hom.toMonoidalHomomorphismData (H.centralSquare e)
  rw [centralSquare_comp, centralSquare_comp]
  exact h

/-- The compatibilities on Müger centres correspond along the image. -/
theorem centre_postTrans (z : F) : (θ.postTrans H).toMonoidalTransformationData.UnitsAlong
    ((G.comp H).centreSquare z) ((G'.comp H).centreSquare z) := by
  have h := (θ.centre_along z).postMTD H.hom.toMonoidalHomomorphismData (H.centreSquare z)
  rw [centreSquare_comp, centreSquare_comp]
  exact h

/-- Equivalent factors before a fixed one have equivalent composites. -/
def postWhisker : Equivalence (G.comp H) (G'.comp H) :=
  ofSquares (θ.postTrans H)
    (fun a => SymBicatGeneral.isEquivalence_pseudofunctor_map H.hom.toPseudofunctor
      (θ.isEquivalence a)) (θ.central_postTrans H) (θ.centre_postTrans H)

end Post

section Pre

variable (G : WeakHom W X) {H H' : WeakHom X Y} (θ : Equivalence H H')

/-- The restriction of a transformation along a fixed factor before it. -/
def preTrans : MonoidalTransformation (G.comp H).hom (G.comp H').hom :=
  .ofData (SymBicatTri.preMTD G.hom.toMonoidalHomomorphismData
    θ.trans.toMonoidalTransformationData) (θ.trans.isMonoidalTransformation.preMTD _)

/-- The compatibilities on central endomorphisms correspond along the restriction. -/
theorem central_preTrans (e : E) : (θ.preTrans G).toMonoidalTransformationData.UnitsAlong
    ((G.comp H).centralSquare e) ((G.comp H').centralSquare e) := by
  have h := (unitsAlong_preMTD_iff G.hom.toMonoidalHomomorphismData (G.centralSquare e) _).2
    (θ.central_along e)
  rw [centralSquare_comp, centralSquare_comp]
  exact h

/-- The compatibilities on Müger centres correspond along the restriction. -/
theorem centre_preTrans (z : F) : (θ.preTrans G).toMonoidalTransformationData.UnitsAlong
    ((G.comp H).centreSquare z) ((G.comp H').centreSquare z) := by
  have h := (unitsAlong_preMTD_iff G.hom.toMonoidalHomomorphismData (G.centreSquare z) _).2
    (θ.centre_along z)
  rw [centreSquare_comp, centreSquare_comp]
  exact h

/-- Equivalent factors after a fixed one have equivalent composites. -/
def preWhisker : Equivalence (G.comp H) (G.comp H') :=
  ofSquares (θ.preTrans G) (fun a => θ.isEquivalence (G.hom.obj a)) (θ.central_preTrans G)
    (θ.centre_preTrans G)

end Pre

section Assoc

variable (G : WeakHom W X) (H : WeakHom X Y) (K : WeakHom Y Z)

/-- The transformation between the two bracketings of a composite. -/
def assocTrans : MonoidalTransformation ((G.comp H).comp K).hom (G.comp (H.comp K)).hom :=
  .ofData (G.hom.toMonoidalHomomorphismData.assocMTD H.hom.toMonoidalHomomorphismData
      K.hom.toMonoidalHomomorphismData)
    (MonoidalHomomorphismData.isMonoidalTransformation_assocMTD ..)

/-- The compatibilities on central endomorphisms correspond along the associator. -/
theorem central_assocTrans (e : E) : (assocTrans G H K).toMonoidalTransformationData.UnitsAlong
    (((G.comp H).comp K).centralSquare e) ((G.comp (H.comp K)).centralSquare e) := by
  have h := MonoidalHomomorphismData.unitsAlong_assocMTD G.hom.toMonoidalHomomorphismData
    H.hom.toMonoidalHomomorphismData K.hom.toMonoidalHomomorphismData (G.centralSquare e)
    (H.centralSquare e) (K.centralSquare e)
  rw [centralSquare_comp, centralSquare_comp, centralSquare_comp, centralSquare_comp]
  exact h

/-- The compatibilities on Müger centres correspond along the associator. -/
theorem centre_assocTrans (z : F) : (assocTrans G H K).toMonoidalTransformationData.UnitsAlong
    (((G.comp H).comp K).centreSquare z) ((G.comp (H.comp K)).centreSquare z) := by
  have h := MonoidalHomomorphismData.unitsAlong_assocMTD G.hom.toMonoidalHomomorphismData
    H.hom.toMonoidalHomomorphismData K.hom.toMonoidalHomomorphismData (G.centreSquare z)
    (H.centreSquare z) (K.centreSquare z)
  rw [centreSquare_comp, centreSquare_comp, centreSquare_comp, centreSquare_comp]
  exact h

/-- The two bracketings of a composite are equivalent. -/
def assoc : Equivalence ((G.comp H).comp K) (G.comp (H.comp K)) :=
  ofSquares (assocTrans G H K) (fun _ => Bicategory.IsEquivalence.id _) (central_assocTrans G H K)
    (centre_assocTrans G H K)

end Assoc

end Equivalence

/-- Composites of equivalent weak compatible monoidal equivalences are equivalent. -/
theorem comp_congr {G G' : WeakHom W X} {H H' : WeakHom X Y} (h : G ≈ G') (h' : H ≈ H') :
    G.comp H ≈ G'.comp H' :=
  let ⟨θ⟩ := h
  let ⟨ψ⟩ := h'
  ⟨(θ.postWhisker H).comp (ψ.preWhisker G')⟩

/-- Composition of weak compatible monoidal equivalences is associative up to equivalence. -/
theorem comp_assoc (G : WeakHom W X) (H : WeakHom X Y) (K : WeakHom Y Z) :
    (G.comp H).comp K ≈ G.comp (H.comp K) :=
  ⟨.assoc G H K⟩

end WeakHom

end IdentifiedMultifusion

end HigherFusion
