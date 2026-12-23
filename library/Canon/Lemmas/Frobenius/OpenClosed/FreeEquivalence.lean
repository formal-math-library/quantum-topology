/-
Functors out of a category free on a knowledgeable Frobenius object.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage

/-!
# Evaluation at a knowledgeable Frobenius object

A braided functor carries a knowledgeable Frobenius object to one.  If the source is free on it,
evaluation is an equivalence of the braided functors with the knowledgeable Frobenius objects of
the target.

## Main definitions and results

* `CategoryTheory.KnowledgeableFrobenius.evalFunctor`: the evaluation.
* `CategoryTheory.IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.isEquivalence_evalFunctor`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

universe v₀ u₀ v u

namespace CategoryTheory

variable {X : Type u₀} [Category.{v₀} X] [MonoidalCategory X] [SymmetricCategory X]
  (P : KnowledgeableFrobenius X) (V : Type u) [Category.{v} V] [MonoidalCategory V]
  [SymmetricCategory V]

namespace KnowledgeableFrobenius

variable {V}

/-- The image of a knowledgeable Frobenius object under a braided functor. -/
abbrev imageObj (F : X ⥤ V) [F.Braided] : KnowledgeableFrobenius V where
  A := F.obj P.A
  C := F.obj P.C
  frobA := FrobeniusObj.map F P.A
  symmA := IsSymmetricFrobeniusObj.map F P.A
  frobC := FrobeniusObj.map F P.C
  commC := isCommMonObj_map F P.C
  ι := F.map P.ι
  ιStar := F.map P.ιStar
  isKnowledgeable := IsKnowledgeable.map F P.A P.C P.ι P.ιStar

variable (V)

/-- Evaluation of braided functors at a knowledgeable Frobenius object. -/
def evalFunctor : BraidedFunctor X V ⥤ KnowledgeableFrobenius V where
  obj F := P.imageObj F.toFunctor
  map {F _} t :=
    { homA := t.hom.app P.A
      homC := t.hom.app P.C
      isFrobeniusHomA := IsFrobeniusHom.app F.toFunctor P.A t.hom
      isFrobeniusHomC := IsFrobeniusHom.app F.toFunctor P.C t.hom
      ι_comm := t.hom.naturality P.ι
      ιStar_comm := t.hom.naturality P.ιStar }
  map_id _ := rfl
  map_comp _ _ := rfl

end KnowledgeableFrobenius

variable {P}

/-- If the source is free on `P`, evaluation at `P` is an equivalence. -/
theorem IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.isEquivalence_evalFunctor
    (h : IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{v₀, u₀, v, u} P) :
    (P.evalFunctor V).IsEquivalence where
  faithful :=
    { map_injective := fun {F G} s t hst => by
        have hA : s.hom.app P.A = t.hom.app P.A :=
          congrArg KnowledgeableFrobenius.Hom.homA hst
        have hC : s.hom.app P.C = t.hom.app P.C :=
          congrArg KnowledgeableFrobenius.Hom.homC hst
        have h1 := IsFrobeniusHom.app F.toFunctor P.A t.hom (G := G.toFunctor)
        have h2 := IsFrobeniusHom.app F.toFunctor P.C t.hom (G := G.toFunctor)
        exact BraidedFunctor.Hom.ext ((h.existsUnique_natTrans V F.toFunctor G.toFunctor
          (t.hom.app P.A) (t.hom.app P.C) (t.hom.naturality P.ι) (t.hom.naturality P.ιStar)).unique
            ⟨s.isMonoidal, hA, hC⟩ ⟨t.isMonoidal, rfl, rfl⟩) }
  full :=
    { map_surjective := fun {F G} g => by
        let gA : F.toFunctor.obj P.A ⟶ G.toFunctor.obj P.A := g.homA
        let gC : F.toFunctor.obj P.C ⟶ G.toFunctor.obj P.C := g.homC
        have h1 : IsFrobeniusHom gA := g.isFrobeniusHomA
        have h2 : IsFrobeniusHom gC := g.isFrobeniusHomC
        obtain ⟨θ, ⟨hθ, hA, hC⟩, -⟩ := h.existsUnique_natTrans V F.toFunctor G.toFunctor
          gA gC g.ι_comm g.ιStar_comm
        exact ⟨{ hom := θ, isMonoidal := hθ }, KnowledgeableFrobenius.Hom.ext hA hC⟩ }
  essSurj :=
    { mem_essImage := fun Q => by
        obtain ⟨F, hF, eA, eC, hA, hA', hC, hC', hι, hιs⟩ := h.exists_functor V Q
        let B : BraidedFunctor X V := { toFunctor := F, braided := hF }
        have hfA : IsFrobeniusHom eA.hom := { toIsMonHom := hA, toIsComonHom := hA' }
        have hfC : IsFrobeniusHom eC.hom := { toIsMonHom := hC, toIsComonHom := hC' }
        let f : (P.evalFunctor V).obj B ⟶ Q :=
          { homA := eA.hom, homC := eC.hom, isFrobeniusHomA := hfA, isFrobeniusHomC := hfC
            ι_comm := hι, ιStar_comm := hιs }
        have iA : IsFrobeniusHom eA.inv := { }
        have iC : IsFrobeniusHom eC.inv := { }
        refine ⟨B, ⟨⟨f, ?_, ?_, ?_⟩⟩⟩
        · exact
            { homA := eA.inv, homC := eC.inv
              isFrobeniusHomA := iA
              isFrobeniusHomC := iC
              ι_comm := by
                change Q.ι ≫ eA.inv = eC.inv ≫ F.map P.ι
                rw [Iso.comp_inv_eq, Category.assoc]
                exact ((Iso.inv_comp_eq eC).2 hι).symm
              ιStar_comm := by
                change Q.ιStar ≫ eC.inv = eA.inv ≫ F.map P.ιStar
                rw [Iso.comp_inv_eq, Category.assoc]
                exact ((Iso.inv_comp_eq eA).2 hιs).symm }
        · exact KnowledgeableFrobenius.Hom.ext eA.hom_inv_id eC.hom_inv_id
        · exact KnowledgeableFrobenius.Hom.ext eA.inv_hom_id eC.inv_hom_id }

end CategoryTheory
