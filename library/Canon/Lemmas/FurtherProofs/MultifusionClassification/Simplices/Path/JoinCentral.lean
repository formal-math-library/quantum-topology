/-
Morphisms to the squares between points respect central functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.CentralFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Equivalences
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Join

/-!
# Morphisms to squares

A morphism of linear Gray categories with central functors to the squares between points is given by
its two sides.

## Main results

* `exists_join`: two morphisms that agree after tensoring with the points are the two sides of a
  morphism to squares.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj
open GrayCategories (functor_ext)

variable {k : Type w} [Field k] {κ ι : Type} {g : κ → ι}

/-- A strict functor to a part of a linear Gray category. -/
def toWhole {C : LinearGrayCat.{w, u} k κ} {D : LinearGrayCat.{w, u} k ι} (Φ : C ⟶ D.reindex g) :
    LinearGrayCat.Functor C D g where
  obj := Φ.obj
  fn := Φ.fn
  obj_unit := Φ.obj_unit
  obj_tensor := Φ.obj_tensor
  fn_left := Φ.fn_left
  fn_right := Φ.fn_right
  fn_interchange := Φ.fn_interchange

/-- A strict functor whose values lie in a part of a linear Gray category. -/
def toPart {C : LinearGrayCat.{w, u} k κ} {D : LinearGrayCat.{w, u} k ι}
    (Φ : LinearGrayCat.Functor C D g) : C ⟶ D.reindex g where
  obj := Φ.obj
  fn := Φ.fn
  obj_unit := Φ.obj_unit
  obj_tensor := Φ.obj_tensor
  fn_left := Φ.fn_left
  fn_right := Φ.fn_right
  fn_interchange := Φ.fn_interchange

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{w, u} k κ E}
  {D : CentralCat.{w, u} k ι E} {t : ι} {p : ∀ i, D.toGrayCat.hom i t}
  (hp : ∀ i (x y : D.toGrayCat.hom t t), ((D.toGrayCat.left (l := t) (p i)).map x y).IsEquivalence)

/-- Two morphisms that agree after tensoring with the points are the two sides of a morphism to
squares. -/
theorem exists_join (A : X ⟶ D.reindex g) (B : X ⟶ D.reindex fun _ => t)
    (h : JoinedFunctors p (toWhole A.functor) (toWhole B.functor))
    (h' : ∀ i e, tensorRight D.toGrayCat (p (g i)) (Cells.cell (compatIso A i e).hom) *
      Cells.cell (D.central.halfBraiding e (p (g i))).hom =
        tensorLeft D.toGrayCat (p (g i)) (Cells.cell (compatIso B i e).hom)) :
    ∃ S : X ⟶ (pathCat D p).reindex g, S ≫ CentralCat.reindexHom g (pathCatFst D p) = A ∧
      S ≫ CentralCat.reindexHom g (pathCatSnd D p hp) = B := by
  obtain ⟨S, hS, hA⟩ := exists_lift (Y := (pathCat D p).reindex g) (Z := D.reindex g)
    (CentralCat.reindexHom g (pathCatFst D p))
    (fun i j x y => isEquivalence_fstFun (hp (g i)) x y) A (toPart (joinFunctor h)) rfl
  refine ⟨S, hA, centralHom_ext ?_ fun i e => ?_⟩
  · rw [show (S ≫ CentralCat.reindexHom g (pathCatSnd D p hp)).functor =
      S.functor ≫ (CentralCat.reindexHom g (pathCatSnd D p hp)).functor from rfl, hS]
    exact functor_ext fun α => congrArg GrayCategories.cell (Hom.second_eq hp (matches_join h α))
  · have h₁ : Cells.cell (compatIso (CentralCat.reindexHom g (pathCatFst D p)) i e).hom = 1 :=
      cell_compatIso_fst p (g i) e
    have h₂ : Cells.cell (compatIso (CentralCat.reindexHom g (pathCatSnd D p hp)) i e).hom = 1 :=
      cell_compatIso_snd hp (g i) e
    have hA := congrArg (fun f => Cells.cell (compatIso f i e).hom) hA
    rw [cell_compatIso_comp, h₁, mul_one] at hA
    have hs : Hom.snd ((S.functor.endMap i).obj ((X.central.fn i).obj e)) =
        (B.functor.endMap i).obj ((X.central.fn i).obj e) := by
      rw [hS]
      exact snd_castEnd _ _
    have hi : Cells.cell (Hom.iso ((S.functor.endMap i).obj ((X.central.fn i).obj e))).hom = 1 := by
      rw [hS]
      exact (Hom.cell_iso_castEnd _ _).trans (cell_iso_joinHom h _)
    have hB := cell_eqToIso_trans hs (compatIso B i e) rfl
    have hm : Hom.Matches ((S.functor.endMap i).obj ((X.central.fn i).obj e))
        (central p (g i) D.central e) (compatIso S i e).hom
        (eqToIso hs ≪≫ compatIso B i e ≪≫ eqToIso rfl).hom := by
      refine Hom.matches_unit_iff.2 ((congrArg₂ (· * ·) (congrArg
        (tensorRight D.toGrayCat (p (g i))) hA) (central_iso D.central e)).trans
          ((h' i e).trans ?_))
      exact ((congrArg₂ (· * ·) hi (congrArg (tensorLeft D.toGrayCat (p (g i))) hB)).trans
        (one_mul _)).symm
    rw [cell_compatIso_comp, h₂, mul_one]
    exact (congrArg Cells.cell (Hom.second_eq hp hm)).trans hB

end FurtherProofs.MultifusionClassification
