/-
The two sides of a relation between linear Gray categories with central functors.
-/
import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Central

/-!
# The sides of a relation that respects central functors

## Main definitions

* `Related.cat A`: the linear Gray category of pairs, with its central functor.
* `Related.fstHom A`, `Related.sndHom A`: its morphisms to the two sides.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells PairPredicates GrayRelation

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {i j : ι}

/-- Pairs of isomorphisms do not depend on the names of their ends. -/
theorem PairPredicates.two_eqToIso {X Y : LinearGrayCat.{w, u} k ι} (P : PairPredicates X Y)
    {x x' : X.hom i j} {y y' : Y.hom i j} {f f' f₁ f₁' : x ⟶ x'} {g g' g₁ g₁' : y ⟶ y'}
    (hf : f = f₁) {e : f₁ ≅ f₁'} (hf' : f₁' = f') (hg : g = g₁) {e' : g₁ ≅ g₁'} (hg' : g₁' = g')
    (h : P.two e.hom e'.hom) : P.two (eqToIso hf ≪≫ e ≪≫ eqToIso hf').hom
      (eqToIso hg ≪≫ e' ≪≫ eqToIso hg').hom := by
  subst hf hf' hg hg'
  simpa using h

namespace Related

variable (A : Related.{w, u} k ι E)

/-- The linear Gray category of pairs, with its central functor. -/
abbrev cat : CentralCat.{w, u} k ι E := ⟨A.rel.gray, A.core.toCentralFunctor⟩

/-- The first members of the values of the central functor. -/
def fstIso (i : ι) (e : E) : (A.rel.fstFunctor.endMap i).obj ((A.cat.central.fn i).obj e) ≅
    (A.left.central.fn i).obj e :=
  Iso.refl ((A.left.central.fn i).obj e)

/-- The element of an identity. -/
theorem cell_fstIso (i : ι) (e : E) : Cells.cell (A.fstIso i e).hom = 1 := Cells.cell_id _

/-- The morphism to the first side. -/
def fstHom : A.cat ⟶ A.left :=
  centralHom (X := A.cat) A.rel.fstFunctor A.fstIso
    (fun i e e' a => by
      rw [cell_fstIso, cell_fstIso, mul_one, one_mul]
      rfl)
    (fun i => by
      rw [cell_fstIso, mul_one]
      rfl)
    (fun i e e' => by
      rw [cell_fstIso, cell_fstIso, cell_fstIso, mul_one, map_one, map_one, one_mul, one_mul]
      rfl)
    (fun e i j a => by
      rw [cell_fstIso, cell_fstIso, map_one, map_one, mul_one, one_mul]
      exact A.half_fst e a)

/-- The second members of the values of the central functor. -/
def sndIso (i : ι) (e : E) : (A.rel.sndFunctor.endMap i).obj ((A.cat.central.fn i).obj e) ≅
    (A.right.central.fn i).obj e :=
  Iso.refl ((A.right.central.fn i).obj e)

/-- The element of an identity. -/
theorem cell_sndIso (i : ι) (e : E) : Cells.cell (A.sndIso i e).hom = 1 := Cells.cell_id _

/-- The second members of the half-braidings. -/
theorem half_snd (e : E) (a : A.rel.gray.hom i j) :
    mapFun (A.rel.sndFunctor.fn i j) (Cells.cell (A.half e a).hom) =
      Cells.cell (A.right.central.halfBraiding e (Obj.snd a)).hom := by
  have h : Hom.snd ((A.rel.gray.actRight a).obj (A.value i e)) =
      (A.right.toGrayCat.actRight (Obj.snd a)).obj ((A.right.central.fn i).obj e) :=
    CategoryTheory.Functor.congr_obj (A.rel.sndFunctor.actRight_comp_fn a) (A.value i e)
  have h' : Hom.snd ((A.rel.gray.actLeft a).obj (A.value j e)) =
      (A.right.toGrayCat.actLeft (Obj.snd a)).obj ((A.right.central.fn j).obj e) :=
    CategoryTheory.Functor.congr_obj (A.rel.sndFunctor.actLeft_comp_fn a) (A.value j e)
  exact (congrArg Cells.cell (second_eq (A.rel.P.two_eqToIso (actRight_fst a (A.value i e))
    (actLeft_fst a (A.value j e)).symm h h'.symm (A.two_half e a)))).trans
      (cell_eqToIso_trans (B := A.right.toGrayCat.hom i j) _ _ _)

/-- The morphism to the second side. -/
noncomputable def sndHom : A.cat ⟶ A.right :=
  centralHom (X := A.cat) A.rel.sndFunctor A.sndIso
    (fun i e e' a => by
      rw [cell_sndIso, cell_sndIso, mul_one, one_mul]
      exact congrArg Cells.cell (second_eq (A.two_fn i a)))
    (fun i => by
      rw [cell_sndIso, mul_one]
      exact congrArg Cells.cell (second_eq (A.two_unit i)))
    (fun i e e' => by
      rw [cell_sndIso, cell_sndIso, cell_sndIso, mul_one, map_one, map_one, one_mul, one_mul]
      exact congrArg Cells.cell (second_eq (A.two_mul i e e')))
    (fun e i j a => by
      rw [cell_sndIso, cell_sndIso, map_one, map_one, mul_one, one_mul]
      exact A.half_snd e a)

end Related

end FurtherProofs.MultifusionClassification
