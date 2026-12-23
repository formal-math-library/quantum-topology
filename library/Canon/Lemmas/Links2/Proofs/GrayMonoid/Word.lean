import Canon.Lemmas.Bicategory.Semistrict.Word.Fold
import Canon.Published2.GrayMonoid.NudgedTensor

/-!
# Words of 1-morphisms and the tensor products of a semistrict monoidal 2-category

The words from a list `a` to a list `c` of objects of a semistrict monoidal 2-category, with the
cells between them, form a category that is equivalent to the category of 1-morphisms from the
product of `a` to the product of `c`.  Under these equivalences tensoring words and cells with a
list is the left or the right tensor product of `CategoryTheory.Bicategory.SemistrictMonoidal` by
the product of the list, the source of a slide is the nudged tensor product
`Published2.GrayMonoid.nudgedTensor`, and a slide is the interchange 2-isomorphism.

## Main results

* `Published2.Links.GrayMonoid.evalFunctor`, an equivalence of categories
* `Published2.Links.GrayMonoid.tensLFunctor_comp_eval`,
  `Published2.Links.GrayMonoid.tensRFunctor_comp_eval`
* `Published2.Links.GrayMonoid.eval_slideSource`, `Published2.Links.GrayMonoid.slideIso_eq`
-/

noncomputable section

universe w v u

open CategoryTheory Bicategory SemistrictMonoidal

namespace Published2.Links.GrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : SemistrictMonoidal B)

/-- The words from `a` to `c`, with the cells between them as morphisms. -/
abbrev Words (a c : List B) : Type (max u v) :=
  InducedCategory (M.tensorList a ⟶ M.tensorList c) (Word.eval (M := M) (x := a) (z := c))

/-- The functor that sends a word to its 1-morphism and a cell to its 2-morphism. -/
abbrev evalFunctor (a c : List B) : Words M a c ⥤ (M.tensorList a ⟶ M.tensorList c) :=
  inducedFunctor (Word.eval (M := M) (x := a) (z := c))

/-- Every 1-morphism between products of lists is the 1-morphism of a word. -/
theorem eval_surjective (a c : List B) :
    Function.Surjective (Word.eval : M.Word a c → (M.tensorList a ⟶ M.tensorList c)) := fun f =>
  ⟨(Word.letter f).cast (List.append_nil a) (List.append_nil c),
    eq_of_heq ((Word.eval_cast _ _ _).trans (Word.eval_letter f))⟩

/-- Words and cells are the 1-morphisms and the 2-morphisms between products of lists, up to
equivalence of categories. -/
instance isEquivalence_evalFunctor (a c : List B) : (evalFunctor M a c).IsEquivalence where
  essSurj := ⟨fun f => by
    obtain ⟨p, rfl⟩ := eval_surjective M a c f
    exact ⟨p, ⟨Iso.refl _⟩⟩⟩

/-- Words and cells tensored with a list on the left, as a functor. -/
def tensLFunctor (l b d : List B) : Words M b d ⥤ Words M (l ++ b) (l ++ d) where
  obj q := Word.tensL l q
  map α := InducedCategory.homMk (Word.Cell.tensL l α.hom)
  map_id q := InducedCategory.hom_ext <| eq_of_heq <| (Word.Cell.tensL_heq l _).trans <|
    (heq_of_eq (CategoryTheory.Functor.map_id _ _)).trans <|
      id_cell_heq (M.tensorList_append l b).symm (M.tensorList_append l d).symm
        (Word.eval_tensL_heq l q).symm
  map_comp _ _ := InducedCategory.hom_ext <| eq_of_heq <| (Word.Cell.tensL_heq l _).trans <|
    (heq_of_eq (Functor.map_comp _ _ _)).trans <| comp_cell_heq (M.tensorList_append l b).symm
      (M.tensorList_append l d).symm (Word.eval_tensL_heq l _).symm (Word.eval_tensL_heq l _).symm
      (Word.eval_tensL_heq l _).symm (Word.Cell.tensL_heq l _).symm (Word.Cell.tensL_heq l _).symm

/-- Words and cells tensored with a list on the right, as a functor. -/
def tensRFunctor (a c r : List B) : Words M a c ⥤ Words M (a ++ r) (c ++ r) where
  obj p := Word.tensR p r
  map α := InducedCategory.homMk (Word.Cell.tensR α.hom r)
  map_id p := InducedCategory.hom_ext <| eq_of_heq <| (Word.Cell.tensR_heq _ r).trans <|
    (heq_of_eq (CategoryTheory.Functor.map_id _ _)).trans <|
      id_cell_heq (M.tensorList_append a r).symm (M.tensorList_append c r).symm
        (Word.eval_tensR_heq p r).symm
  map_comp _ _ := InducedCategory.hom_ext <| eq_of_heq <| (Word.Cell.tensR_heq _ r).trans <|
    (heq_of_eq (Functor.map_comp _ _ _)).trans <| comp_cell_heq (M.tensorList_append a r).symm
      (M.tensorList_append c r).symm (Word.eval_tensR_heq _ r).symm (Word.eval_tensR_heq _ r).symm
      (Word.eval_tensR_heq _ r).symm (Word.Cell.tensR_heq _ r).symm (Word.Cell.tensR_heq _ r).symm

/-- Tensoring words and cells with a list on the left, `Word.tensL` and `Word.Cell.tensL`, is the
left tensor product `SemistrictMonoidal.tensorLeft` by the product of the list, on 1-morphisms and
on 2-morphisms. -/
theorem tensLFunctor_comp_eval (l b d : List B) :
    tensLFunctor M l b d ⋙ evalFunctor M (l ++ b) (l ++ d) =
      evalFunctor M b d ⋙ M.tensorLeft (M.tensorList l) ⋙
        homCast (M.tensorList_append l b).symm (M.tensorList_append l d).symm :=
  CategoryTheory.Functor.ext
    (fun q => eq_of_heq ((Word.eval_tensL_heq l q).trans (homCast_obj _ _ _).symm))
    fun _ _ α => eq_of_heq ((Word.Cell.tensL_heq l α.hom).trans
      ((homCast_map _ _ _).symm.trans (eqToHom_conj_cell_heq _ _ _).symm))

/-- Tensoring words and cells with a list on the right, `Word.tensR` and `Word.Cell.tensR`, is the
right tensor product `SemistrictMonoidal.tensorRight` by the product of the list, on 1-morphisms and
on 2-morphisms. -/
theorem tensRFunctor_comp_eval (a c r : List B) :
    tensRFunctor M a c r ⋙ evalFunctor M (a ++ r) (c ++ r) =
      evalFunctor M a c ⋙ M.tensorRight (M.tensorList r) ⋙
        homCast (M.tensorList_append a r).symm (M.tensorList_append c r).symm :=
  CategoryTheory.Functor.ext
    (fun p => eq_of_heq ((Word.eval_tensR_heq p r).trans (homCast_obj _ _ _).symm))
    fun _ _ α => eq_of_heq ((Word.Cell.tensR_heq α.hom r).trans
      ((homCast_map _ _ _).symm.trans (eqToHom_conj_cell_heq _ _ _).symm))

variable {M}

/-- The 1-morphism of the word `Word.slideSource p q` is the nudged tensor product
`Published2.GrayMonoid.nudgedTensor` of the 1-morphisms of the two words. -/
theorem eval_slideSource {a b c d : List B} (p : M.Word a c) (q : M.Word b d) :
    (Word.slideSource p q).eval =
      (homCast (M.tensorList_append a b).symm (M.tensorList_append c d).symm).obj
        ((Published2.GrayMonoid.nudgedTensor M _ _ _ _).obj (p.eval, q.eval)) :=
  eq_of_heq ((Word.eval_slideSource_heq p q).trans (homCast_obj _ _ _).symm)

/-- The slide `Word.slideIso` of two words is the interchange 2-isomorphism
`SemistrictMonoidal.interchange` of their 1-morphisms. -/
theorem slideIso_eq {a b c d : List B} (p : M.Word a c) (q : M.Word b d) :
    Word.slideIso p q = eqToIso (eval_slideSource p q) ≪≫
      (homCast (M.tensorList_append a b).symm (M.tensorList_append c d).symm).mapIso
        (M.interchange p.eval q.eval) ≪≫
      eqToIso (eq_of_heq ((Word.eval_slideTarget_heq p q).trans (homCast_obj _ _ _).symm)).symm :=
  rfl

end Published2.Links.GrayMonoid
