/-
The Drinfeld centre of a non-degenerate braided fusion category as the Deligne product of the
category and its reverse.
-/
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare

/-!
# The double of a non-degenerate braided fusion category

* `FurtherNotions.CircleModels.exists_isDeligneProduct_of_drinfeldCenter`: a braided category that is
  equivalent to the Drinfeld centre of a braided fusion category `C` with trivial Müger centre is
  the Deligne product of `C` and `C` with the reversed braiding, as a braided category.
-/

universe w v u u'

namespace FurtherNotions.CircleModels

open CategoryTheory MonoidalCategory TensorCat TensorCat.DrinfeldCenter

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [IsFusion k C]
  {B : Type u'} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A braided category that is equivalent to the Drinfeld centre of a braided fusion category with
trivial Müger centre is the Deligne product of that category and its reverse, as a braided
category. -/
theorem exists_isDeligneProduct_of_drinfeldCenter (hM : HasTrivialMugerCenter C)
    (h : IsBraidedEquivalent k (DrinfeldCenter C) B) :
    ∃ (T : C × RevBraided C ⥤ B) (_ : T.Monoidal), IsDeligneProduct k T ∧ IsProdBraided T := by
  let G : RevBraided C ⥤ DrinfeldCenter C := ofReverseBraided C
  let _ : G.Braided := (ofReverseBraidedBundle C).2
  let T : C × RevBraided C ⥤ DrinfeldCenter C := (ofBraided C).prod G ⋙ tensor (DrinfeldCenter C)
  have hT : IsDeligneProduct k T :=
    isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter hM
  exact exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k hT
    (isProdBraided_prod_comp_tensor (ofBraided C) G centralize_ofBraided_ofReverseBraided)
    (IsBraidedEquivalent.refl k C) (IsBraidedEquivalent.refl k (RevBraided C)) h

end FurtherNotions.CircleModels
