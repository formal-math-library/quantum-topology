import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Balance
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Swap

/-!
# The exchange of the factors and central functors

## Main definitions

* `swapCentral D J`: the exchange of the factors of a relative tensor product respects the central
  functor given by a central functor `J` to one factor.
-/

universe w u v v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι}

section

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] (D) (J : X.toGrayCat.CentralFunctor B)

theorem endMap_swap (i : ι) (s : B) :
    ((swap X D).endMap i).obj ((productFn D J i).obj s) = (firstFn D J i).obj s := rfl

/-- The isomorphisms of central functors. -/
noncomputable def swapValue (i : ι) (s : B) :
    ((swap X D).endMap i).obj ((productFn D J i).obj s) ≅ (firstFn D J i).obj s :=
  eqToIso (endMap_swap D J i s)

theorem word_swapValue (i : ι) (s : B) :
    IsPairWord (((swap X D).endMap i).obj ((productFn D J i).obj s)) ((firstFn D J i).obj s)
      (cell (swapValue D J i s).hom) 1 1 :=
  (IsPairWord.one (endMap_swap D J i s)).congr (cell_eqToHom (endMap_swap D J i s)).symm rfl rfl

theorem swapValue_natural (i : ι) {s s' : B} (a : s ⟶ s') :
    mapFun ((swap X D).fn i i) (cell ((productFn D J i).map a)) * cell (swapValue D J i s').hom =
      cell (swapValue D J i s).hom * cell ((firstFn D J i).map a) :=
  ((word_productMap D J i a).swap.comp (word_swapValue D J i s')).eq
    ((word_swapValue D J i s).comp (word_firstMap D J i a)) ((mul_one _).trans (one_mul _).symm) rfl

theorem swapValue_unit (i : ι) :
    mapFun ((swap X D).fn i i) (cell (productUnit D J i).hom) *
        cell (swapValue D J i (tensorUnit B)).hom = cell (firstUnit D J i).hom :=
  ((word_productUnit D J i).swap.comp (word_swapValue D J i _)).eq (word_firstUnit D J i)
    (mul_one _) (mul_one _)

theorem swapValue_mul (i : ι) (s s' : B) :
    mapFun ((swap X D).fn i i) (cell (productMul D J i s s').hom) *
        cell (swapValue D J i (tensorObj s s')).hom =
      right (((swap X D).endMap i).obj ((productFn D J i).obj s')) (cell (swapValue D J i s).hom) *
        left ((firstFn D J i).obj s) (cell (swapValue D J i s').hom) *
          cell (firstMul D J i s s').hom := by
  refine ((word_productMul D J i s s').swap.comp (word_swapValue D J i _)).eq
    ((((word_swapValue D J i s).whiskerRight _).comp ((word_swapValue D J i s').whiskerLeft _)).comp
      (word_firstMul D J i s s')) ?_ ?_
  · simp only [map_one, one_mul, mul_one]
  · simp only [map_one, mul_one]

theorem swapValue_half (s : B) (P : (relativeProduct D X).hom i j) :
    mapFun ((swap X D).fn i j) (cell (productHalf D J s P).hom) *
        Cells.tensorLeft (relativeProduct X D) ((swap X D).obj i j P)
          (cell (swapValue D J j s).hom) =
      Cells.tensorRight (relativeProduct X D) ((swap X D).obj i j P)
          (cell (swapValue D J i s).hom) *
        cell (firstHalfBraiding D J s ((swap X D).obj i j P)).hom := by
  refine (((word_productHalf D J s P).swap.cast
      (CategoryTheory.Functor.congr_obj ((swap X D).actRight_comp_fn P) _)
      (CategoryTheory.Functor.congr_obj ((swap X D).actLeft_comp_fn P) _)).comp
        ((word_swapValue D J j s).actLeft ((swap X D).obj i j P))).eq
      (((word_swapValue D J i s).actRight ((swap X D).obj i j P)).comp
        (word_firstHalf D J s ((swap X D).obj i j P))) ?_ ?_
  · simp only [map_one, one_mul, mul_one]
    rfl
  · simp only [map_one, mul_one]

/-- **The exchange of the factors** respects the central functors of a factor. -/
noncomputable def swapCentral :
    (⟨relativeProduct D X, productCentral D J⟩ : CentralCat.{w, u} k ι B) ⟶
      ⟨relativeProduct X D, firstCentral D J⟩ :=
  centralHom (swap X D) (swapValue D J) (fun i _ _ a => swapValue_natural D J i a)
    (swapValue_unit D J) (swapValue_mul D J) fun s _ _ P => swapValue_half D J s P

end

end FurtherProofs.RelativeProduct
