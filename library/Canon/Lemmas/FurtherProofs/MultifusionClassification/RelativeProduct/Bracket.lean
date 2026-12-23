import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.BracketMaps

/-!
# Moving brackets is a strict functor of linear Gray categories

## Main definitions

* `bracket X D D'`: the strict functor that moves the brackets of a relative tensor product of three
  factors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D D' : CentralCat.{w, u} k ι E} {i j l : ι}

section

variable {B : Type*} [Category* B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]

theorem word_productHalf_inv (J : D.toGrayCat.CentralFunctor B) (s : B)
    (P : (relativeProduct X D).hom i j) :
    IsPairWord (((relativeProduct X D).actLeft P).obj ((productFn X J j).obj s))
      (((relativeProduct X D).actRight P).obj ((productFn X J i).obj s))
      (cell (productHalf X J s P).inv) 1 (cell (J.halfBraiding s (Pair.snd P)).inv) :=
  (IsPairWord.inv (a := Iso.refl (𝟙 (Pair.fst P))) (b := J.halfBraiding s (Pair.snd P))
    (fst_actRight P _) (fst_actLeft P _) (snd_actRight P _) (snd_actLeft P _)
    ((word_productHalf X J s P).congr rfl (cell_id _).symm rfl)).congr rfl (cell_id _) rfl

end

theorem word_passLeft_second (e : E) (P : (relativeProduct X D).hom i j)
    (Q : (relativeProduct X D).hom j l) :
    IsPairWord ((((relativeProduct X D).left P).map Q Q).obj (act (secondProduct X D) Q e))
      (act (secondProduct X D) ((relativeProduct X D).tensor P Q) e)
      (cell (passLeft (secondProduct X D) e P Q).hom) 1
      (cell (passLeft D e (Pair.snd P) (Pair.snd Q)).hom) :=
  (((word_productHalf_inv D.central e P).tensorRight Q).cast
    ((secondProduct X D).toGrayCat.act_middle P Q _)
      ((secondProduct X D).toGrayCat.actRight_tensor P Q _).symm).congr
    (cell_passLeft (secondProduct X D) e P Q).symm (map_one _)
      (cell_passLeft D e (Pair.snd P) (Pair.snd Q)).symm

theorem word_passLeft_first_inv (e : E) (P : (relativeProduct X D).hom i j)
    (Q : (relativeProduct X D).hom j l) :
    IsPairWord (act (firstProduct X D) ((relativeProduct X D).tensor P Q) e)
      ((((relativeProduct X D).left P).map Q Q).obj (act (firstProduct X D) Q e))
      (cell (passLeft (firstProduct X D) e P Q).inv)
      (cell (passLeft X e (Pair.fst P) (Pair.fst Q)).inv) 1 :=
  (((word_firstHalf D X.central e P).tensorRight Q).cast
    ((firstProduct X D).toGrayCat.actRight_tensor P Q _).symm
      ((firstProduct X D).toGrayCat.act_middle P Q _)).congr
    (cell_passLeft_inv (firstProduct X D) e P Q).symm
      (cell_passLeft_inv X e (Pair.fst P) (Pair.fst Q)).symm (map_one _)

namespace EquivariantFun

theorem isSecond_tensorLeft (P : (relativeProduct X D).hom i j) (l : ι) :
    (tensorLeft (secondProduct X D) P l).IsSecond (tensorLeft X (Pair.fst P) l)
      (tensorLeft D (Pair.snd P) l) := ⟨rfl, .rfl, fun Q e => word_passLeft_second e P Q⟩

theorem isFirst_tensorLeft (P : (relativeProduct X D).hom i j) (l : ι) :
    (tensorLeft (firstProduct X D) P l).IsFirst (tensorLeft X (Pair.fst P) l)
      (tensorLeft D (Pair.snd P) l) := ⟨rfl, .rfl, fun Q e => word_passLeft_first_inv e P Q⟩

theorem isSecond_tensorRight (i : ι) (Q : (relativeProduct X D).hom j l) :
    (tensorRight (secondProduct X D) i Q).IsSecond (tensorRight X i (Pair.fst Q))
      (tensorRight D i (Pair.snd Q)) :=
  ⟨rfl, .rfl, fun P e => (IsPairWord.one (act_tensor (secondProduct X D) P Q e).symm).congr
    (cell_tensorRight_iso (secondProduct X D) P Q e).symm rfl
      (cell_tensorRight_iso D (Pair.snd P) (Pair.snd Q) e).symm⟩

theorem isFirst_tensorRight (i : ι) (Q : (relativeProduct X D).hom j l) :
    (tensorRight (firstProduct X D) i Q).IsFirst (tensorRight X i (Pair.fst Q))
      (tensorRight D i (Pair.snd Q)) :=
  ⟨rfl, .rfl, fun P e => (IsPairWord.one (act_tensor (firstProduct X D) P Q e)).congr
    (cell_tensorRight_iso_inv (firstProduct X D) P Q e).symm
      (cell_tensorRight_iso_inv X (Pair.fst P) (Pair.fst Q) e).symm rfl⟩

end EquivariantFun

variable (X D D') in
/-- The strict functor that moves the brackets of a product of three factors. -/
noncomputable def bracket : LinearGrayCat.Functor (leftProduct X D D') (rightProduct X D D') where
  obj := assocObj
  fn := assocTwoFun X D D'
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left {_ _ l} P _ _ := GrayCategories.heq_functor rfl rfl fun α => cell_assocMap_map
    (EquivariantFun.isSecond_tensorLeft (Pair.fst P) l)
      (EquivariantFun.isFirst_tensorLeft (obj₂₃ P) l) α
  fn_right {i _ _} Q _ _ := GrayCategories.heq_functor rfl rfl fun α => cell_assocMap_map
    (EquivariantFun.isSecond_tensorRight i (Pair.fst Q))
      (EquivariantFun.isFirst_tensorRight i (obj₂₃ Q)) α
  fn_interchange p q := heq_of_eq (assocMap_of_pair (isPair_interchange p q)
    (isPair_interchange (X := X) (D := D) (PairHom.fst p) (PairHom.fst q)).word
    (isPair_interchange (X := X) (D := firstProduct D D') (assocHom p) (assocHom q))
    (isPair_interchange (X := D) (D := D') (hom₂₃ p) (hom₂₃ q)).word)

end FurtherProofs.RelativeProduct
