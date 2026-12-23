import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Bracket

/-!
# Moving brackets and central functors

## Main definitions

* `bracketHom X D J`: moving the brackets of a relative tensor product of three factors respects the
  central functor given by a central functor `J` to the third factor.
-/

universe w u v v' v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D D' : CentralCat.{w, u} k ι E} {i j l : ι}

section

variable {P Q : (leftProduct X D D').hom i j} {p q : P ⟶ Q}
  {w : Cells ((leftProduct X D D').hom i j)} {w₁ : Cells ((relativeProduct X D).hom i j)}
  {w₂ : Cells ((relativeProduct D D').hom i j)} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)} {z : Cells (D'.toGrayCat.hom i j)}

theorem IsPairWord.bracket (h : IsPairWord (X := secondProduct X D) (D := D') p q w w₁ z)
    (h₁ : IsPairWord (X := X) (D := D) (PairHom.fst p) (PairHom.fst q) w₁ x y)
    (h₂ : IsPairWord (X := D) (D := D') (hom₂₃ p) (hom₂₃ q) w₂ y z) :
    IsPairWord (X := X) (D := firstProduct D D') (assocHom p) (assocHom q)
      (mapFun (assocTwoFun X D D' i j) w) x w₂ := by
  obtain ⟨u, rfl, hu⟩ := h
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨-, -, a, -, -, rfl, -⟩ := h₁
  obtain ⟨b, rfl, -⟩ := h₂
  have hv : IsPair (X := X) (D := firstProduct D D') (p := assocHom p) (q := assocHom q) _
    (cell a) (cell b) := ⟨a, b, rfl, rfl, rfl⟩
  refine ⟨_, (mapFun_cell _ _).trans ?_, hv⟩
  exact congrArg cell (assocMap_of_pair hu h₁' hv h₂')

end

section

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] (X D) (J : D'.toGrayCat.CentralFunctor B)

theorem endMap_bracket (i : ι) (s : B) :
    ((bracket X D D').endMap i).obj ((productFn (secondProduct X D) J i).obj s) =
      (productFn X (D := firstProduct D D') (productCentral D J) i).obj s := rfl

/-- The isomorphisms of central functors. -/
noncomputable def bracketIso (i : ι) (s : B) :
    ((bracket X D D').endMap i).obj ((productFn (secondProduct X D) J i).obj s) ≅
      (productFn X (D := firstProduct D D') (productCentral D J) i).obj s :=
  eqToIso (endMap_bracket X D J i s)

theorem word_bracketIso (i : ι) (s : B) :
    IsPairWord (X := X) (D := firstProduct D D')
      (((bracket X D D').endMap i).obj ((productFn (secondProduct X D) J i).obj s))
      ((productFn X (D := firstProduct D D') (productCentral D J) i).obj s)
      (cell (bracketIso X D J i s).hom) 1 1 :=
  (IsPairWord.one (endMap_bracket X D J i s)).congr
    (cell_eqToHom (endMap_bracket X D J i s)).symm rfl rfl

theorem bracketIso_natural (i : ι) {s s' : B} (a : s ⟶ s') :
    mapFun ((bracket X D D').fn i i) (cell ((productFn (secondProduct X D) J i).map a)) *
        cell (bracketIso X D J i s').hom =
      cell (bracketIso X D J i s).hom *
        cell ((productFn X (D := firstProduct D D') (productCentral D J) i).map a) := by
  refine (((word_productMap (secondProduct X D) J i a).bracket (.one rfl)
    (word_productMap D J i a)).comp (word_bracketIso X D J i s')).eq
      ((word_bracketIso X D J i s).comp (word_productMap X (D := firstProduct D D')
        (productCentral D J) i a)) rfl ((mul_one _).trans (one_mul _).symm)

theorem bracketIso_unit (i : ι) :
    mapFun ((bracket X D D').fn i i) (cell (productUnit (secondProduct X D) J i).hom) *
        cell (bracketIso X D J i (tensorUnit B)).hom =
      cell (productUnit X (D := firstProduct D D') (productCentral D J) i).hom :=
  (((word_productUnit (secondProduct X D) J i).bracket (.one rfl) (word_productUnit D J i)).comp
    (word_bracketIso X D J i _)).eq (word_productUnit X (D := firstProduct D D')
      (productCentral D J) i) (mul_one _) (mul_one _)

theorem bracketIso_mul (i : ι) (s s' : B) :
    mapFun ((bracket X D D').fn i i) (cell (productMul (secondProduct X D) J i s s').hom) *
        cell (bracketIso X D J i (tensorObj s s')).hom =
      right (((bracket X D D').endMap i).obj ((productFn (secondProduct X D) J i).obj s'))
          (cell (bracketIso X D J i s).hom) *
        left ((productFn X (D := firstProduct D D') (productCentral D J) i).obj s)
          (cell (bracketIso X D J i s').hom) *
          cell (productMul X (D := firstProduct D D') (productCentral D J) i s s').hom := by
  refine (((word_productMul (secondProduct X D) J i s s').bracket
    (.one (Bicategory.Strict.id_comp _)) (word_productMul D J i s s')).comp
    (word_bracketIso X D J i _)).eq ((((word_bracketIso X D J i s).whiskerRight _).comp
      ((word_bracketIso X D J i s').whiskerLeft _)).comp (word_productMul X (D := firstProduct D D')
      (productCentral D J) i s s')) ?_ ?_
  · simp only [map_one, mul_one]
  · simp only [map_one, one_mul, mul_one]
    rfl

theorem hom₂₃_actRight (P : (leftProduct X D D').hom i j) (z : D'.toGrayCat.EndUnit i) :
    hom₂₃ (((leftProduct X D D').actRight P).obj (secondHom (secondProduct X D) z)) =
      ((relativeProduct D D').actRight (obj₂₃ P)).obj (secondHom D z) :=
  (congrArg (PairHom.snd (X := X) (D := firstProduct D D')) (CategoryTheory.Functor.congr_obj
    ((bracket X D D').actRight_comp_fn P) _)).trans
      (snd_actRight (X := X) (D := firstProduct D D') (assocObj i j P) (secondHom D z))

theorem hom₂₃_actLeft (P : (leftProduct X D D').hom i j) (z : D'.toGrayCat.EndUnit j) :
    hom₂₃ (((leftProduct X D D').actLeft P).obj (secondHom (secondProduct X D) z)) =
      ((relativeProduct D D').actLeft (obj₂₃ P)).obj (secondHom D z) :=
  (congrArg (PairHom.snd (X := X) (D := firstProduct D D')) (CategoryTheory.Functor.congr_obj
    ((bracket X D D').actLeft_comp_fn P) _)).trans
      (snd_actLeft (X := X) (D := firstProduct D D') (assocObj i j P) (secondHom D z))

theorem bracketIso_half (s : B) (P : (leftProduct X D D').hom i j) :
    mapFun ((bracket X D D').fn i j) (cell (productHalf (secondProduct X D) J s P).hom) *
        Cells.tensorLeft (rightProduct X D D') ((bracket X D D').obj i j P)
          (cell (bracketIso X D J j s).hom) =
      Cells.tensorRight (rightProduct X D D') ((bracket X D D').obj i j P)
          (cell (bracketIso X D J i s).hom) *
        cell (productHalf X (D := firstProduct D D') (productCentral D J) s
          ((bracket X D D').obj i j P)).hom := by
  refine ((((word_productHalf (secondProduct X D) J s P).bracket
    (.one ((fst_actRight (X := secondProduct X D) (D := D') P _).trans
      (fst_actLeft (X := secondProduct X D) (D := D') P _).symm))
    ((word_productHalf D J s (obj₂₃ P)).cast (hom₂₃_actRight X D P _).symm
      (hom₂₃_actLeft X D P _).symm)).cast
        (CategoryTheory.Functor.congr_obj ((bracket X D D').actRight_comp_fn P) _)
        (CategoryTheory.Functor.congr_obj ((bracket X D D').actLeft_comp_fn P) _)).comp
          ((word_bracketIso X D J j s).actLeft ((bracket X D D').obj i j P))).eq
      (((word_bracketIso X D J i s).actRight ((bracket X D D').obj i j P)).comp
        (word_productHalf X (D := firstProduct D D') (productCentral D J) s
          ((bracket X D D').obj i j P))) ?_ ?_
  · simp only [map_one]
  · simp only [map_one, one_mul, mul_one]
    rfl

/-- **Moving the brackets** respects the central functors from the third factor. -/
noncomputable def bracketHom :
    (⟨leftProduct X D D', productCentral (secondProduct X D) J⟩ : CentralCat.{w, u} k ι B) ⟶
      ⟨rightProduct X D D', productCentral X (D := firstProduct D D') (productCentral D J)⟩ :=
  centralHom (bracket X D D') (bracketIso X D J) (fun i _ _ a => bracketIso_natural X D J i a)
    (bracketIso_unit X D J) (bracketIso_mul X D J) fun s _ _ P => bracketIso_half X D J s P

end

end FurtherProofs.RelativeProduct
