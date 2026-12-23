import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictUnit
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.CentralFunctor

/-!
# Endomorphisms of the units of a relative tensor product

The pairs of endomorphisms of the units of both factors are the endomorphisms of the unit of a
relative tensor product.  They form a braided functor of two variables.

* `endPairs X D i`: the functor.
* `isProdBraided_endPairs`: it is braided.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open scoped MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i : ι}

/-- A pair of endomorphisms of the units of the factors as an endomorphism of the unit of the
product. -/
def endPair (f : X.toGrayCat.EndUnit i) (g : D.toGrayCat.EndUnit i) :
    (relativeProduct X D).EndUnit i :=
  PairHom.mk (P := Pair.unit X D i) (Q := Pair.unit X D i) f g

theorem endPair_comp (f f' : X.toGrayCat.EndUnit i) (g g' : D.toGrayCat.EndUnit i) :
    endPair f g ≫ endPair f' g' = endPair (f ≫ f') (g ≫ g') := rfl

section

variable {f f' : X.toGrayCat.EndUnit i} {g g' : D.toGrayCat.EndUnit i}

/-- A pair of 2-morphisms between endomorphisms of the units of the factors. -/
noncomputable def endPairMap (a : f ⟶ f') (b : g ⟶ g') : endPair f g ⟶ endPair f' g' :=
  (PureTensor.ofPair (P := Pair.unit X D i) (Q := Pair.unit X D i) (p := endPair f g)
    (q := endPair f' g') a b).toHom

theorem isPair_endPairMap (a : f ⟶ f') (b : g ⟶ g') :
    IsPair (endPairMap a b) (cell a) (cell b) := ⟨a, b, rfl, rfl, rfl⟩

end

variable (X D i) in
/-- Pairs of endomorphisms of the units of the factors, as a functor. -/
noncomputable def endPairs :
    X.toGrayCat.EndUnit i × D.toGrayCat.EndUnit i ⥤ (relativeProduct X D).EndUnit i where
  obj z := endPair z.1 z.2
  map a := endPairMap a.1 a.2
  map_id _ := rfl
  map_comp {_ _ _} a b := (isPair_endPairMap (a ≫ b).1 (a ≫ b).2).eq
    (((isPair_endPairMap a.1 a.2).comp (isPair_endPairMap b.1 b.2)).congr
      (cell_comp _ _).symm (cell_comp _ _).symm)

theorem word_endPairs {z z' : X.toGrayCat.EndUnit i × D.toGrayCat.EndUnit i} (a : z ⟶ z') :
    IsPairWord (i := i) (j := i) (endPair z.1 z.2) (endPair z'.1 z'.2)
      (cell ((endPairs X D i).map a)) (cell a.1) (cell a.2) :=
  (isPair_endPairMap a.1 a.2).word

theorem isStrictTensor_endPairs : IsStrictTensor (endPairs X D i) where
  unit := rfl
  mul x y := endPair_comp x.1 y.1 x.2 y.2
  whiskerRight {z z'} a t := ((word_endPairs (a ▷ t)).cast (endPair_comp z.1 t.1 z.2 t.2).symm
    (endPair_comp z'.1 t.1 z'.2 t.2).symm).eq ((word_endPairs a).whiskerRight (endPair t.1 t.2))
      (right_cell _ _).symm (right_cell _ _).symm
  whiskerLeft t {z z'} a := ((word_endPairs (t ◁ a)).cast (endPair_comp t.1 z.1 t.2 z.2).symm
    (endPair_comp t.1 z'.1 t.2 z'.2).symm).eq ((word_endPairs a).whiskerLeft (endPair t.1 t.2))
      (left_cell _ _).symm (left_cell _ _).symm
  associator x y z := (word_endPairs (α_ x y z).hom).eq
    (IsPairWord.one (congrArg₂ endPair (Bicategory.Strict.assoc x.1 y.1 z.1)
      (Bicategory.Strict.assoc x.2 y.2 z.2))) (cell_associator_hom _ _ _)
        (cell_associator_hom _ _ _)
  leftUnitor x := (word_endPairs (λ_ x).hom).eq (IsPairWord.one
    (congrArg₂ endPair (Bicategory.Strict.id_comp x.1) (Bicategory.Strict.id_comp x.2)))
      (cell_leftUnitor_hom _) (cell_leftUnitor_hom _)
  rightUnitor x := (word_endPairs (ρ_ x).hom).eq (IsPairWord.one
    (congrArg₂ endPair (Bicategory.Strict.comp_id x.1) (Bicategory.Strict.comp_id x.2)))
      (cell_rightUnitor_hom _) (cell_rightUnitor_hom _)

noncomputable instance : (endPairs X D i).Monoidal :=
  isStrictTensor_endPairs.coreMonoidal.toMonoidal

theorem isProdBraided_endPairs : IsProdBraided (endPairs X D i) :=
  isStrictTensor_endPairs.isProdBraided fun x x' y y' =>
    (word_endPairs (Prod.mkHom (β_ x x').hom (β_ y y').hom)).eq
      (IsPairWord.braiding (endPair x y) (endPair x' y')) (Cells.cell_braiding _ _ _)
        (Cells.cell_braiding _ _ _)

instance : Fact (IsProdBraided (endPairs X D i)) := ⟨isProdBraided_endPairs⟩

section

variable {j : ι} {P Q : Pair X D i j} {p q : PairHom P Q}

theorem toHom_ofPair_add_left (a a' : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) :
    (PureTensor.ofPair (a + a') b).toHom =
      (PureTensor.ofPair a b).toHom + (PureTensor.ofPair a' b).toHom := by
  change ((a + a') ≫ _) ≫ _ = (show p.fst ⟶ _ from (a ≫ _) ≫ _) + (a' ≫ _) ≫ _
  rw [Preadditive.add_comp, Preadditive.add_comp]
  rfl

theorem toHom_ofPair_smul_left (r : k) (a : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) :
    (PureTensor.ofPair (r • a) b).toHom = r • (PureTensor.ofPair a b).toHom := by
  change ((r • a) ≫ _) ≫ _ = r • (show p.fst ⟶ _ from (a ≫ _) ≫ _)
  rw [Linear.smul_comp, Linear.smul_comp]
  rfl

end

instance : (fstFunctor (endPairs X D i)).Additive := ⟨toHom_ofPair_add_left _ _ _⟩

instance : (fstFunctor (endPairs X D i)).Linear k := ⟨fun _ _ => toHom_ofPair_smul_left _ _ _⟩

instance : (sndFunctor (endPairs X D i)).Additive := inferInstanceAs (secondEnd X D i).Additive

instance : (sndFunctor (endPairs X D i)).Linear k := inferInstanceAs ((secondEnd X D i).Linear k)

end FurtherProofs.RelativeProduct
