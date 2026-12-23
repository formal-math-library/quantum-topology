/-
Strict 2-functors between relative tensor products.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.MapHom
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.TwoCategories
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors

/-!
# 2-functors of relative tensor products

Two equivariant 2-functors give a strict 2-functor between the 2-categories of relative tensor
products, `mapTwoFun`.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (TwoCatCore)

section

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι} {O P Q R : Pair X D i j} {p q r : PairHom P Q}

theorem PureTensor.toHom_whiskerLeft (o : PairHom O P) (a : PureTensor p q) :
    (homCore X D i j).left o (show p ⟶ q from a.toHom) = (whiskerLeft o a).toHom :=
  ((moves_ofHom a).whiskerLeft o).toHom_eq.symm

theorem PureTensor.toHom_whiskerRight (a : PureTensor p q) (o : PairHom Q R) :
    (homCore X D i j).right (show p ⟶ q from a.toHom) o = (whiskerRight a o).toHom :=
  ((moves_ofHom a).whiskerRight o).toHom_eq.symm

theorem PureTensor.Moves.toHom_heq {P Q P' Q' : Pair X D i j} {p q : PairHom P Q}
    {p' q' : PairHom P' Q'} {a : PureTensor p q} {a' : PureTensor p' q'} (h : a.Moves a')
    (hP : P = P') (hQ : Q = Q') (hp : p ≍ p') (hq : q ≍ q') : a.toHom ≍ a'.toHom := by
  subst hP hQ
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  exact heq_of_eq h.toHom_eq

end

variable {k : Type w} [Field k] [IsAlgClosed k] {ι ι' : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}
  (F : EquivariantFun t X Y i j i' j') (G : EquivariantFun t D D' i j i' j')
  {O P Q R : Pair X D i j} {p q r : PairHom P Q}

/-- The functor on a category of 1-morphisms. -/
noncomputable def mapFunctor (P Q : Pair X D i j) :
    PairHom P Q ⥤ PairHom (P.map F G) (Q.map F G) where
  obj p := p.map F G
  map α := TwoHom.map F G α
  map_id p := (TwoHom.map_toHom F G _).trans (by
    refine (PureTensor.moves_map_ofPair F G _ _).toHom_eq.symm.trans ?_
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl)
  map_comp α β := (TwoHom.map_toHom F G _).trans
    ((PureTensor.moves_map_comp F G _ _).toHom_eq.symm.trans (toHom_comp _ _))

theorem mapFunctor_additive (P Q : Pair X D i j) : (mapFunctor F G P Q).Additive :=
  ⟨TwoHom.map_add F G _ _⟩

theorem mapFunctor_linear (P Q : Pair X D i j) : (mapFunctor F G P Q).Linear k :=
  ⟨fun _ _ => TwoHom.map_smul F G _ _⟩

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E'] in
theorem PairHom.map_id (P : Pair X D i j) : (PairHom.id P).map F G = PairHom.id (P.map F G) := by
  simp only [PairHom.map, PairHom.id, F.fn.map_id, G.fn.map_id]

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E'] in
theorem PairHom.map_comp (p : PairHom P Q) (q : PairHom Q R) :
    (p.comp q).map F G = (p.map F G).comp (q.map F G) := by
  simp only [PairHom.map, PairHom.comp, F.fn.map_comp, G.fn.map_comp]

/-- The map of objects. -/
def onObj (P : (homCore X D i j).toTwoCat) : (homCore Y D' i' j').toTwoCat := Pair.map F G P

/-- The strict 2-functor. -/
noncomputable def mapTwoFun :
    LinearTwoFun (homCore X D i j).toTwoCat (homCore Y D' i' j').toTwoCat (onObj F G) :=
  GrayCategories.mkTwoFun (B := (homCore X D i j).toTwoCat) (C := (homCore Y D' i' j').toTwoCat)
    (onObj F G) (fun P Q => mapFunctor F G P Q)
    (fun P Q => ⟨mapFunctor_additive F G P Q, mapFunctor_linear F G P Q⟩)
    (PairHom.map_id F G) (PairHom.map_comp F G)
    (fun o _ _ θ => (heq_of_eq (TwoHom.map_toHom F G _)).trans
      (((PureTensor.moves_map_whiskerLeft F G o (PureTensor.ofHom θ)).toHom_heq rfl rfl
        (heq_of_eq (PairHom.map_comp F G _ _).symm)
        (heq_of_eq (PairHom.map_comp F G _ _).symm)).symm.trans
          (heq_of_eq (PureTensor.toHom_whiskerLeft _ _).symm)))
    (fun η o => (heq_of_eq (TwoHom.map_toHom F G _)).trans
      (((PureTensor.moves_map_whiskerRight F G (PureTensor.ofHom η) o).toHom_heq rfl rfl
        (heq_of_eq (PairHom.map_comp F G _ _).symm)
        (heq_of_eq (PairHom.map_comp F G _ _).symm)).symm.trans
          (heq_of_eq (PureTensor.toHom_whiskerRight _ _).symm)))

end FurtherProofs.RelativeProduct
