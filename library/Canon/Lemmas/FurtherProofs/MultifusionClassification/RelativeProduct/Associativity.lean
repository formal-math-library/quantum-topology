import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.PairFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.BracketCentral

/-!
# Associativity of relative tensor products

## Main definitions

* `secondAssoc X D D'`: the associativity of relative tensor products of linear Gray categories over
  a braided category.

## Main results

* `cell_secondAssoc_map`: it is natural in equivariant 2-functors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι ι' : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {X D : CentralCat.{w, u} k ι E} {Y C : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}

namespace EquivariantFun

variable (X D i j) in
/-- The identity, with the balance of the two actions. -/
noncomputable def balance :
    EquivariantFun (𝟭 E) (firstProduct X D) (secondProduct X D) i j i j :=
  ofHom (overIdentity (balanceHom X D)) i j

theorem word_balance (P : (relativeProduct X D).hom i j) (e : E) :
    IsTensorWord (act (firstProduct X D) P e) (act (secondProduct X D) P e)
      (cell ((balance X D i j).iso P e).hom) e 1 1 :=
  ((RelativeProduct.word_balance X D i e).actRight P).congr
    (value_eq (overIdentity (balanceHom X D)) P e).symm (map_one _) (map_one _)

variable (F₁ : EquivariantFun t X Y i j i' j') (F₂ : EquivariantFun t D C i j i' j')

theorem commutes_balance : (first F₁ F₂).Commutes (balance Y C i' j') (balance X D i j)
    (second F₁ F₂) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso P e := by
    refine (congrArg₂ (· * ·) (congrArg (· * _) (mapFun_id _)) (actMap_refl _ _ _)).trans
      ((mul_one _).trans ?_)
    refine ((word_firstIso F₁ F₂ P e).comp_tensor (word_balance (pairObj F₁ F₂ P) (t.obj e))).eq
      (((word_balance P e).mapTwo F₁ F₂).comp (word_secondIso F₁ F₂ P e)) ?_ ?_
    · rw [map_one, map_one, one_mul, mul_one, mul_one]
      exact ((congrArg (fun f => left f (cell (F₁.iso (Pair.fst P) e).hom)) ((congrArg
        (F₁.fn.map _ _).obj (fst_act_second P e)).trans (F₁.fn.map_id _))).trans
          (left_id_cell _)).symm
    · rw [map_one, map_one, one_mul, mul_one]
      exact ((congrArg (· * _) ((congrArg (fun f => right f (cell (F₂.iso (Pair.snd P) e).inv))
        ((congrArg (F₂.fn.map _ _).obj (snd_act_first P e)).trans (F₂.fn.map_id _))).trans
          (right_id_cell _))).trans (cell_inv_hom _)).symm

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem cell_ofHom_id_iso (x : X.toGrayCat.hom i j) (e : E) :
    cell ((ofHom (overIdentity (𝟙 X)) i j).iso x e).hom = 1 :=
  (value_eq (overIdentity (𝟙 X)) x e).trans ((congrArg _ (cell_compatIso_id X i e)).trans
    (map_one _))

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E'] in
theorem commutes_identity : F₁.Commutes (ofHom (overIdentity (𝟙 Y)) i' j')
    (ofHom (overIdentity (𝟙 X)) i j) F₁ (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    rw [cell_ofHom_id_iso, cell_ofHom_id_iso, map_one, one_mul, mul_one]
    exact (congrArg₂ (· * ·) (mapFun_id _) (actMap_refl _ _ _)).trans (mul_one _)

end EquivariantFun

section

variable (X D : CentralCat.{w, u} k ι E) (D' : CentralCat.{w, u} k ι E)

/-- **The associativity of relative tensor products**, with the central functors of the second
factors. -/
noncomputable def secondAssoc :
    secondProduct (secondProduct X D) D' ⟶ secondProduct X (secondProduct D D') :=
  bracketHom X D D'.central ≫ productHom (X := X) (D := firstProduct D D') (Y := X)
    (D' := secondProduct D D') (J := productCentral D D'.central)
      (J' := productCentral D D'.central) (overIdentity (𝟙 X)) (overIdentity (balanceHom D D'))
        (𝟙 (secondProduct D D')) rfl

end

section

variable {D' : CentralCat.{w, u} k ι E} {C' : CentralCat.{w, u} k ι' E'}
  (F₁ : EquivariantFun t X Y i j i' j') (F₂ : EquivariantFun t D C i j i' j')
  (F₃ : EquivariantFun t D' C' i j i' j')

/-- The associativity is natural in equivariant 2-functors. -/
theorem cell_secondAssoc_map {P Q : (leftProduct X D D').hom i j} {p q : P ⟶ Q} (u : p ⟶ q) :
    GrayCategories.cell ((((secondAssoc Y C C').functor.fn i' j').map _ _).map
        (((pairFun (EquivariantFun.second F₁ F₂) F₃).map P Q).map u)) =
      GrayCategories.cell (((pairFun F₁ (EquivariantFun.second F₂ F₃)).map _ _).map
        ((((secondAssoc X D D').functor.fn i j).map P Q).map u)) :=
  (GrayCategories.cell_map_congr (pairFun (EquivariantFun.ofHom (overIdentity (𝟙 Y)) i' j')
    (EquivariantFun.balance C C' i' j')) (cell_assocMap_map (EquivariantFun.isSecond_second F₁ F₂)
      (EquivariantFun.isFirst_first F₂ F₃) u)).trans
        (cell_map_map (EquivariantFun.commutes_identity F₁)
          (EquivariantFun.commutes_balance F₂ F₃) (assocMap u))

end

end FurtherProofs.RelativeProduct
