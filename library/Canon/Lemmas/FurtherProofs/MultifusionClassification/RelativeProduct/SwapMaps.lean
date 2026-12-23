import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityReindex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.DenseProducts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.LegMaps
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.SwapCentral
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.SwapInvolution

/-!
# The exchange of the factors of a relative tensor product is natural

## Main definitions

* `secondSwap X D`: the exchange of the factors, with the central functors of the second factors.

## Main results

* `mapSecond_comp_secondSwap`: it is natural in the two factors.
* `secondSwap_reindex`: it is compatible with restrictions of the set of objects.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open HigherFusion.CentralCat (reindexHom)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι κ : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  (X D : CentralCat.{w, u} k ι E) {Y C : CentralCat.{w, u} k ι E}

/-- **The exchange of the factors**, with the central functors of the second factors. -/
noncomputable def secondSwap : secondProduct D X ⟶ secondProduct X D :=
  swapCentral D X.central ≫ balanceHom X D

theorem isDenseEmbedding_secondSwap :
    MultifusionClassification.IsDenseEmbedding (secondSwap X D).functor :=
  (isDenseEmbedding_swap X D).comp (MultifusionClassification.isDenseEmbedding_id _)

theorem cell_compatIso_secondSwap (i : ι) (e : E) :
    cell (compatIso (secondSwap X D) i e).hom = cell (balance X D i e) :=
  (cell_compatIso_comp (swapCentral D X.central) (balanceHom X D) i e).trans
    ((congrArg (· * _) ((mapFun_id _).trans (cell_eqToHom (endMap_swap D X.central i e)))).trans
      (one_mul _))

omit [IsAlgClosed k] in
/-- Squares of functors of linear Gray categories commute if they commute on 2-morphisms. -/
theorem functor_comp_ext {A B B' Z : LinearGrayCat.{w, u} k ι} {Φ : A ⟶ B} {Ψ : B ⟶ Z}
    {Φ' : A ⟶ B'} {Ψ' : B' ⟶ Z} (h : ∀ {i j : ι} {P Q : A.hom i j} {p q : P ⟶ Q} (u : p ⟶ q),
      GrayCategories.cell (((Ψ.fn i j).map _ _).map (((Φ.fn i j).map P Q).map u)) =
        GrayCategories.cell (((Ψ'.fn i j).map _ _).map (((Φ'.fn i j).map P Q).map u))) :
    Φ ≫ Ψ = Φ' ≫ Ψ' := GrayCategories.functor_ext fun u => h u

theorem cell_swap_map {ι' : Type} {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E']
    [MonoidalCategory E'] [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
    {X D : CentralCat.{w, u} k ι E} {Y C : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}
    (F : EquivariantFun t X Y i j i' j') (G : EquivariantFun t D C i j i' j')
    {P Q : (relativeProduct D X).hom i j} {p q : P ⟶ Q} (u : p ⟶ q) :
    GrayCategories.cell ((((swap Y C).fn i' j').map _ _).map (((pairFun G F).map P Q).map u)) =
      GrayCategories.cell (((pairFun F G).map _ _).map ((((swap X D).fn i j).map P Q).map u)) :=
  congrArg GrayCategories.cell (swapMap_map F G u)

section

variable {X D} (Φ : X ⟶ Y) (Ψ : D ⟶ C)

theorem functor_mapSecond_comp_swap :
    (mapSecond Ψ Φ).functor ≫ swap Y C = swap X D ≫ (mapSecond Φ Ψ).functor :=
  functor_comp_ext fun {i j _ _ _ _} u => cell_swap_map
    (EquivariantFun.ofHom (overIdentity Φ) i j) (EquivariantFun.ofHom (overIdentity Ψ) i j) u

/-- The exchange of the factors is natural. -/
theorem mapSecond_comp_secondSwap :
    mapSecond Ψ Φ ≫ secondSwap Y C = secondSwap X D ≫ mapSecond Φ Ψ := by
  refine comp_ext (functor_mapSecond_comp_swap Φ Ψ) (cell_compatIso_secondSwap Y C) fun i e => ?_
  have h₁ := (liesOver_productHom (overIdentity Ψ) (overIdentity Φ) Φ rfl i e).swap.comp_tensor
    (word_balance Y C i e)
  have h₂ := (word_map_balance (overIdentity Φ) (overIdentity Ψ) i e).comp
    (liesOver_productHom (overIdentity Φ) (overIdentity Ψ) Ψ rfl i e)
  have h₃ : PairHom.snd (((mapProduct (overIdentity Φ) (overIdentity Ψ)).endMap i).obj
      (firstValue X D i e)) = 𝟙 (C.toGrayCat.unit i) :=
    (snd_castEnd _ _).trans ((under (overIdentity Ψ)).endMap_id i)
  rw [cell_compatIso_secondSwap]
  refine h₁.eq (h₂.cast ?_ rfl) ?_ ?_
  · exact PairHom.eq_of ((fst_castEnd _ _).trans
        (snd_endMap (overIdentity Ψ) (overIdentity Φ) _).symm)
      (h₃.trans (fst_endMap (overIdentity Ψ) (overIdentity Φ) _).symm)
  · rw [map_one]
    rfl
  · rw [map_one]
    exact (one_mul _).trans (cell_inv_hom (compatIso Ψ i e)).symm

end

theorem functor_reindexSecond_comp_swap (c : κ → ι) :
    (reindexSecond c D X).functor ≫ (LinearGrayCat.reindexFunctor c).map (swap X D) =
      swap (X.reindex c) (D.reindex c) ≫ (reindexSecond c X D).functor :=
  functor_comp_ext fun {i j _ _ _ _} u => cell_swap_map (EquivariantFun.ofReindex c X i j)
    (EquivariantFun.ofReindex c D i j) u

theorem map_balance_reindex (c : κ → ι) (i : κ) (e : E) :
    mapFun ((reindexSecond c X D).functor.fn i i)
        (cell (balance (X.reindex c) (D.reindex c) i e)) = cell (balance X D (c i) e) := by
  refine ((word_balance (X.reindex c) (D.reindex c) i e).mapTwo (EquivariantFun.ofReindex c X i i)
    (EquivariantFun.ofReindex c D i i)).eq (word_balance X D (c i) e) ?_ ?_
  · exact (congrArg₂ (· * ·) (map_one _) ((congrArg _ (EquivariantFun.cell_ofReindex_iso _ _)).trans
      (map_one _))).trans (mul_one 1)
  · have h := (one_mul _).symm.trans ((congrArg (· * _)
      (EquivariantFun.cell_ofReindex_iso _ _)).symm.trans
        (cell_hom_inv ((EquivariantFun.ofReindex c D i i).iso (D.toGrayCat.unit (c i)) e)))
    exact (congrArg₂ (· * ·) ((congrArg _ h).trans (map_one _)) (map_one _)).trans (mul_one 1)

/-- The exchange of the factors is compatible with restrictions of the set of objects. -/
theorem secondSwap_reindex (c : κ → ι) :
    reindexSecond c D X ≫ reindexHom c (secondSwap X D) =
      secondSwap (X.reindex c) (D.reindex c) ≫ reindexSecond c X D := by
  refine comp_ext (functor_reindexSecond_comp_swap X D c)
    (fun i e => cell_compatIso_secondSwap X D (c i) e) fun i e => ?_
  rw [cell_compatIso_reindexSecond, cell_compatIso_reindexSecond, cell_compatIso_secondSwap,
    map_one]
  exact (one_mul _).trans ((map_balance_reindex X D c i e).symm.trans (mul_one _).symm)

end FurtherProofs.RelativeProduct
