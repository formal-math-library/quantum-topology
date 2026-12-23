import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityMaps

/-!
# Associativity of relative tensor products and restrictions

## Main definitions

* `reindexSecond c X D`: the relative tensor product of restrictions as a restriction.

## Main results

* `secondAssoc_reindex`: it respects the associativity.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open HigherFusion.CentralCat (reindexHom)
open MultifusionClassification (restricted)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι κ : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  (c : κ → ι) (X D D' : CentralCat.{w, u} k ι E) {i j : κ}

/-- The product of restrictions as a restriction, with the central functors of the second
factors. -/
noncomputable def reindexSecond :
    secondProduct (X.reindex c) (D.reindex c) ⟶ (secondProduct X D).reindex c :=
  (carries_ofReindex c (X := X) (D := D) D.central).toHom

theorem cell_compatIso_reindexSecond (i : κ) (e : E) :
    cell (compatIso (reindexSecond c X D) i e).hom = 1 :=
  (carries_ofReindex c (X := X) (D := D) D.central).cell_compatIso i e

theorem commutes_reindexSecond (i j : κ) :
    (EquivariantFun.ofHom (overIdentity (reindexSecond c X D)) i j).Commutes
      (EquivariantFun.ofReindex c (secondProduct X D) i j)
      (EquivariantFun.second (EquivariantFun.ofReindex c X i j) (EquivariantFun.ofReindex c D i j))
      (EquivariantFun.id (secondProduct X D) (c i) (c j)) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso P e := by
    have h₁ : cell ((EquivariantFun.ofHom (overIdentity (reindexSecond c X D)) i j).iso P e).hom =
        1 := (value_eq (overIdentity (reindexSecond c X D)) P e).trans
      ((congrArg _ (cell_compatIso_reindexSecond c X D i e)).trans (map_one _))
    have h₂ : cell (EquivariantFun.secondIso (EquivariantFun.ofReindex c X i j)
        (EquivariantFun.ofReindex c D i j) P e).hom = 1 :=
      (EquivariantFun.word_secondIso _ _ P e).eq (.one (PairHom.eq_of
        (EquivariantFun.fst_map_act_second _ _ P e) ((snd_act_second (X := X.reindex c)
          (D := D.reindex c) P e).trans (snd_act_second (X := X) (D := D) (pairObj
            (EquivariantFun.ofReindex c X i j) (EquivariantFun.ofReindex c D i j) P) e).symm))) rfl
            (EquivariantFun.cell_ofReindex_iso _ _)
    have h₃ := EquivariantFun.cell_ofReindex_iso (X := secondProduct X D) (c := c)
      ((reindexSecond c X D).functor.obj i j P) e
    have h₄ := EquivariantFun.cell_id_iso (secondProduct X D) (i := c i) (j := c j)
      (pairObj (EquivariantFun.ofReindex c X i j) (EquivariantFun.ofReindex c D i j) P) e
    exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) ((congrArg _ h₁).trans (map_one _)) h₃)
      (EquivariantFun.actMap_refl _ _ _)).trans ((mul_one (1 * 1)).trans
        (congrArg₂ (· * ·) ((congrArg _ h₂).trans (map_one _)) h₄).symm)

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem commutes_id_ofReindex (i j : κ) :
    (EquivariantFun.ofHom (overIdentity (𝟙 (X.reindex c))) i j).Commutes
      (EquivariantFun.ofReindex c X i j) (EquivariantFun.ofReindex c X i j)
      (EquivariantFun.id X (c i) (c j)) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    have h₁ := EquivariantFun.cell_ofHom_id_iso (X := X.reindex c) x e
    have h₂ := EquivariantFun.cell_ofReindex_iso (X := X) (c := c) (i := i) (j := j) x e
    have h₃ := EquivariantFun.cell_id_iso X (i := c i) (j := c j) x e
    exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) ((congrArg _ h₁).trans (map_one _)) h₂)
      (EquivariantFun.actMap_refl _ _ _)).trans ((mul_one (1 * 1)).trans
        (congrArg₂ (· * ·) ((congrArg _ h₂).trans (map_one _)) h₃).symm)

theorem cell_map_reindexSecond {P Q : (leftProduct (X.reindex c) (D.reindex c)
      (D'.reindex c)).hom i j} {p q : P ⟶ Q} (u : p ⟶ q) :
    GrayCategories.cell ((((reindexSecond c (secondProduct X D) D').functor.fn i j).map _ _).map
      ((((mapSecond (reindexSecond c X D) (𝟙 (D'.reindex c))).functor.fn i j).map P Q).map u)) =
        GrayCategories.cell (((pairFun (EquivariantFun.second (EquivariantFun.ofReindex c X i j)
          (EquivariantFun.ofReindex c D i j)) (EquivariantFun.ofReindex c D' i j)).map P Q).map
            u) :=
  (cell_map_map (commutes_reindexSecond c X D i j) (commutes_id_ofReindex c D' i j) u).trans
    (cell_map_id _)

theorem cell_map_reindexSecond' {P Q : (relativeProduct (X.reindex c)
      (secondProduct (D.reindex c) (D'.reindex c))).hom i j} {p q : P ⟶ Q} (u : p ⟶ q) :
    GrayCategories.cell ((((reindexSecond c X (secondProduct D D')).functor.fn i j).map _ _).map
      ((((mapSecond (𝟙 (X.reindex c)) (reindexSecond c D D')).functor.fn i j).map P Q).map u)) =
        GrayCategories.cell (((pairFun (EquivariantFun.ofReindex c X i j)
          (EquivariantFun.second (EquivariantFun.ofReindex c D i j)
            (EquivariantFun.ofReindex c D' i j))).map P Q).map u) :=
  (cell_map_map (commutes_id_ofReindex c X i j) (commutes_reindexSecond c D D' i j) u).trans
    (cell_map_id _)

omit [IsAlgClosed k] in
theorem functor_comp_eq_comp {A B C B' C' F : LinearGrayCat.{w, u} k κ} {Φ : A ⟶ B} {Ψ : B ⟶ C}
    {Θ : C ⟶ F} {Φ' : A ⟶ B'} {Ψ' : B' ⟶ C'} {Θ' : C' ⟶ F}
    (h : ∀ {i j : κ} {P Q : A.hom i j} {p q : P ⟶ Q} (u : p ⟶ q),
      GrayCategories.cell (((Θ.fn i j).map _ _).map (((Ψ.fn i j).map _ _).map
        (((Φ.fn i j).map P Q).map u))) =
      GrayCategories.cell (((Θ'.fn i j).map _ _).map (((Ψ'.fn i j).map _ _).map
        (((Φ'.fn i j).map P Q).map u)))) :
    (Φ ≫ Ψ) ≫ Θ = Φ' ≫ Ψ' ≫ Θ' :=
  GrayCategories.functor_ext fun u => h u

theorem functor_secondAssoc_reindex :
    ((mapSecond (reindexSecond c X D) (𝟙 (D'.reindex c))).functor ≫
        (reindexSecond c (secondProduct X D) D').functor) ≫
          (LinearGrayCat.reindexFunctor c).map (secondAssoc X D D').functor =
      (secondAssoc (X.reindex c) (D.reindex c) (D'.reindex c)).functor ≫
        (mapSecond (𝟙 (X.reindex c)) (reindexSecond c D D')).functor ≫
          (reindexSecond c X (secondProduct D D')).functor :=
  functor_comp_eq_comp fun {i j P Q _ _} u => by
    have h₁ := GrayCategories.cell_map_congr ((secondAssoc X D D').functor.fn (c i) (c j))
      (cell_map_reindexSecond c X D D' u)
    have h₂ := cell_secondAssoc_map (EquivariantFun.ofReindex c X i j)
      (EquivariantFun.ofReindex c D i j) (EquivariantFun.ofReindex c D' i j) u
    have h₃ := cell_map_reindexSecond' c X D D' ((((secondAssoc (X.reindex c) (D.reindex c)
      (D'.reindex c)).functor.fn i j).map P Q).map u)
    have h := h₁.trans (h₂.trans h₃.symm)
    exact h

theorem cell_compatIso_mapSecond_reindexSecond (i : κ) (e : E) :
    cell (compatIso (mapSecond (reindexSecond c X D) (𝟙 (D'.reindex c))) i e).hom = 1 :=
  (liesOver_productHom (X := secondProduct (X.reindex c) (D.reindex c)) (D := D'.reindex c)
    (Y := (secondProduct X D).reindex c) (D' := D'.reindex c)
    (overIdentity (reindexSecond c X D)) (overIdentity (𝟙 (D'.reindex c)))
    (𝟙 (D'.reindex c)) rfl i e).eq (IsPairWord.one rfl) rfl (cell_compatIso_id (D'.reindex c) i e)

theorem cell_compatIso_mapSecond_id_reindexSecond (i : κ) (e : E) :
    cell (compatIso (mapSecond (𝟙 (X.reindex c)) (reindexSecond c D D')) i e).hom = 1 :=
  (liesOver_productHom (X := X.reindex c) (D := secondProduct (D.reindex c) (D'.reindex c))
    (Y := X.reindex c) (D' := (secondProduct D D').reindex c)
    (overIdentity (𝟙 (X.reindex c))) (overIdentity (reindexSecond c D D'))
    (reindexSecond c D D') rfl i e).eq (IsPairWord.one rfl) rfl
      (cell_compatIso_reindexSecond c D D' i e)

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem comp_eq_comp_of_functor_of_one {A B C B' C' F : CentralCat.{w, u} k κ E} {Φ : A ⟶ B}
    {Ψ : B ⟶ C} {Θ : C ⟶ F} {Φ' : A ⟶ B'} {Ψ' : B' ⟶ C'} {Θ' : C' ⟶ F}
    (h : (Φ.functor ≫ Ψ.functor) ≫ Θ.functor = Φ'.functor ≫ Ψ'.functor ≫ Θ'.functor)
    (hΦ : ∀ i e, cell (compatIso Φ i e).hom = 1) (hΨ : ∀ i e, cell (compatIso Ψ i e).hom = 1)
    (hΘ : ∀ i e, cell (compatIso Θ i e).hom = 1) (hΦ' : ∀ i e, cell (compatIso Φ' i e).hom = 1)
    (hΨ' : ∀ i e, cell (compatIso Ψ' i e).hom = 1) (hΘ' : ∀ i e, cell (compatIso Θ' i e).hom = 1) :
    Φ ≫ Ψ ≫ Θ = Φ' ≫ Ψ' ≫ Θ' :=
  centralHom_ext h fun i e =>
    (cell_compatIso_comp_eq_one (hΦ i e) (cell_compatIso_comp_eq_one (hΨ i e) (hΘ i e))).trans
      (cell_compatIso_comp_eq_one (hΦ' i e)
        (cell_compatIso_comp_eq_one (hΨ' i e) (hΘ' i e))).symm

theorem secondAssoc_reindex :
    mapSecond (reindexSecond c X D) (𝟙 (D'.reindex c)) ≫ reindexSecond c (secondProduct X D) D' ≫
        reindexHom c (secondAssoc X D D') =
      secondAssoc (X.reindex c) (D.reindex c) (D'.reindex c) ≫
        mapSecond (𝟙 (X.reindex c)) (reindexSecond c D D') ≫
          reindexSecond c X (secondProduct D D') :=
  comp_eq_comp_of_functor_of_one (functor_secondAssoc_reindex c X D D')
    (cell_compatIso_mapSecond_reindexSecond c X D D') (cell_compatIso_reindexSecond c _ D')
    (fun i => cell_compatIso_secondAssoc (X := X) (D := D) (D' := D') (c i))
    cell_compatIso_secondAssoc
    (cell_compatIso_mapSecond_id_reindexSecond c X D D') (cell_compatIso_reindexSecond c X _)

end FurtherProofs.RelativeProduct
