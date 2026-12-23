import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.FirstFactor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Functoriality

/-!
# Restrictions of relative tensor products

The restriction of a relative tensor product along a map of sets of objects is isomorphic to the
relative tensor product of the restrictions.

## Main definitions

* `reindexProduct c X D`: the isomorphism, of the functors `ofReindex c X D` and `toReindex c X D`.

## Main results

* `reindexProduct_id`, `reindexProduct_comp`: it is the identity for an identity, and compatible
  with composition.
* `firstFactor_comp_reindexProduct`: it respects the functors `x ↦ (x, 1)`.
* `mapProduct_comp_reindexProduct`: it is natural.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (restricted)

variable {k : Type w} [Field k] {ι κ : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (c : κ → ι) (X : CentralCat.{w, u} k ι E)

namespace EquivariantFun

/-- The 2-categories of a restriction in those of the linear Gray category. -/
def ofReindex (i j : κ) : EquivariantFun (𝟭 E) (X.reindex c) X i j (c i) (c j) where
  obj := (EquivariantFun.id X (c i) (c j)).obj
  fn := (EquivariantFun.id X (c i) (c j)).fn
  iso := (EquivariantFun.id X (c i) (c j)).iso
  natural := (EquivariantFun.id X (c i) (c j)).natural
  unit := (EquivariantFun.id X (c i) (c j)).unit
  tensor := (EquivariantFun.id X (c i) (c j)).tensor
  passage := (EquivariantFun.id X (c i) (c j)).passage

/-- The 2-categories of a linear Gray category as those of a restriction. -/
def toReindex (i j : κ) : EquivariantFun (𝟭 E) X (X.reindex c) (c i) (c j) i j where
  obj := (EquivariantFun.id X (c i) (c j)).obj
  fn := (EquivariantFun.id X (c i) (c j)).fn
  iso := (EquivariantFun.id X (c i) (c j)).iso
  natural := (EquivariantFun.id X (c i) (c j)).natural
  unit := (EquivariantFun.id X (c i) (c j)).unit
  tensor := (EquivariantFun.id X (c i) (c j)).tensor
  passage := (EquivariantFun.id X (c i) (c j)).passage

variable {X c} {i j l : κ}

theorem cell_ofReindex_iso (x : (X.reindex c).toGrayCat.hom i j) (e : E) :
    cell ((ofReindex c X i j).iso x e).hom = 1 := cell_id_iso X x e

theorem cell_toReindex_iso (x : X.toGrayCat.hom (c i) (c j)) (e : E) :
    cell ((toReindex c X i j).iso x e).hom = 1 := cell_id_iso X x e

theorem commutes_ofReindex_left (a : (X.reindex c).toGrayCat.hom i j) (l : κ) :
    (tensorLeft (X.reindex c) a l).Commutes (ofReindex c X i l) (ofReindex c X j l)
      (tensorLeft X a (c l)) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    rw [cell_ofReindex_iso, cell_ofReindex_iso, map_one, one_mul, mul_one]
    exact (congrArg (_ * ·) (actMap_refl X _ _)).trans ((mul_one _).trans (mapFun_id _))

theorem commutes_ofReindex_right (i : κ) (b : (X.reindex c).toGrayCat.hom j l) :
    (tensorRight (X.reindex c) i b).Commutes (ofReindex c X i l) (ofReindex c X i j)
      (tensorRight X (c i) b) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    rw [cell_ofReindex_iso, cell_ofReindex_iso, map_one, one_mul, mul_one]
    exact (congrArg (_ * ·) (actMap_refl X _ _)).trans ((mul_one _).trans (mapFun_id _))

theorem commutes_toReindex_left (a : X.toGrayCat.hom (c i) (c j)) (l : κ) :
    (tensorLeft X a (c l)).Commutes (toReindex c X i l) (toReindex c X j l)
      (tensorLeft (X.reindex c) a l) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    rw [cell_toReindex_iso, cell_toReindex_iso, map_one, one_mul, mul_one]
    exact (congrArg (_ * ·) (actMap_refl (X.reindex c) _ _)).trans
      ((mul_one _).trans (mapFun_id (B := (X.reindex c).toGrayCat.hom i l) _))

theorem commutes_toReindex_right (i : κ) (b : X.toGrayCat.hom (c j) (c l)) :
    (tensorRight X (c i) b).Commutes (toReindex c X i l) (toReindex c X i j)
      (tensorRight (X.reindex c) i b) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    rw [cell_toReindex_iso, cell_toReindex_iso, map_one, one_mul, mul_one]
    exact (congrArg (_ * ·) (actMap_refl (X.reindex c) _ _)).trans
      ((mul_one _).trans (mapFun_id (B := (X.reindex c).toGrayCat.hom i l) _))

end EquivariantFun

variable [IsAlgClosed k] [IsMultifusion k E] (D : CentralCat.{w, u} k ι E)

/-- The relative tensor product of restrictions maps to the restriction of the relative tensor
product. -/
noncomputable def ofReindex : LinearGrayCat.Functor (relativeProduct (X.reindex c) (D.reindex c))
    ((relativeProduct X D).reindex c) where
  obj i j := onObj (EquivariantFun.ofReindex c X i j) (EquivariantFun.ofReindex c D i j)
  fn i j := mapTwoFun (EquivariantFun.ofReindex c X i j) (EquivariantFun.ofReindex c D i j)
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left P _ _ := GrayCategories.heq_functor rfl rfl fun α =>
    cell_map_map (EquivariantFun.commutes_ofReindex_left (Pair.fst P) _)
      (EquivariantFun.commutes_ofReindex_left (Pair.snd P) _) α
  fn_right Q _ _ := GrayCategories.heq_functor rfl rfl fun α =>
    cell_map_map (EquivariantFun.commutes_ofReindex_right _ (Pair.fst Q))
      (EquivariantFun.commutes_ofReindex_right _ (Pair.snd Q)) α
  fn_interchange _ _ := heq_of_eq (map_ofPair _ _ _ _)

/-- The restriction of a relative tensor product maps to the relative tensor product of the
restrictions. -/
noncomputable def toReindex : LinearGrayCat.Functor ((relativeProduct X D).reindex c)
    (relativeProduct (X.reindex c) (D.reindex c)) where
  obj i j := onObj (EquivariantFun.toReindex c X i j) (EquivariantFun.toReindex c D i j)
  fn i j := mapTwoFun (EquivariantFun.toReindex c X i j) (EquivariantFun.toReindex c D i j)
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left P _ _ := GrayCategories.heq_functor rfl rfl fun α =>
    cell_map_map (EquivariantFun.commutes_toReindex_left (Pair.fst P) _)
      (EquivariantFun.commutes_toReindex_left (Pair.snd P) _) α
  fn_right Q _ _ := GrayCategories.heq_functor rfl rfl fun α =>
    cell_map_map (EquivariantFun.commutes_toReindex_right _ (Pair.fst Q))
      (EquivariantFun.commutes_toReindex_right _ (Pair.snd Q)) α
  fn_interchange _ _ := heq_of_eq (map_ofPair _ _ _ _)

namespace EquivariantFun

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem commutes_ofReindex_toReindex (i j : κ) : (ofReindex c X i j).Commutes (toReindex c X i j)
    (EquivariantFun.id (X.reindex c) i j) (EquivariantFun.id (X.reindex c) i j)
    (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    rw [cell_ofReindex_iso, cell_toReindex_iso, cell_id_iso, cell_id_iso, map_one, map_one, one_mul]
    exact (one_mul _).trans (actMap_refl (X.reindex c) x e)

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem commutes_toReindex_ofReindex (i j : κ) : (toReindex c X i j).Commutes (ofReindex c X i j)
    (EquivariantFun.id X (c i) (c j)) (EquivariantFun.id X (c i) (c j))
    (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    rw [cell_ofReindex_iso, cell_toReindex_iso, cell_id_iso, cell_id_iso, map_one, map_one, one_mul]
    exact (one_mul _).trans (actMap_refl X x e)

end EquivariantFun

/-- The relative tensor product of restrictions is the restriction of the product. -/
noncomputable def reindexProduct :
    relativeProduct (X.reindex c) (D.reindex c) ≅ (relativeProduct X D).reindex c where
  hom := ofReindex c X D
  inv := toReindex c X D
  hom_inv_id := GrayCategories.functor_ext fun {i j _ _ _ _} α =>
    (cell_map_map (EquivariantFun.commutes_ofReindex_toReindex c X i j)
      (EquivariantFun.commutes_ofReindex_toReindex c D i j) α).trans
        ((cell_map_id _).trans (cell_map_id _))
  inv_hom_id := GrayCategories.functor_ext fun {i j _ _ _ _} α =>
    (cell_map_map (EquivariantFun.commutes_toReindex_ofReindex c X i j)
      (EquivariantFun.commutes_toReindex_ofReindex c D i j) α).trans
        ((cell_map_id _).trans (cell_map_id _))

theorem relativeProduct_reindex_id :
    relativeProduct (X.reindex id) (D.reindex id) = relativeProduct X D := rfl

theorem relativeProduct_reindex_reindex {μ : Type} (d : μ → κ) :
    relativeProduct (X.reindex (c ∘ d)) (D.reindex (c ∘ d)) =
      relativeProduct ((X.reindex c).reindex d) ((D.reindex c).reindex d) := rfl

theorem reindexProduct_id : (reindexProduct id X D).hom ≍ 𝟙 (relativeProduct X D) :=
  heq_of_eq (GrayCategories.functor_ext fun α => cell_map_id α)

namespace EquivariantFun

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem commutes_ofReindex_comp {μ : Type} (d : μ → κ) (i j : μ) :
    (ofReindex d (X.reindex c) i j).Commutes (ofReindex c X (d i) (d j)) (ofReindex (c ∘ d) X i j)
      (EquivariantFun.id X (c (d i)) (c (d j))) (fun _ => Iso.refl _) where
  fn _ := rfl
  iso x e := by
    have h : cell ((ofReindex (c ∘ d) X i j).iso x e).hom = 1 := cell_ofReindex_iso x e
    rw [cell_ofReindex_iso, cell_ofReindex_iso, map_one, one_mul]
    exact ((one_mul _).trans (actMap_refl X x e)).trans ((congrArg₂ (· * ·)
      ((congrArg _ h).trans (map_one _)) (cell_id_iso X _ _)).trans (one_mul _)).symm

end EquivariantFun

theorem reindexProduct_comp {μ : Type} (d : μ → κ) : (reindexProduct (c ∘ d) X D).hom ≍
    (reindexProduct d (X.reindex c) (D.reindex c)).hom ≫
      (LinearGrayCat.reindexFunctor d).map (reindexProduct c X D).hom :=
  heq_of_eq (GrayCategories.functor_ext fun {i j _ _ _ _} α =>
    ((cell_map_map (EquivariantFun.commutes_ofReindex_comp c X d i j)
      (EquivariantFun.commutes_ofReindex_comp c D d i j) α).trans (cell_map_id _)).symm)

section

variable {κ' : Type} [Subsingleton κ'] (b : ι → κ') (D : CentralCat.{w, u} k κ' E)

theorem firstFactor_comp_reindexProduct :
    firstFactor (X := X.reindex c) (b ∘ c) D ≫ (reindexProduct c X (D.reindex b)).hom =
      (LinearGrayCat.reindexFunctor c).map (firstFactor (X := X) b D) :=
  GrayCategories.functor_ext fun {i j _ _ f g} η =>
    congrArg GrayCategories.cell (map_ofPair (p := firstHom (X := X.reindex c) (b ∘ c) D f)
      (q := firstHom (X := X.reindex c) (b ∘ c) D g) (EquivariantFun.ofReindex c X i j)
        (EquivariantFun.ofReindex c (D.reindex b) i j) η (𝟙 _))

end

section

variable {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] {s : E ⥤ E'} [s.Braided] [s.Additive] [s.Linear k]
  {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι E'} (Φ : X ⟶ restricted s Y)
  (Γ : D ⟶ restricted s D') {Φ' : X.reindex c ⟶ restricted s (Y.reindex c)}
  {Γ' : D.reindex c ⟶ restricted s (D'.reindex c)}

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem EquivariantFun.commutes_ofHom_reindex (hΦ : Φ' = CentralCat.reindexHom c Φ) (i j : κ) :
    (ofHom Φ' i j).Commutes (ofReindex c Y i j) (ofReindex c X i j) (ofHom Φ (c i) (c j))
      (fun _ => Iso.refl _) where
  fn _ := by
    subst hΦ
    rfl
  iso x e := by
    subst hΦ
    rw [cell_ofReindex_iso, cell_ofReindex_iso, map_one, one_mul, mul_one]
    exact (congrArg (_ * ·) (actMap_refl Y _ _)).trans ((mul_one _).trans (mapFun_id _))

variable [IsMultifusion k E']

theorem mapProduct_comp_reindexProduct (hΦ : Φ' = CentralCat.reindexHom c Φ)
    (hΓ : Γ' = CentralCat.reindexHom c Γ) : mapProduct Φ' Γ' ≫ (reindexProduct c Y D').hom =
      (reindexProduct c X D).hom ≫ (LinearGrayCat.reindexFunctor c).map (mapProduct Φ Γ) :=
  GrayCategories.functor_ext fun {i j _ _ _ _} α =>
    cell_map_map (EquivariantFun.commutes_ofHom_reindex c Φ hΦ i j)
      (EquivariantFun.commutes_ofHom_reindex c Γ hΓ i j) α

end

end FurtherProofs.RelativeProduct
