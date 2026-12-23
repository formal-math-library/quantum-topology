import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityMaps

/-!
# The triangle of relative tensor products

A linear Gray category `X` over a braided category maps to its relative tensor product with one with
one object by `x ↦ (x, 1)`. The associativity of relative tensor products is compatible with this:
for a product of `X` and `D`, the morphism `(x, d) ↦ ((x, d), 1)` followed by the associativity is
`(x, d) ↦ (x, (d, 1))`.

## Main definitions

* `firstLeg c X V`, `secondLeg c X V`: the morphism `x ↦ (x, 1)`, for the central functors of the
  product that come from the first and from the second factor.

## Main results

* `secondLeg_comp_secondAssoc`: the triangle.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]

/-! ### Moving the brackets of pure tensors -/

section

variable {X D D' : CentralCat.{w, u} k ι E} {i j : ι} {P Q : (leftProduct X D D').hom i j}
  {p q : P ⟶ Q} {u : p ⟶ q} {v : assocHom p ⟶ assocHom q} {e : E}
  {w : Cells ((relativeProduct X D).hom i j)} {w' : Cells ((relativeProduct D D').hom i j)}
  {x : Cells (X.toGrayCat.hom i j)} {y : Cells (D.toGrayCat.hom i j)}
  {z : Cells (D'.toGrayCat.hom i j)}

/-- Moving the brackets of a pair whose first component is a pure tensor. -/
theorem assocMap_of_tensor_fst (hu : IsPair u w z)
    (hw : IsTensorWord (X := X) (D := D) (PairHom.fst p) (PairHom.fst q) w e x y)
    (hv : IsTensor (X := X) (D := firstProduct D D') v e x w')
    (hw' : IsPairWord (X := D) (D := D') (act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p) (hom₂₃ q)
      w' y z) : assocMap u = v := by
  have h := (hw.cast rfl (Bicategory.Strict.comp_id _).symm).comp ((word_actUnit_second (X := X)
    (D := D) (Pair.fst Q)).whiskerLeft (PairHom.fst q))
  rw [map_one, map_one, mul_one] at h
  refine IsLeft.assocMap ⟨_, h, hu.isTensor⟩ |>.eq ⟨_, hw'.isTensorWord.congr rfl rfl ?_, hv⟩
  exact congrArg (fun f => right f (cell (actUnit D' (obj₃ P)).inv) * z) (snd_innerSource p e)

/-- Moving the brackets of a pure tensor whose first component is a pair. -/
theorem assocMap_of_tensor_snd (hu : IsTensor u e w z)
    (hw : IsPairWord (X := X) (D := D) (PairHom.fst p)
      (PairHom.fst q ≫ act (secondProduct X D) (Pair.fst Q) e) w x y)
    (hv : IsPair (X := X) (D := firstProduct D D') v x w')
    (hw' : IsTensorWord (X := D) (D := D') (hom₂₃ p) (hom₂₃ q) w' e y z) : assocMap u = v := by
  have h := (((word_actUnit_first_inv (X := D) (D := D') (obj₂₃ P)).whiskerRight (hom₂₃ p)).cast
    rfl (Bicategory.Strict.id_comp _)).comp_tensor hw'
  rw [map_one, map_one, one_mul] at h
  refine IsLeft.assocMap ⟨_, hw.isTensorWord.congr rfl ?_ rfl, hu⟩ |>.eq ⟨_, h, hv.isTensor⟩
  exact congrArg (fun f => x * left f (cell (actUnit X (obj₁ Q)).hom)) (fst_innerTarget q e)

end

section

variable (X D D' : CentralCat.{w, u} k ι E) (i : ι) (e : E)

/-- Moving the brackets of the exchange of two values of an object. -/
theorem word_assocMap_balance :
    IsPairWord (X := X) (D := firstProduct D D') (assocHom (firstValue (secondProduct X D) D' i e))
      (assocHom (secondValue (secondProduct X D) D' i e))
      (cell (assocMap (balance (secondProduct X D) D' i e))) 1 (cell (balance D D' i e)) := by
  have hv : IsPair (X := X) (D := firstProduct D D')
    (p := assocHom (firstValue (secondProduct X D) D' i e))
    (q := assocHom (secondValue (secondProduct X D) D' i e)) _ 1 (cell (balance D D' i e)) :=
      ⟨𝟙 (𝟙 (X.toGrayCat.unit i)), balance D D' i e, rfl, cell_id _, rfl⟩
  exact ⟨_, congrArg cell (assocMap_of_tensor_snd (word_balance (secondProduct X D) D' i e).isTensor
    (.one ((act_unit (secondProduct X D) i e).symm.trans (Bicategory.Strict.id_comp _).symm))
      hv (word_balance D D' i e)), hv⟩

/-- The associativity takes the exchange of two values of an object to that of the last two
factors. -/
theorem word_secondAssoc_balance :
    IsPairWord (X := X) (D := secondProduct D D')
      (((secondAssoc X D D').functor.endMap i).obj (firstValue (secondProduct X D) D' i e))
      (secondHom X (secondValue D D' i e))
      (mapFun ((secondAssoc X D D').functor.fn i i) (cell (balance (secondProduct X D) D' i e))) 1
      (cell (balance D D' i e)) := by
  refine ((word_assocMap_balance X D D' i e).map (Y := X) (D' := secondProduct D D')
    (overIdentity (𝟙 X)) (overIdentity (balanceHom D D'))).congr ?_ (mapFun_id _) (mapFun_id _)
  exact congrArg (mapFun ((mapProduct (X := X) (D := firstProduct D D') (Y := X)
    (D' := secondProduct D D') (overIdentity (𝟙 X)) (overIdentity (balanceHom D D'))).fn i i))
      (mapFun_cell (assocTwoFun X D D' i i) (balance (secondProduct X D) D' i e)).symm

end

/-! ### The morphism from the first factor -/

theorem mapProduct_comp_mapProduct {X Y Z D C A : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y)
    (Φ' : Y ⟶ Z) (Γ : D ⟶ C) (Γ' : C ⟶ A) : (mapProduct (overIdentity Φ) (overIdentity Γ)).comp
        (mapProduct (overIdentity Φ') (overIdentity Γ')) =
      mapProduct (overIdentity (Φ ≫ Φ')) (overIdentity (Γ ≫ Γ')) := by
  have h := mapProduct_square (square_overIdentity (Category.comp_id (Φ ≫ Φ')).symm)
    (square_overIdentity (Category.comp_id (Γ ≫ Γ')).symm)
  rwa [mapProduct_id] at h

variable {κ : Type} [Subsingleton κ] (c : ι → κ) (X D : CentralCat.{w, u} k ι E)
  (V : CentralCat.{w, u} k κ E)

/-- The strict functor `x ↦ (x, 1)` carries the central functor of `X` to that from the first
factor. -/
theorem carries_firstFactor :
    Carries (X := X) (Y := firstProduct X (V.reindex c)) (firstFactor c V) where
  obj _ _ := rfl
  map i _ _ a := (isPair_firstMap c V ((X.central.fn i).map a)).word.eq
    (word_firstMap (V.reindex c) X.central i a) rfl rfl
  unit i := (isPair_firstMap c V (unitIso X.central i).hom).word.eq
    (word_firstUnit (V.reindex c) X.central i) rfl rfl
  mul i e e' := ((isPair_firstMap c V (mulIso X.central i e e').hom).word.cast
    (firstHom_comp c V _ _) rfl).eq (word_firstMul (V.reindex c) X.central i e e') rfl rfl
  half e i j x := ((isPair_firstMap c V (X.central.halfBraiding e x).hom).word.cast
    (CategoryTheory.Functor.congr_obj ((firstFactor (X := X) c V).actRight_comp_fn x) _)
    (CategoryTheory.Functor.congr_obj ((firstFactor (X := X) c V).actLeft_comp_fn x) _)).eq
      (word_firstHalf (V.reindex c) X.central e (firstObj c X V i j x)) rfl rfl

/-- The morphism `x ↦ (x, 1)` to the product with the central functor from the first factor. -/
noncomputable def firstLeg : X ⟶ firstProduct X (V.reindex c) := (carries_firstFactor c X V).toHom

/-- The morphism `x ↦ (x, 1)` to the product with the central functor from the second factor. -/
noncomputable def secondLeg : X ⟶ secondProduct X (V.reindex c) :=
  firstLeg c X V ≫ balanceHom X (V.reindex c)

theorem cell_compatIso_firstLeg (i : ι) (e : E) : cell (compatIso (firstLeg c X V) i e).hom = 1 :=
  (carries_firstFactor c X V).cell_compatIso i e

theorem cell_compatIso_secondLeg (i : ι) (e : E) :
    cell (compatIso (secondLeg c X V) i e).hom = cell (balance X (V.reindex c) i e) := by
  refine (cell_compatIso_comp _ _ i e).trans ?_
  rw [cell_compatIso_firstLeg, map_one, one_mul]
  rfl

/-! ### The triangle -/

theorem firstHom_act {i j : ι} (x : D.toGrayCat.hom i j) (e : E) : firstHom c V (act D x e) =
    act (firstProduct D (V.reindex c)) (firstObj c D V i j x) e :=
  PairHom.eq_of (fst_act_first (X := D) (D := V.reindex c) (firstObj c D V i j x) e).symm
    (snd_act_first (X := D) (D := V.reindex c) (firstObj c D V i j x) e).symm

theorem cell_firstLeg_iso_inv {i j : ι} (x : D.toGrayCat.hom i j) (e : E) :
    cell ((EquivariantFun.ofHom (overIdentity (firstLeg c D V)) i j).iso x e).inv = 1 := by
  have h := cell_hom_inv ((EquivariantFun.ofHom (overIdentity (firstLeg c D V)) i j).iso x e)
  have h' : cell ((EquivariantFun.ofHom (overIdentity (firstLeg c D V)) i j).iso x e).hom = 1 :=
    (value_eq (overIdentity (firstLeg c D V)) x e).trans
      ((congrArg _ (cell_compatIso_firstLeg c D V i e)).trans (map_one _))
  rwa [h', one_mul] at h

theorem firstFactor_comp_bracket :
    (firstFactor (X := secondProduct X D) c V).comp (bracket X D (V.reindex c)) =
      mapProduct (overIdentity (𝟙 X)) (overIdentity (firstLeg c D V)) :=
  GrayCategories.functor_ext fun {i j P _ _ _} η => by
    obtain ⟨e, x, y, h⟩ := exists_isTensor η
    have h' := h.map (EquivariantFun.ofHom (overIdentity (𝟙 X)) i j)
      (EquivariantFun.ofHom (overIdentity (firstLeg c D V)) i j)
    rw [EquivariantFun.cell_ofHom_id_iso, cell_firstLeg_iso_inv, map_one, map_one, mul_one,
      one_mul] at h'
    refine congrArg GrayCategories.cell (assocMap_of_tensor_fst (isPair_firstMap c V η) ⟨η, rfl, h⟩
      (h'.congr (mapFun_id x) rfl) ?_)
    obtain ⟨a, b, -, -, rfl⟩ := h
    refine ((isPair_firstMap c V b).word.cast ((firstHom_comp c V _ _).trans
      (congrArg (· ≫ _) (firstHom_act c D V (Pair.snd P) e))) rfl).congr ?_ rfl rfl
    exact (mapFun_cell (EquivariantFun.ofHom (overIdentity (firstLeg c D V)) i j).fn b).symm

theorem functor_secondLeg_comp_secondAssoc :
    (secondLeg c (secondProduct X D) V).functor ≫ (secondAssoc X D (V.reindex c)).functor =
      (mapSecond (𝟙 X) (secondLeg c D V)).functor := by
  have h := mapProduct_comp_mapProduct (𝟙 X) (𝟙 X) (firstLeg c D V) (balanceHom D (V.reindex c))
  rw [Category.comp_id] at h
  exact (congrArg (fun F => LinearGrayCat.Functor.comp F (mapProduct (overIdentity (𝟙 X))
    (overIdentity (balanceHom D (V.reindex c))))) (firstFactor_comp_bracket c X D V)).trans h

/-- **The triangle**: the morphism `(x, d) ↦ ((x, d), 1)` followed by the associativity is the
product of the identity and of the morphism `d ↦ (d, 1)`. -/
theorem secondLeg_comp_secondAssoc :
    secondLeg c (secondProduct X D) V ≫ secondAssoc X D (V.reindex c) =
      mapSecond (𝟙 X) (secondLeg c D V) := by
  refine centralHom_ext (functor_secondLeg_comp_secondAssoc c X D V) fun i e => ?_
  rw [cell_compatIso_comp, cell_compatIso_secondAssoc, mul_one, cell_compatIso_secondLeg]
  exact (word_secondAssoc_balance X D (V.reindex c) i e).eq (liesOver_productHom
    (overIdentity (𝟙 X)) (overIdentity (secondLeg c D V)) (secondLeg c D V) rfl i e) rfl
      (cell_compatIso_secondLeg c D V i e).symm

end FurtherProofs.RelativeProduct
