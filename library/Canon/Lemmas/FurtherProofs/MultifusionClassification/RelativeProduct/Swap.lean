import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Crossings

/-!
# Exchange of the factors of a relative tensor product

A 2-morphism of the product of `D` and `X` is a pair of 2-morphisms with a coefficient in `E`.  When
the coefficient passes to the other factor the pair becomes a 2-morphism of the product of `X` and
`D`.

## Main definitions

* `moveTensor a b`: the 2-morphism of the product of `X` and `D`.
* `swap X D`: the strict functor that exchanges the factors.

## Main results

* `swapMap_map`: the exchange is natural in equivariant 2-functors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct)
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l : ι}

section

variable {P Q : (relativeProduct X D).hom i j} {f f' f'' : Pair.fst P ⟶ Pair.fst Q}
  {g g' g'' : Pair.snd P ⟶ Pair.snd Q} {e e' : E}

/-- The 2-morphism given by 2-morphisms to the second and from the first factor. -/
noncomputable def moveTensor (a : g ⟶ g' ≫ act D (Pair.snd Q) e)
    (b : act X (Pair.fst P) e ≫ f ⟶ f') : pairHom f g ⟶ pairHom f' g' :=
  pairMap (𝟙 f) a ≫ (crossIso e f g').inv ≫ pairMap b (𝟙 g')

theorem cell_moveTensor (a : g ⟶ g' ≫ act D (Pair.snd Q) e) (b : act X (Pair.fst P) e ≫ f ⟶ f') :
    cell (moveTensor a b) = cell (pairMap (𝟙 f) a) * (cell (crossIso e f g').inv *
      cell (pairMap b (𝟙 g'))) := by
  rw [moveTensor, cell_comp, cell_comp]

theorem moveTensor_congr {a : g ⟶ g' ≫ act D (Pair.snd Q) e} {b : act X (Pair.fst P) e ≫ f ⟶ f'}
    {a' : g ⟶ g' ≫ act D (Pair.snd Q) e'} {b' : act X (Pair.fst P) e' ≫ f ⟶ f'} (s : e ⟶ e')
    (ha : a ≫ g' ◁ (centralAct D (Pair.snd Q)).map s = a')
    (hb : (centralAct X (Pair.fst P)).map s ▷ f ≫ b' = b) : moveTensor a b = moveTensor a' b' := by
  subst ha hb
  have h := crossIso_map s f g'
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  have h₁ := pairMap_comp (𝟙 f) a (𝟙 f) (g' ◁ (centralAct D (Pair.snd Q)).map s)
  have h₂ := pairMap_comp ((centralAct X (Pair.fst P)).map s ▷ f) (𝟙 g') b' (𝟙 g')
  rw [Category.id_comp] at h₁ h₂
  rw [moveTensor, moveTensor, h₁, h₂, Category.assoc, reassoc_of% h]

/-- The inverse passages are natural in the 1-morphisms. -/
theorem crossIso_inv_natural (a : f ⟶ f') (b : g ⟶ g') :
    (crossIso e f g).inv ≫ pairMap (act X (Pair.fst P) e ◁ a) b =
      pairMap a (b ▷ act D (Pair.snd Q) e) ≫ (crossIso e f' g').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, crossIso_natural]

theorem cell_crossIso_inv_tensor (f : Pair.fst P ⟶ Pair.fst Q) (g : Pair.snd P ⟶ Pair.snd Q)
    (e e' : E) :
    cell (crossIso e' f (g ≫ act D (Pair.snd Q) e)).inv *
        cell (crossIso e (act X (Pair.fst P) e' ≫ f) g).inv =
      cell (pairMap (𝟙 f) (g ◁ (actTensor D (Pair.snd Q) e e').hom)) *
        (cell (crossIso (tensorObj e e') f g).inv *
          cell (pairMap ((actTensor X (Pair.fst P) e e').inv ▷ f) (𝟙 g))) := by
  have h := congrArg cell (pairMap_comp ((actTensor X (Pair.fst P) e e').hom ▷ f) (𝟙 g)
    ((actTensor X (Pair.fst P) e e').inv ▷ f) (𝟙 g)).symm
  rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id, pairMap_id, cell_comp,
    cell_id] at h
  have h' := CoherentSections.mul_swap (crossIso_tensor f g e e').symm (inv_mul_mul
    (cell_inv_hom (crossIso e (act X (Pair.fst P) e' ≫ f) g))
    (cell_inv_hom (crossIso e' f (g ≫ act D (Pair.snd Q) e)))) (cell_hom_inv _)
  rw [← mul_assoc, ← h', mul_assoc, h, mul_one]

private theorem mul_of_squares {M : Type*} [Monoid M] {a b c d l m n p q r s t u v x : M}
    (h₁ : l * m = n * p) (h₂ : c * n = b * q) (h₃ : r * s = p * t) (h₄ : q * r = d * (u * v)) :
    a * b * d * (u * (v * (s * x))) = a * (c * l) * (m * (t * x)) := by
  calc _ = a * b * (d * (u * v)) * s * x := by simp only [mul_assoc]
    _ = a * (b * q) * (r * s) * x := by rw [← h₄]; simp only [mul_assoc]
    _ = a * c * (n * p) * t * x := by rw [← h₂, h₃]; simp only [mul_assoc]
    _ = _ := by rw [← h₁]; simp only [mul_assoc]

theorem moveTensor_comp (a : g ⟶ g' ≫ act D (Pair.snd Q) e) (b : act X (Pair.fst P) e ≫ f ⟶ f')
    (a' : g' ⟶ g'' ≫ act D (Pair.snd Q) e') (b' : act X (Pair.fst P) e' ≫ f' ⟶ f'') :
    moveTensor (a ≫ a' ▷ _ ≫ (Bicategory.associator _ _ _).hom ≫
        g'' ◁ (actTensor D (Pair.snd Q) e' e).hom)
      ((actTensor X (Pair.fst P) e' e).inv ▷ f ≫ (Bicategory.associator _ _ _).hom ≫ _ ◁ b ≫ b') =
        moveTensor a b ≫ moveTensor a' b' := by
  refine cell_injective ?_
  have h₁ : cell (pairMap (𝟙 f) (a ≫ a' ▷ _ ≫ (Bicategory.associator _ _ _).hom ≫
      g'' ◁ (actTensor D (Pair.snd Q) e' e).hom)) = cell (pairMap (𝟙 f) a) *
        cell (pairMap (𝟙 f) (a' ▷ act D (Pair.snd Q) e)) *
          cell (pairMap (𝟙 f) (g'' ◁ (actTensor D (Pair.snd Q) e' e).hom)) := by
    refine (word_mapSecond f _).eq (((word_mapSecond f a).comp (word_mapSecond f _)).comp
      ((word_mapSecond f _).cast (congrArg (pairHom f) (Bicategory.Strict.assoc _ _ _).symm) rfl))
        (by simp only [mul_one]) ?_
    rw [cell_comp, cell_comp, cell_comp, cell_associator_hom, one_mul, mul_assoc]
  have h₂ : cell (pairMap ((actTensor X (Pair.fst P) e' e).inv ▷ f ≫
      (Bicategory.associator _ _ _).hom ≫ _ ◁ b ≫ b') (𝟙 g'')) =
        cell (pairMap ((actTensor X (Pair.fst P) e' e).inv ▷ f) (𝟙 g'')) *
          (cell (pairMap (act X (Pair.fst P) e' ◁ b) (𝟙 g'')) * cell (pairMap b' (𝟙 g''))) := by
    refine (word_mapFirst _ g'').eq ((word_mapFirst _ g'').comp (((word_mapFirst _ g'').comp
      (word_mapFirst b' g'')).cast
        (congrArg (pairHom · g'') (Bicategory.Strict.assoc _ _ _).symm) rfl))
          ?_ (by simp only [mul_one])
    rw [cell_comp, cell_comp, cell_comp, cell_associator_hom, one_mul]
  have h₃ : cell (pairMap b (𝟙 g')) * cell (pairMap (𝟙 f') a') =
      cell (pairMap (𝟙 (act X (Pair.fst P) e ≫ f)) a') *
        cell (pairMap b (𝟙 (g'' ≫ act D (Pair.snd Q) e'))) := by
    rw [← cell_comp, ← cell_comp, ← pairMap_comp, ← pairMap_comp, Category.comp_id,
      Category.comp_id, Category.id_comp, Category.id_comp]
  have h₄ := congrArg cell (crossIso_inv_natural (e := e) (𝟙 f) a')
  have h₅ := congrArg cell (crossIso_inv_natural (e := e') b (𝟙 g''))
  rw [cell_comp, cell_comp, Bicategory.whiskerLeft_id] at h₄
  rw [cell_comp, cell_comp, Bicategory.id_whiskerRight] at h₅
  have h₆ := cell_crossIso_inv_tensor f g'' e' e
  rw [cell_comp, cell_moveTensor, cell_moveTensor, cell_moveTensor, h₁, h₂]
  exact mul_of_squares h₃ h₄ h₅ h₆

theorem moveTensor_ofPair (a : g ⟶ g') (b : f ⟶ f') :
    moveTensor (a ≫ (Bicategory.rightUnitor _).inv ≫ g' ◁ (actUnit D (Pair.snd Q)).hom)
      ((actUnit X (Pair.fst P)).inv ▷ f ≫ (Bicategory.leftUnitor _).hom ≫ b) = pairMap b a := by
  refine cell_injective ?_
  have h₁ : cell (pairMap (𝟙 f) (a ≫ (Bicategory.rightUnitor _).inv ≫
      g' ◁ (actUnit D (Pair.snd Q)).hom)) =
        cell (pairMap (𝟙 f) a) * cell (pairMap (𝟙 f) (g' ◁ (actUnit D (Pair.snd Q)).hom)) := by
    refine (word_mapSecond f _).eq ((word_mapSecond f a).comp ((word_mapSecond f _).cast
      (congrArg (pairHom f) (Bicategory.Strict.comp_id _)) rfl)) (mul_one 1).symm ?_
    rw [cell_comp, cell_comp, cell_rightUnitor_inv, one_mul]
  have h₂ : cell (pairMap ((actUnit X (Pair.fst P)).inv ▷ f ≫ (Bicategory.leftUnitor _).hom ≫ b)
      (𝟙 g')) = cell (pairMap ((actUnit X (Pair.fst P)).inv ▷ f) (𝟙 g')) *
        cell (pairMap b (𝟙 g')) := by
    refine (word_mapFirst _ g').eq ((word_mapFirst _ g').comp ((word_mapFirst b g').cast
      (congrArg (pairHom · g') (Bicategory.Strict.id_comp _).symm) rfl)) ?_ (mul_one 1).symm
    rw [cell_comp, cell_comp, cell_leftUnitor_hom, one_mul]
  have h₃ := congrArg cell (pairMap_comp ((actUnit X (Pair.fst P)).hom ▷ f) (𝟙 g')
    ((actUnit X (Pair.fst P)).inv ▷ f) (𝟙 g')).symm
  rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id, pairMap_id, cell_comp,
    cell_id] at h₃
  have h₄ := congrArg cell (pairMap_comp (𝟙 f) a b (𝟙 g')).symm
  rw [Category.id_comp, Category.comp_id, cell_comp] at h₄
  rw [cell_moveTensor, h₁, h₂, ← crossIso_unit, mul_assoc, mul_assoc,
    ← mul_assoc (cell (crossIso _ _ _).hom), cell_hom_inv, one_mul, ← mul_assoc (cell (pairMap
      (_ ▷ f) _)), h₃, one_mul, h₄]

theorem moveTensor_whiskerLeft {O : (relativeProduct X D).hom i j} (o : O ⟶ P)
    (a : g ⟶ g' ≫ act D (Pair.snd Q) e) (b : act X (Pair.fst P) e ≫ f ⟶ f') :
    moveTensor (PairHom.snd o ◁ a ≫ (Bicategory.associator _ _ _).inv)
      ((Bicategory.associator _ _ _).inv ≫ (pass X e (PairHom.fst o)).hom ▷ f ≫
        (Bicategory.associator _ _ _).hom ≫ PairHom.fst o ◁ b) = o ◁ moveTensor a b := by
  refine cell_injective ?_
  have h₁ : cell (pairMap (𝟙 (PairHom.fst o ≫ f)) (PairHom.snd o ◁ a ≫
      (Bicategory.associator _ _ _).inv)) = left o (cell (pairMap (𝟙 f) a)) := by
    refine (word_mapSecond _ _).eq (((word_mapSecond f a).whiskerLeft o).cast rfl
      (congrArg (pairHom (PairHom.fst o ≫ f)) (Bicategory.Strict.assoc _ _ _).symm))
        (map_one _).symm ?_
    rw [cell_comp, cell_associator_inv, mul_one, ← left_cell]
  have h₂ : cell (pairMap ((Bicategory.associator _ _ _).inv ≫ (pass X e (PairHom.fst o)).hom ▷ f ≫
      (Bicategory.associator _ _ _).hom ≫ PairHom.fst o ◁ b) (𝟙 (PairHom.snd o ≫ g'))) =
        cell (pairMap ((pass X e (PairHom.fst o)).hom ▷ f) (𝟙 (PairHom.snd o ≫ g'))) *
          left o (cell (pairMap b (𝟙 g'))) := by
    refine (word_mapFirst _ (PairHom.snd o ≫ g')).eq (((word_mapFirst _ _).comp
      (((word_mapFirst b g').whiskerLeft o).cast
        (congrArg (pairHom · (PairHom.snd o ≫ g')) (Bicategory.Strict.assoc _ _ _).symm) rfl)).cast
          (congrArg (pairHom · (PairHom.snd o ≫ g')) (Bicategory.Strict.assoc _ _ _)) rfl) ?_
            (by rw [map_one, mul_one])
    rw [cell_comp, cell_comp, cell_comp, cell_associator_inv, cell_associator_hom, one_mul, one_mul,
      ← left_cell]
  have h₃ := CoherentSections.mul_swap ((mul_one _).trans (crossIso_whiskerLeft e f g' o).symm)
    (cell_inv_hom _) (map_hom_inv (left o) (crossIso e f g'))
  refine (cell_moveTensor _ _).trans ((congrArg₂ (fun u v => u * (_ * v)) h₁ h₂).trans
    (Eq.trans ?_ (left_cell o (moveTensor a b))))
  rw [cell_moveTensor, map_mul, map_mul, ← mul_assoc (cell (Iso.inv _)), h₃, one_mul]

theorem moveTensor_whiskerRight {R : (relativeProduct X D).hom i j}
    (a : g ⟶ g' ≫ act D (Pair.snd Q) e) (b : act X (Pair.fst P) e ≫ f ⟶ f') (o : Q ⟶ R) :
    moveTensor (a ▷ PairHom.snd o ≫ (Bicategory.associator _ _ _).hom ≫
        g' ◁ (pass D e (PairHom.snd o)).hom ≫ (Bicategory.associator _ _ _).inv)
      ((Bicategory.associator _ _ _).inv ≫ b ▷ PairHom.fst o) = moveTensor a b ▷ o := by
  refine cell_injective ?_
  have h₁ : cell (pairMap (𝟙 (f ≫ PairHom.fst o)) (a ▷ PairHom.snd o ≫
      (Bicategory.associator _ _ _).hom ≫ g' ◁ (pass D e (PairHom.snd o)).hom ≫
        (Bicategory.associator _ _ _).inv)) = right o (cell (pairMap (𝟙 f) a)) *
          cell (pairMap (𝟙 (f ≫ PairHom.fst o)) (g' ◁ (pass D e (PairHom.snd o)).hom)) := by
    refine (word_mapSecond _ _).eq ((((word_mapSecond f a).whiskerRight o).comp
      ((word_mapSecond _ _).cast
        (congrArg (pairHom (f ≫ PairHom.fst o)) (Bicategory.Strict.assoc _ _ _).symm) rfl)).cast rfl
          (congrArg (pairHom (f ≫ PairHom.fst o)) (Bicategory.Strict.assoc _ _ _).symm))
            (by rw [map_one, mul_one]) ?_
    rw [cell_comp, cell_comp, cell_comp, cell_associator_inv, cell_associator_hom, one_mul, mul_one,
      ← right_cell]
  have h₂ : cell (pairMap ((Bicategory.associator _ _ _).inv ≫ b ▷ PairHom.fst o)
      (𝟙 (g' ≫ PairHom.snd o))) = right o (cell (pairMap b (𝟙 g'))) := by
    refine (word_mapFirst _ (g' ≫ PairHom.snd o)).eq (((word_mapFirst b g').whiskerRight o).cast
      (congrArg (pairHom · (g' ≫ PairHom.snd o)) (Bicategory.Strict.assoc _ _ _)) rfl) ?_
        (map_one _).symm
    rw [cell_comp, cell_associator_inv, one_mul, ← right_cell]
  have h₃ := CoherentSections.mul_swap ((crossIso_whiskerRight e f g' o).trans (one_mul _).symm)
    (map_inv_hom (right o) (crossIso e f g')) (cell_hom_inv _)
  refine (cell_moveTensor _ _).trans ((congrArg₂ (fun u v => u * (_ * v)) h₁ h₂).trans
    (Eq.trans ?_ (right_cell o (moveTensor a b))))
  rw [cell_moveTensor, map_mul, map_mul, mul_assoc, ← mul_assoc (cell (pairMap _ (g' ◁ _))), ← h₃,
    mul_one]

theorem moveTensor_add (a a' : g ⟶ g' ≫ act D (Pair.snd Q) e)
    (b : act X (Pair.fst P) e ≫ f ⟶ f') :
    moveTensor (a + a') b = moveTensor a b + moveTensor a' b := by
  have h : pairMap (𝟙 f) (a + a') = pairMap (𝟙 f) a + pairMap (𝟙 f) a' :=
    toHom_ofPair_add (p := pairHom f g) (q := pairHom f (g' ≫ act D (Pair.snd Q) e)) (𝟙 f) a a'
  rw [moveTensor, h, Preadditive.add_comp, moveTensor, moveTensor]

theorem moveTensor_smul (c : k) (a : g ⟶ g' ≫ act D (Pair.snd Q) e)
    (b : act X (Pair.fst P) e ≫ f ⟶ f') : moveTensor (c • a) b = c • moveTensor a b := by
  have h : pairMap (𝟙 f) (c • a) = c • pairMap (𝟙 f) a :=
    toHom_ofPair_smul (p := pairHom f g) (q := pairHom f (g' ≫ act D (Pair.snd Q) e)) (𝟙 f) c a
  rw [moveTensor, h, Linear.smul_comp, moveTensor]

end

/-! ### The 2-functor -/

variable (X D i j) in
/-- The pair of objects in the other order. -/
def swapObj (P : (relativeProduct D X).hom i j) : (relativeProduct X D).hom i j :=
  Pair.mk (X := X) (D := D) (Pair.snd P) (Pair.fst P)

section

variable {O P Q R : (relativeProduct D X).hom i j} {p q r : P ⟶ Q}

/-- The pair of 1-morphisms in the other order. -/
def swapHom (p : P ⟶ Q) : swapObj X D i j P ⟶ swapObj X D i j Q :=
  pairHom (P := swapObj X D i j P) (Q := swapObj X D i j Q) (PairHom.snd p) (PairHom.fst p)

/-- The 2-morphism of a pure tensor in the other order. -/
noncomputable def swapTensor (a : PureTensor (X := D) (D := X) p q) : swapHom p ⟶ swapHom q :=
  moveTensor (P := swapObj X D i j P) (Q := swapObj X D i j Q) a.fst a.snd

/-- The 2-morphism in the other order. -/
noncomputable def swapMap (u : p ⟶ q) : swapHom p ⟶ swapHom q := swapTensor (.ofHom u)

theorem swapTensor_eq {a a' : PureTensor (X := D) (D := X) p q} (h : a.Moves a') :
    swapTensor a = swapTensor a' := by
  obtain ⟨s, h₁, h₂⟩ := h
  refine moveTensor_congr (P := swapObj X D i j P) (Q := swapObj X D i j Q) s
    (cell_injective ?_) (cell_injective ?_)
  · exact (cell_comp _ _).trans ((congrArg (_ * ·) (left_cell _ _).symm).trans h₁)
  · exact (cell_comp _ _).trans ((congrArg (· * _) (right_cell _ _).symm).trans h₂)

theorem swapMap_toHom (a : PureTensor (X := D) (D := X) p q) :
    swapMap (show p ⟶ q from a.toHom) = swapTensor a := (swapTensor_eq a.moves_ofHom).symm

theorem swapMap_id (p : P ⟶ Q) : swapMap (𝟙 p) = 𝟙 (swapHom p) :=
  (swapMap_toHom _).trans ((moveTensor_ofPair (P := swapObj X D i j P) (Q := swapObj X D i j Q)
    (𝟙 (PairHom.fst p)) (𝟙 (PairHom.snd p))).trans (pairMap_id (P := swapObj X D i j P)
      (Q := swapObj X D i j Q)))

theorem swapMap_comp (u : p ⟶ q) (v : q ⟶ r) : swapMap (u ≫ v) = swapMap u ≫ swapMap v :=
  (swapMap_toHom _).trans
    (moveTensor_comp (P := swapObj X D i j P) (Q := swapObj X D i j Q) _ _ _ _)

theorem swapMap_whiskerLeft (o : O ⟶ P) (u : p ⟶ q) :
    swapMap (o ◁ u) = swapHom o ◁ swapMap u :=
  (swapMap_toHom _).trans (moveTensor_whiskerLeft (P := swapObj X D i j P) (Q := swapObj X D i j Q)
    (swapHom o) _ _)

theorem swapMap_whiskerRight (u : p ⟶ q) (o : Q ⟶ R) :
    swapMap (u ▷ o) = swapMap u ▷ swapHom o :=
  (swapMap_toHom _).trans (moveTensor_whiskerRight (P := swapObj X D i j P) (Q := swapObj X D i j Q)
    _ _ (swapHom o))

theorem swapMap_add (u v : p ⟶ q) : swapMap (u + v) = swapMap u + swapMap v :=
  moveTensor_add (P := swapObj X D i j P) (Q := swapObj X D i j Q) _ _ _

theorem swapMap_smul (c : k) (u : p ⟶ q) : swapMap (c • u) = c • swapMap u :=
  moveTensor_smul (P := swapObj X D i j P) (Q := swapObj X D i j Q) _ _ _

theorem swapMap_whiskerLeft_heq (o : O ⟶ P) (u : p ⟶ q) :
    swapMap (o ◁ u) ≍ swapHom o ◁ swapMap u := heq_of_eq (swapMap_whiskerLeft o u)

theorem swapMap_whiskerRight_heq (u : p ⟶ q) (o : Q ⟶ R) :
    swapMap (u ▷ o) ≍ swapMap u ▷ swapHom o := heq_of_eq (swapMap_whiskerRight u o)

end

/-- The functor of 1-morphisms and 2-morphisms that exchanges the factors. -/
noncomputable abbrev swapFunctor (P Q : (relativeProduct D X).hom i j) :
    (P ⟶ Q) ⥤ (swapObj X D i j P ⟶ swapObj X D i j Q) where
  obj := swapHom
  map := swapMap
  map_id := swapMap_id
  map_comp := swapMap_comp

variable (X D i j) in
/-- The strict 2-functor that exchanges the factors. -/
noncomputable def swapTwoFun :
    LinearTwoFun ((relativeProduct D X).hom i j) ((relativeProduct X D).hom i j)
      (swapObj X D i j) :=
  GrayCategories.mkTwoFun (B := (relativeProduct D X).hom i j) (C := (relativeProduct X D).hom i j)
    (swapObj X D i j) swapFunctor (fun P Q => ⟨⟨swapMap_add _ _⟩, ⟨fun _ _ => swapMap_smul _ _⟩⟩)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun o _ _ u => by with_reducible exact swapMap_whiskerLeft_heq o u)
    (fun u o => by with_reducible exact swapMap_whiskerRight_heq u o)

/-! ### Naturality -/

section

variable {ι' : Type} {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E']
  [MonoidalCategory E'] [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {Y C : CentralCat.{w, u} k ι' E'} {i' j' : ι'} (F : EquivariantFun t X Y i j i' j')
  (G : EquivariantFun t D C i j i' j')

private theorem mul_mul_mul_of_inverse {M : Type*} [Monoid M] {a b c d b' : M} (h : a * b = c * d)
    (h' : b * b' = 1) (x : M) : c * (d * (b' * x)) = a * x := by
  rw [← mul_assoc c, ← h, mul_assoc, ← mul_assoc b, h', one_mul]

theorem moveTensor_map {P Q : (relativeProduct X D).hom i j} {f f' : Pair.fst P ⟶ Pair.fst Q}
    {g g' : Pair.snd P ⟶ Pair.snd Q} {e : E} (a : g ⟶ g' ≫ act D (Pair.snd Q) e)
    (b : act X (Pair.fst P) e ≫ f ⟶ f') :
    moveTensor (P := pairObj F G P) (Q := pairObj F G Q) (G.mapFst a) (F.mapSnd b) =
      ((pairFun F G).map P Q).map (moveTensor a b) := by
  refine cell_injective ?_
  have h₁ : cell (pairMap (P := pairObj F G P) (Q := pairObj F G Q) (𝟙 ((F.fn.map _ _).obj f))
      (G.mapFst a)) = mapFun (pairFun F G) (cell (pairMap (𝟙 f) a)) *
        cell (pairMap (P := pairObj F G P) (Q := pairObj F G Q) (𝟙 ((F.fn.map _ _).obj f))
          ((G.fn.map _ _).obj g' ◁ (G.iso (Pair.snd Q) e).hom)) := by
    refine (word_mapSecond (P := pairObj F G P) (Q := pairObj F G Q) _ _).eq
      ((((word_mapSecond f a).mapTwo F G).cast rfl (congrArg (pairHom (P := pairObj F G P)
        (Q := pairObj F G Q) ((F.fn.map _ _).obj f)) (G.fn.map_comp _ _))).comp
          (word_mapSecond (P := pairObj F G P) (Q := pairObj F G Q) _ _))
            (by rw [map_one, mul_one]) ?_
    exact (G.cell_mapFst a).trans (congrArg (_ * ·) (left_cell _ _))
  have h₂ : cell (pairMap (P := pairObj F G P) (Q := pairObj F G Q) (F.mapSnd b)
      (𝟙 ((G.fn.map _ _).obj g'))) = cell (pairMap (P := pairObj F G P) (Q := pairObj F G Q)
        ((F.iso (Pair.fst P) e).inv ▷ (F.fn.map _ _).obj f) (𝟙 ((G.fn.map _ _).obj g'))) *
          mapFun (pairFun F G) (cell (pairMap b (𝟙 g'))) := by
    refine (word_mapFirst (P := pairObj F G P) (Q := pairObj F G Q) _ _).eq
      ((word_mapFirst (P := pairObj F G P) (Q := pairObj F G Q) _ _).comp
        (((word_mapFirst b g').mapTwo F G).cast (congrArg (pairHom (P := pairObj F G P)
          (Q := pairObj F G Q) · ((G.fn.map _ _).obj g')) (F.fn.map_comp _ _)) rfl))
            ?_ (by rw [map_one, mul_one])
    exact (F.cell_mapSnd b).trans (congrArg (· * _) (right_cell _ _))
  have h₃ := congrArg cell (pairMap_comp (P := pairObj F G P) (Q := pairObj F G Q)
    ((F.iso (Pair.fst P) e).hom ▷ (F.fn.map _ _).obj f) (𝟙 ((G.fn.map _ _).obj g'))
    ((F.iso (Pair.fst P) e).inv ▷ (F.fn.map _ _).obj f) (𝟙 ((G.fn.map _ _).obj g'))).symm
  have h₄ : (F.iso (Pair.fst P) e).hom ▷ (F.fn.map _ _).obj f ≫
      (F.iso (Pair.fst P) e).inv ▷ (F.fn.map _ _).obj f = 𝟙 _ := hom_inv_whiskerRight _ _
  have h₅ := CoherentSections.mul_swap (crossIso_mapTwo e F G f g').symm
    (map_inv_hom (mapFun (pairFun F G)) (crossIso e f g')) (cell_hom_inv _)
  have h₆ := (cell_comp _ _).symm.trans (h₃.trans ((congrArg₂ (fun u v => cell (pairMap
    (P := pairObj F G P) (Q := pairObj F G Q) u v)) h₄ (Category.comp_id _)).trans (cell_id _)))
  refine (cell_moveTensor (P := pairObj F G P) (Q := pairObj F G Q) _ _).trans
    ((congrArg₂ (fun u v => u * (_ * v)) h₁ h₂).trans (Eq.trans ?_ (mapFun_cell _ _)))
  rw [cell_moveTensor, map_mul, map_mul, mul_assoc]
  exact congrArg (_ * ·) (mul_mul_mul_of_inverse h₅ h₆ _)

/-- The exchange of the factors is natural in equivariant 2-functors. -/
theorem swapMap_map {P Q : (relativeProduct D X).hom i j} {p q : P ⟶ Q} (u : p ⟶ q) :
    swapMap (((pairFun G F).map P Q).map u) = ((pairFun F G).map _ _).map (swapMap u) :=
  (swapMap_toHom _).trans (moveTensor_map F G (P := swapObj X D i j P) (Q := swapObj X D i j Q) _ _)

end

section

variable {P Q : (relativeProduct D X).hom i j} {p q : P ⟶ Q} {u : p ⟶ q}
  {w : Cells ((relativeProduct D X).hom i j)} {x : Cells (D.toGrayCat.hom i j)}
  {y : Cells (X.toGrayCat.hom i j)}

theorem IsPair.swap (h : IsPair (X := D) (D := X) u x y) :
    IsPair (X := X) (D := D) (swapMap u) y x := by
  obtain ⟨a, b, rfl, hx, hy⟩ := h
  exact ⟨b, a, (swapMap_toHom _).trans (moveTensor_ofPair (P := swapObj X D i j P)
    (Q := swapObj X D i j Q) a b), hy, hx⟩

theorem IsPairWord.swap (h : IsPairWord (X := D) (D := X) p q w x y) :
    IsPairWord (X := X) (D := D) (swapHom p) (swapHom q) (mapFun (swapTwoFun X D i j) w) y x := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨_, mapFun_cell _ _, hu.swap⟩

end

theorem swapMap_tensorLeft (T : (relativeProduct D X).hom l i) {P Q : (relativeProduct D X).hom i j}
    {p q : P ⟶ Q} (u : p ⟶ q) :
    GrayCategories.cell (swapMap ((((relativeProduct D X).left T).map P Q).map u)) =
      GrayCategories.cell ((((relativeProduct X D).left (swapObj X D l i T)).map _ _).map
        (swapMap u)) :=
  congrArg GrayCategories.cell (swapMap_map (EquivariantFun.tensorLeft X (Pair.snd T) j)
      (EquivariantFun.tensorLeft D (Pair.fst T) j) u)

theorem swapMap_tensorRight (T : (relativeProduct D X).hom j l)
    {P Q : (relativeProduct D X).hom i j} {p q : P ⟶ Q} (u : p ⟶ q) :
    GrayCategories.cell (swapMap ((((relativeProduct D X).right T).map P Q).map u)) =
      GrayCategories.cell ((((relativeProduct X D).right (swapObj X D j l T)).map _ _).map
        (swapMap u)) :=
  congrArg GrayCategories.cell (swapMap_map (EquivariantFun.tensorRight X i (Pair.snd T))
      (EquivariantFun.tensorRight D i (Pair.fst T)) u)

theorem swapMap_interchange {P P' : (relativeProduct D X).hom i j}
    {Q Q' : (relativeProduct D X).hom j l} (p : P ⟶ P') (q : Q ⟶ Q') :
    swapMap ((relativeProduct D X).interchange p q).hom =
      ((relativeProduct X D).interchange (swapHom p) (swapHom q)).hom :=
  IsPair.eq (X := X) (D := D) (isPair_interchange (X := D) (D := X) p q).swap
    (isPair_interchange (X := X) (D := D) (swapHom p) (swapHom q))

variable (X D) in
/-- **The exchange of the factors** of a relative tensor product. -/
noncomputable def swap : LinearGrayCat.Functor (relativeProduct D X) (relativeProduct X D) where
  obj := swapObj X D
  fn := swapTwoFun X D
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left P _ _ := GrayCategories.heq_functor rfl rfl fun α => swapMap_tensorLeft P α
  fn_right Q _ _ := GrayCategories.heq_functor rfl rfl fun α => swapMap_tensorRight Q α
  fn_interchange p q := heq_of_eq (swapMap_interchange p q)

end FurtherProofs.RelativeProduct
