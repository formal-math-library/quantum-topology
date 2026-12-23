import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Balance

/-!
# Exchanging coefficients in a relative tensor product

Let `X` and `D` be linear Gray categories over a braided multifusion category `E`.  In their
relative tensor product an object of `E` passes from one factor to the other: the pairs `(f ≫ e, g)`
and `(f, e ≫ g)` of 1-morphisms are isomorphic.

## Main definitions

* `pairHom f g`, `pairMap a b`: the pairs of 1-morphisms and of 2-morphisms.
* `slide e f g`: the exchange, the pure tensor with coefficient `e` and identities.

## Main results

* `isIso_slide`: the exchange is invertible.
* `slide_natural_left`, `slide_natural_right`, `slide_mul`: it is natural and multiplicative.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj)
open MultifusionClassification (centralAct restricted)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The action of a product on an algebra: the multiplication of the values of the algebra. -/
noncomputable abbrev actMul (X : CentralCat.{w, u} k ι E) {i j : ι} (x : X.toGrayCat.hom i j)
    {A : E} (q : tensorObj A A ⟶ A) : act X x A ≫ act X x A ⟶ act X x A :=
  Functor.LaxMonoidal.μ (centralAct X x) A A ≫ (centralAct X x).map q

theorem cell_actMul (X : CentralCat.{w, u} k ι E) {i j : ι} (x : X.toGrayCat.hom i j) {A : E}
    (q : tensorObj A A ⟶ A) : cell (actMul X x q) = cell (actTensor X x A A).hom * actMap X x q :=
  cell_comp _ _

theorem isIso_of_cell {B : LinearTwoCat.{w, u} k} {x y : B} {p q p' q' : x ⟶ y} (hp : p = p')
    (hq : q = q') {a : p ⟶ q} {a' : p' ⟶ q'} [IsIso a'] (h : cell a = cell a') : IsIso a := by
  subst hp hq
  rwa [cell_injective h]

variable [IsAlgClosed k] [IsMultifusion k E]

variable {X D : CentralCat.{w, u} k ι E} {i j : ι} {P Q : (relativeProduct X D).hom i j}

/-- The pair of two 1-morphisms. -/
abbrev pairHom (f : Pair.fst P ⟶ Pair.fst Q) (g : Pair.snd P ⟶ Pair.snd Q) : P ⟶ Q :=
  PairHom.mk (P := P) (Q := Q) f g

theorem pairHom_eq {p : P ⟶ Q} {f : Pair.fst P ⟶ Pair.fst Q} {g : Pair.snd P ⟶ Pair.snd Q}
    (h : PairHom.fst p = f) (h' : PairHom.snd p = g) : p = pairHom f g :=
  congrArg₂ (PairHom.mk (P := P) (Q := Q)) h h'

/-! ### Pairs of 2-morphisms -/

section

variable {f f' f'' : Pair.fst P ⟶ Pair.fst Q} {g g' g'' : Pair.snd P ⟶ Pair.snd Q}

/-- The pair of two 2-morphisms. -/
noncomputable abbrev pairMap (a : f ⟶ f') (b : g ⟶ g') : pairHom f g ⟶ pairHom f' g' :=
  (PureTensor.ofPair (p := pairHom f g) (q := pairHom f' g') a b).toHom

theorem isPair_pairMap (a : f ⟶ f') (b : g ⟶ g') : IsPair (pairMap a b) (cell a) (cell b) :=
  ⟨a, b, rfl, rfl, rfl⟩

theorem pairMap_comp (a : f ⟶ f') (b : g ⟶ g') (a' : f' ⟶ f'') (b' : g' ⟶ g'') :
    pairMap (a ≫ a') (b ≫ b') = pairMap a b ≫ pairMap a' b' :=
  (isPair_pairMap _ _).eq (((isPair_pairMap a b).comp (isPair_pairMap a' b')).congr
    (cell_comp _ _).symm (cell_comp _ _).symm)

theorem pairMap_exchange (a : f ⟶ f') (b : g ⟶ g') :
    pairMap a (𝟙 g) ≫ pairMap (𝟙 f') b = pairMap (𝟙 f) b ≫ pairMap a (𝟙 g') :=
  (pairMap_comp _ _ _ _).symm.trans ((congrArg₂ pairMap ((Category.comp_id _).trans
    (Category.id_comp _).symm) ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      (pairMap_comp _ _ _ _))

theorem pairMap_snd (f : Pair.fst P ⟶ Pair.fst Q) (b : g ⟶ g') (b' : g' ⟶ g'') :
    pairMap (𝟙 f) b ≫ pairMap (𝟙 f) b' = pairMap (𝟙 f) (b ≫ b') :=
  (pairMap_comp _ _ _ _).symm.trans (congrArg (pairMap · _) (Category.comp_id _))

end

/-! ### The exchange -/

variable (e : E) (f : Pair.fst P ⟶ Pair.fst Q) (g : Pair.snd P ⟶ Pair.snd Q)

/-- The exchange of an object of `E` between the two factors. -/
noncomputable def slide :
    pairHom (f ≫ act X (Pair.fst Q) e) g ⟶ pairHom f (act D (Pair.snd P) e ≫ g) :=
  (PureTensor.mk (p := pairHom (f ≫ act X (Pair.fst Q) e) g)
    (q := pairHom f (act D (Pair.snd P) e ≫ g)) e (𝟙 _) (𝟙 _)).toHom

theorem isTensor_slide : IsTensor (slide e f g) e 1 1 := ⟨_, _, rfl, cell_id _, cell_id _⟩

section

variable {f g} {f' : Pair.fst P ⟶ Pair.fst Q} {g' : Pair.snd P ⟶ Pair.snd Q}

theorem slide_natural_left (a : f ⟶ f') (g : Pair.snd P ⟶ Pair.snd Q) :
    pairMap (a ▷ act X (Pair.fst Q) e) (𝟙 g) ≫ slide e f' g = slide e f g ≫ pairMap a (𝟙 _) := by
  refine ((isPair_pairMap _ _).comp_tensor (isTensor_slide e f' g)).eq_of
    ((isTensor_slide e f g).comp (isPair_pairMap _ _)) ?_ ?_
  · rw [mul_one, one_mul, right_cell]
  · rw [cell_id, cell_id, map_one]

theorem slide_natural_right (f : Pair.fst P ⟶ Pair.fst Q) (b : g ⟶ g') :
    pairMap (𝟙 _) b ≫ slide e f g' = slide e f g ≫ pairMap (𝟙 f) (act D (Pair.snd P) e ◁ b) := by
  refine ((isPair_pairMap _ _).comp_tensor (isTensor_slide e f g')).eq_of
    ((isTensor_slide e f g).comp (isPair_pairMap _ _)) ?_ ?_
  · rw [cell_id, cell_id, map_one]
  · rw [mul_one, one_mul, left_cell]

end

theorem slide_mul {A : E} (q : tensorObj A A ⟶ A) :
    pairMap ((α_ f _ _).hom ≫ f ◁ actMul X (Pair.fst Q) q) (𝟙 g) ≫ slide A f g =
      slide A (f ≫ act X (Pair.fst Q) A) g ≫ slide A f (act D (Pair.snd P) A ≫ g) ≫
        pairMap (𝟙 f) ((α_ _ _ _).inv ≫ actMul D (Pair.snd P) q ▷ g) := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (IsTensor.eq_of_moves (((isTensor_slide A _ g).comp_tensor (isTensor_slide A f _)).comp
    (isPair_pairMap _ _)) ((isPair_pairMap _ _).comp_tensor (isTensor_slide A f g)) q ?_ ?_).symm
  · rw [cell_comp, cell_associator_hom, ← left_cell, cell_actMul, cell_id, map_one, map_one]
    simp only [one_mul, mul_one, map_mul]
  · rw [cell_comp, cell_associator_inv, ← right_cell, cell_actMul, cell_id, map_one]
    simp only [one_mul, mul_one]
    rw [← map_mul, ← mul_assoc, cell_inv_hom, one_mul]

section

variable (R : (relativeProduct X D).hom i j)

theorem actRight_firstValue : ((relativeProduct X D).actRight R).obj (firstValue X D i e) =
    pairHom (act X (Pair.fst R) e) (𝟙 (Pair.snd R)) :=
  pairHom_eq (fst_castEnd _ _) ((snd_castEnd _ _).trans ((congrArg (castEnd _).obj
    ((D.toGrayCat.right (Pair.snd R)).map_id _)).trans (castEnd_id _)))

theorem actRight_secondValue : ((relativeProduct X D).actRight R).obj (secondValue X D i e) =
    pairHom (𝟙 (Pair.fst R)) (act D (Pair.snd R) e) :=
  pairHom_eq (fst_actRight R _) (snd_actRight R _)

end

theorem isIso_slide : IsIso (slide e f g) := by
  let R : (relativeProduct X D).hom i j := Pair.mk (X := X) (D := D) (Pair.fst Q) (Pair.snd P)
  let F : P ⟶ R := pairHom f (𝟙 _)
  let G : R ⟶ Q := pairHom (𝟙 _) g
  have hp : F ≫ ((relativeProduct X D).actRight R).obj (firstValue X D i e) ≫ G =
      pairHom (f ≫ act X (Pair.fst Q) e) g := by
    rw [actRight_firstValue]
    exact pairHom_eq (congrArg (f ≫ ·) (Bicategory.Strict.comp_id _))
      ((Bicategory.Strict.id_comp _).trans (Bicategory.Strict.id_comp _))
  have hq : F ≫ ((relativeProduct X D).actRight R).obj (secondValue X D i e) ≫ G =
      pairHom f (act D (Pair.snd P) e ≫ g) := by
    rw [actRight_secondValue]
    exact pairHom_eq ((congrArg (f ≫ ·) (Bicategory.Strict.comp_id _)).trans
      (Bicategory.Strict.comp_id _)) (Bicategory.Strict.id_comp _)
  have h := ((((word_balance X D i e).actRight R).whiskerRight G).whiskerLeft F).cast hp hq
  have h' : IsTensorWord (X := X) (D := D) _ _ (cell (slide e f g)) e 1 1 :=
    ⟨_, rfl, isTensor_slide e f g⟩
  have h₁ := Functor.map_isIso ((relativeProduct X D).actRight R) (balance X D i e)
  refine isIso_of_cell hp.symm hq.symm
    (a' := F ◁ ((relativeProduct X D).actRight R).map (balance X D i e) ▷ G)
    ((h'.eq h ?_ ?_).trans ?_)
  · rw [map_one, map_one, one_mul]
    exact ((congrArg _ ((congrArg _ (pass_id X e _)).trans (map_one _))).trans (map_one _)).symm
  · rw [map_one, map_one, map_one, mul_one]
    exact ((congrArg _ (pass_id D e _)).trans (map_one _)).symm
  · exact (congrArg (left F) (congrArg (right G) (cell_castEnd _ _))).symm.trans
      ((congrArg (left F) (right_cell G _)).trans (left_cell F _))

/-- The exchange of an object of `E` between the two factors, as an isomorphism. -/
noncomputable def slideIso :
    pairHom (f ≫ act X (Pair.fst Q) e) g ≅ pairHom f (act D (Pair.snd P) e ≫ g) :=
  @asIso _ _ _ _ (slide e f g) (isIso_slide e f g)

end FurtherProofs.RelativeProduct
