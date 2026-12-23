import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Associativity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Slide

/-!
# Passages between the factors of a relative tensor product

An object `e` of `E` acts on both factors of a relative tensor product, and the two actions are
isomorphic.  So `e` may pass from the first 1-morphism of a pair to the second.

## Main definitions

* `crossIso e f g`: the passage of `e` from the first 1-morphism of a pair to the second.

## Main results

* `crossIso_natural`, `crossIso_map`: the passages are natural in the 1-morphisms and in `e`.
* `crossIso_tensor`, `crossIso_unit`: they respect tensor products and the unit of `E`.
* `crossIso_whiskerLeft`, `crossIso_whiskerRight`: they respect composition of pairs.
* `crossIso_mapTwo`: they are natural in equivariant 2-functors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct)
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l : ι} {O P Q R : (relativeProduct X D).hom i j}

/-- The exchange of the actions of an object of `E` through the two factors. -/
noncomputable def balanceAt (P : (relativeProduct X D).hom i j) (e : E) :
    (act (firstProduct X D) P e : P ⟶ P) ≅ act (secondProduct X D) P e :=
  (EquivariantFun.balance X D i j).iso P e

theorem word_balanceAt (P : (relativeProduct X D).hom i j) (e : E) :
    IsTensorWord (act (firstProduct X D) P e) (act (secondProduct X D) P e)
      (cell (balanceAt P e).hom) e 1 1 := EquivariantFun.word_balance P e

section

variable {f f' f'' : Pair.fst P ⟶ Pair.fst Q} {g g' g'' : Pair.snd P ⟶ Pair.snd Q}

theorem word_pairMap (a : f ⟶ f') (b : g ⟶ g') :
    IsPairWord (pairHom f g) (pairHom f' g') (cell (pairMap a b)) (cell a) (cell b) :=
  (isPair_pairMap a b).word

theorem pairMap_id : pairMap (𝟙 f) (𝟙 g) = 𝟙 (pairHom f g) := rfl

end

variable (e : E)

section

variable (f : Pair.fst P ⟶ Pair.fst Q) (g : Pair.snd P ⟶ Pair.snd Q)

theorem first_comp :
    act (firstProduct X D) P e ≫ pairHom f g = pairHom (act X (Pair.fst P) e ≫ f) g :=
  pairHom_eq (congrArg (· ≫ f) (fst_act_first P e)) (id_comp_of_eq_id (snd_act_first P e))

theorem second_comp :
    act (secondProduct X D) P e ≫ pairHom f g = pairHom f (act D (Pair.snd P) e ≫ g) :=
  pairHom_eq (id_comp_of_eq_id (fst_act_second P e)) (congrArg (· ≫ g) (snd_act_second P e))

/-- An object of `E` passes the second 1-morphism of a pair. -/
noncomputable def passSecond :
    pairHom f (act D (Pair.snd P) e ≫ g) ≅ pairHom f (g ≫ act D (Pair.snd Q) e) :=
  pairIso (p := pairHom f (act D (Pair.snd P) e ≫ g)) (q := pairHom f (g ≫ act D (Pair.snd Q) e))
    (Iso.refl _) (pass D e g)

theorem word_passSecond : IsPairWord (pairHom f (act D (Pair.snd P) e ≫ g))
    (pairHom f (g ≫ act D (Pair.snd Q) e)) (cell (passSecond e f g).hom) 1
    (cell (pass D e g).hom) :=
  (isPair_pairIso (p := pairHom f (act D (Pair.snd P) e ≫ g))
    (q := pairHom f (g ≫ act D (Pair.snd Q) e)) (Iso.refl _)
      (pass D e g)).word.congr rfl (cell_id _) rfl

/-- An object of `E` passes from the first factor to the second. -/
noncomputable def crossIso :
    pairHom (act X (Pair.fst P) e ≫ f) g ≅ pairHom f (g ≫ act D (Pair.snd Q) e) :=
  eqToIso (first_comp e f g).symm ≪≫ whiskerRightIso (balanceAt P e) (pairHom f g) ≪≫
    eqToIso (second_comp e f g) ≪≫ passSecond e f g

theorem word_crossIso : IsTensorWord (pairHom (act X (Pair.fst P) e ≫ f) g)
    (pairHom f (g ≫ act D (Pair.snd Q) e)) (cell (crossIso e f g).hom) e (cell (pass X e f).hom)
    (cell (pass D e g).hom) := by
  refine ((((word_balanceAt P e).whiskerRight (pairHom f g)).cast (first_comp e f g)
    (second_comp e f g)).comp (word_passSecond e f g)).congr ?_ ?_ ?_
  · rw [crossIso, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp, cell_comp,
      eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom, one_mul, one_mul]
    exact congrArg (· * _) (right_cell _ _)
  · rw [map_one, map_one, one_mul, mul_one]
    exact (congrArg (fun f => left f _) (fst_act_second P e)).trans (left_id_cell _)
  · rw [map_one, one_mul]

end

section

variable {f f' : Pair.fst P ⟶ Pair.fst Q} {g g' : Pair.snd P ⟶ Pair.snd Q}

/-- The passages are natural in the 1-morphisms. -/
theorem crossIso_natural (a : f ⟶ f') (b : g ⟶ g') :
    pairMap (act X (Pair.fst P) e ◁ a) b ≫ (crossIso e f' g').hom =
      (crossIso e f g).hom ≫ pairMap a (b ▷ act D (Pair.snd Q) e) := by
  refine cell_injective ?_
  rw [cell_comp, cell_comp]
  refine ((word_pairMap _ _).comp_tensor (word_crossIso e f' g')).eq
    ((word_crossIso e f g).comp (word_pairMap _ _)) ?_ ?_
  · rw [← left_cell]
    exact pass_natural X e a
  · rw [← right_cell]
    exact pass_natural D e b

end

/-- The passages are natural in the object of `E`. -/
theorem crossIso_map {e e' : E} (s : e ⟶ e') (f : Pair.fst P ⟶ Pair.fst Q)
    (g : Pair.snd P ⟶ Pair.snd Q) :
    pairMap ((centralAct X (Pair.fst P)).map s ▷ f) (𝟙 g) ≫ (crossIso e' f g).hom =
      (crossIso e f g).hom ≫ pairMap (𝟙 f) (g ◁ (centralAct D (Pair.snd Q)).map s) := by
  refine cell_injective ?_
  rw [cell_comp, cell_comp]
  refine (((word_crossIso e f g).comp (word_pairMap _ _)).eq_of_moves
    ((word_pairMap _ _).comp_tensor (word_crossIso e' f g)) s ?_ ?_).symm
  · rw [cell_id, map_one, mul_one, ← right_cell]
    exact (actMap_pass X s f).symm
  · rw [cell_id, map_one, one_mul, ← left_cell]
    exact actMap_pass D s g

section

variable {x y : X.toGrayCat.hom i j}

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem pass_act_pass_act (e e' : E) (x : X.toGrayCat.hom i j) :
    cell (pass X e (act X x e')).hom * cell (pass X e' (act X x e)).hom = 1 := by
  have h := CoherentSections.mul_mul_eq (pass_act X e e' x)
    (cell (actTensor X x e' e).inv * cell (pass X e' (act X x e)).hom)
  rw [← mul_assoc (cell (actTensor X x e' e).hom), cell_hom_inv, one_mul, pass_act_inv,
    ← mul_assoc (actMap X x _), actMap_braiding, one_mul, cell_hom_inv] at h
  exact h

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem pass_pass (e e' : E) (p : x ⟶ y) :
    cell (pass X e (act X x e' ≫ p)).hom * right (act X y e) (cell (pass X e' p).hom) =
      left (act X x e) (cell (pass X e' p).hom) * right (act X y e') (cell (pass X e p).hom) *
        left p (cell (pass X e (act X y e')).hom) := by
  rw [← pass_natural, pass_comp, mul_assoc]

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem pass_tensor_braiding (e e' : E) (p : x ⟶ y) :
    right p (cell (actTensor X x e e').hom) * cell (pass X (tensorObj e e') p).hom *
        left p (actMap X y (BraidedCategory.braiding e e').hom) =
      cell (pass X e (act X x e' ≫ p)).hom * right (act X y e) (cell (pass X e' p).hom) *
        left p (cell (actTensor X y e' e).hom) := by
  rw [pass_tensor, pass_pass, mul_assoc, ← map_mul, ← pass_act, map_mul]
  simp only [mul_assoc]

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem braiding_pass_tensor (e e' : E) (p : x ⟶ y) :
    right p (actMap X x (BraidedCategory.braiding e e').hom) *
        (right p (cell (actTensor X x e' e).inv) * left (act X x e') (cell (pass X e p).hom) *
          cell (pass X e' (p ≫ act X y e)).hom * left p (cell (actTensor X y e e').hom)) =
      cell (pass X (tensorObj e e') p).hom := by
  calc _ = right p (actMap X x (BraidedCategory.braiding e e').hom *
          cell (actTensor X x e' e).inv) * left (act X x e') (cell (pass X e p).hom) *
        (right (act X y e) (cell (pass X e' p).hom) * left p (cell (pass X e' (act X y e)).hom)) *
        left p (cell (actTensor X y e e').hom) := by
        rw [pass_comp, map_mul]
        simp only [mul_assoc]
    _ = right p (cell (actTensor X x e e').inv) * (cell (pass X e (act X x e' ≫ p)).hom *
        right (act X y e) (cell (pass X e' p).hom)) * left p (cell (pass X e' (act X y e)).hom) *
        left p (cell (actTensor X y e e').hom) := by
        rw [← pass_act_inv, map_mul, pass_comp]
        simp only [mul_assoc]
    _ = right p (cell (actTensor X x e e').inv) * (left (act X x e) (cell (pass X e' p).hom) *
        right (act X y e') (cell (pass X e p).hom)) * left p (cell (pass X e (act X y e')).hom *
        cell (pass X e' (act X y e)).hom) * left p (cell (actTensor X y e e').hom) := by
        rw [pass_pass, map_mul]
        simp only [mul_assoc]
    _ = _ := by
        rw [pass_act_pass_act, map_one, mul_one, pass_tensor_inv, mul_assoc, ← map_mul,
          cell_inv_hom, map_one, mul_one]

end

section

variable (f : Pair.fst P ⟶ Pair.fst Q) (g : Pair.snd P ⟶ Pair.snd Q)

theorem word_mapFirst {f f' : Pair.fst P ⟶ Pair.fst Q} (a : f ⟶ f') (g : Pair.snd P ⟶ Pair.snd Q) :
    IsPairWord (pairHom f g) (pairHom f' g) (cell (pairMap a (𝟙 g))) (cell a) 1 :=
  (word_pairMap a (𝟙 g)).congr rfl rfl (cell_id g)

theorem word_mapSecond (f : Pair.fst P ⟶ Pair.fst Q) {g g' : Pair.snd P ⟶ Pair.snd Q} (b : g ⟶ g') :
    IsPairWord (pairHom f g) (pairHom f g') (cell (pairMap (𝟙 f) b)) 1 (cell b) :=
  (word_pairMap (𝟙 f) b).congr rfl (cell_id f) rfl

/-- The passage of a tensor product is the composite of the passages. -/
theorem crossIso_tensor (e e' : E) :
    cell (pairMap ((actTensor X (Pair.fst P) e e').hom ▷ f) (𝟙 g)) *
        cell (crossIso (tensorObj e e') f g).hom =
      cell (crossIso e (act X (Pair.fst P) e' ≫ f) g).hom *
        cell (crossIso e' f (g ≫ act D (Pair.snd Q) e)).hom *
          cell (pairMap (𝟙 f) (g ◁ (actTensor D (Pair.snd Q) e e').hom)) := by
  refine ((word_mapFirst _ g).comp_tensor (word_crossIso (tensorObj e e') f g)).eq_of_moves
    ((((word_crossIso e (act X (Pair.fst P) e' ≫ f) g).comp_tensor (word_crossIso e' f _)).comp
      ((word_mapSecond f _).cast
        (congrArg (pairHom f) (Bicategory.Strict.assoc _ _ _).symm) rfl)).cast
          (congrArg (pairHom · g) (Bicategory.Strict.assoc _ _ _).symm) rfl)
        (BraidedCategory.braiding e e').hom ?_ ?_
  · rw [map_one, mul_one, ← right_cell]
    exact pass_tensor_braiding e e' f
  · rw [map_one, one_mul, ← left_cell]
    exact braiding_pass_tensor e e' g

/-- The unit of `E` passes trivially. -/
theorem crossIso_unit :
    cell (pairMap ((actUnit X (Pair.fst P)).hom ▷ f) (𝟙 g)) *
        cell (crossIso (tensorUnit E) f g).hom =
      cell (pairMap (𝟙 f) (g ◁ (actUnit D (Pair.snd Q)).hom)) := by
  refine (((word_mapFirst _ g).comp_tensor (word_crossIso (tensorUnit E) f g)).cast
    (congrArg (pairHom · g) (Bicategory.Strict.id_comp _)) rfl).eq ((word_mapSecond f _).cast
      (congrArg (pairHom f) (Bicategory.Strict.comp_id _)) rfl).isTensorWord ?_ ?_
  · rw [one_mul, ← right_cell]
    exact pass_unit X f
  · rw [map_one, one_mul, ← left_cell, ← pass_unit, ← mul_assoc]
    exact ((congrArg (· * _) (map_inv_hom (right g) (actUnit D (Pair.snd P)))).trans
      (one_mul _)).symm

end

section

variable (f : Pair.fst P ⟶ Pair.fst Q) (g : Pair.snd P ⟶ Pair.snd Q)

theorem crossIso_whiskerLeft (o : O ⟶ P) :
    cell (pairMap ((pass X e (PairHom.fst o)).hom ▷ f) (𝟙 (PairHom.snd o ≫ g))) *
        left o (cell (crossIso e f g).hom) =
      cell (crossIso e (PairHom.fst o ≫ f) (PairHom.snd o ≫ g)).hom := by
  refine ((word_mapFirst _ (PairHom.snd o ≫ g)).comp_tensor
    (((word_crossIso e f g).whiskerLeft o).cast
      (congrArg (pairHom · (PairHom.snd o ≫ g)) (Bicategory.Strict.assoc _ _ _).symm)
      (congrArg (pairHom (PairHom.fst o ≫ f)) (Bicategory.Strict.assoc _ _ _).symm))).eq
        ((word_crossIso e (PairHom.fst o ≫ f) (PairHom.snd o ≫ g)).cast
          (congrArg (pairHom · (PairHom.snd o ≫ g)) (Bicategory.Strict.assoc _ _ _).symm) rfl) ?_ ?_
  · rw [← right_cell]
    exact (pass_comp X e _ _).symm
  · rw [map_one, one_mul]
    exact (pass_comp D e _ _).symm

theorem crossIso_whiskerRight (o : Q ⟶ R) :
    right o (cell (crossIso e f g).hom) *
        cell (pairMap (𝟙 (f ≫ PairHom.fst o)) (g ◁ (pass D e (PairHom.snd o)).hom)) =
      cell (crossIso e (f ≫ PairHom.fst o) (g ≫ PairHom.snd o)).hom := by
  refine ((((word_crossIso e f g).whiskerRight o).cast
    (congrArg (pairHom · (g ≫ PairHom.snd o)) (Bicategory.Strict.assoc _ _ _))
    (congrArg (pairHom (f ≫ PairHom.fst o)) (Bicategory.Strict.assoc _ _ _))).comp
      (word_mapSecond (f ≫ PairHom.fst o) _)).eq
        ((word_crossIso e (f ≫ PairHom.fst o) (g ≫ PairHom.snd o)).cast rfl
          (congrArg (pairHom (f ≫ PairHom.fst o)) (Bicategory.Strict.assoc _ _ _))) ?_ ?_
  · rw [map_one, mul_one]
    exact (pass_comp X e _ _).symm
  · rw [← left_cell]
    exact (pass_comp D e _ _).symm

end

section

variable {ι' : Type} {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E']
  [MonoidalCategory E'] [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {Y C : CentralCat.{w, u} k ι' E'} {i' j' : ι'} (F : EquivariantFun t X Y i j i' j')
  (G : EquivariantFun t D C i j i' j')

/-- The passages are natural in equivariant 2-functors. -/
theorem crossIso_mapTwo (f : Pair.fst P ⟶ Pair.fst Q) (g : Pair.snd P ⟶ Pair.snd Q) :
    cell (pairMap (P := pairObj F G P) (Q := pairObj F G Q)
          ((F.iso (Pair.fst P) e).hom ▷ (F.fn.map _ _).obj f) (𝟙 ((G.fn.map _ _).obj g))) *
        cell (crossIso (P := pairObj F G P) (Q := pairObj F G Q) (t.obj e)
          ((F.fn.map _ _).obj f) ((G.fn.map _ _).obj g)).hom =
      mapFun (pairFun F G) (cell (crossIso e f g).hom) *
        cell (pairMap (P := pairObj F G P) (Q := pairObj F G Q) (𝟙 ((F.fn.map _ _).obj f))
          ((G.fn.map _ _).obj g ◁ (G.iso (Pair.snd Q) e).hom)) := by
  refine ((word_mapFirst (P := pairObj F G P) (Q := pairObj F G Q) _ _).comp_tensor
    (word_crossIso (P := pairObj F G P) (Q := pairObj F G Q) (t.obj e) _ _)).eq
    ((((word_crossIso e f g).mapTwo F G).cast
      (congrArg (pairHom (P := pairObj F G P) (Q := pairObj F G Q) · ((G.fn.map _ _).obj g))
        (F.fn.map_comp _ _))
      (congrArg (pairHom (P := pairObj F G P) (Q := pairObj F G Q) ((F.fn.map _ _).obj f))
        (G.fn.map_comp _ _))).comp
      (word_mapSecond (P := pairObj F G P) (Q := pairObj F G Q) _ _)) ?_ ?_
  · rw [map_one, mul_one]
    exact (congrArg (· * _) (right_cell _ _).symm).trans (F.passage e f).symm
  · rw [map_one, one_mul]
    refine Eq.symm ((congrArg₂ (· * ·) (G.inv_pass e g) (left_cell _ _).symm).trans
      ((mul_assoc _ _ _).trans ?_))
    exact (congrArg (_ * ·) (map_inv_hom (left ((G.fn.map _ _).obj g))
      (G.iso (Pair.snd Q) e))).trans (mul_one _)

end

end FurtherProofs.RelativeProduct
