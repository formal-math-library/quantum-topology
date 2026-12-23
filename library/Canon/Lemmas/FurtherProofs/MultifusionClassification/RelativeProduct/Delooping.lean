/-
Relative tensor products with deloopings are base changes.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Leg

/-!
# Relative tensor products with deloopings

A linear Gray monoid over `E'` is a delooping of `E'` if it has one object and its endomorphisms are
the objects of `E'`.  The relative tensor product of `X` with a delooping along `t : E ⥤ E'` is the
base change of `X` along `t`.

* `IsDelooping`: deloopings.
* `bijective_toHom`: 2-morphisms to a 1-morphism with a universal 2-morphism in the second factor.
* `isTensor_coefficientMap`: 2-morphisms with coefficients are pure tensors.
* `isBaseChange_leg`: the base change.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct restricted IsBaseChange IsUniversalArrow coefficientMap
  valueActIso)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {i j : ι}

section Universal

variable [IsAlgClosed k] [IsMultifusion k E] {X D : CentralCat.{w, u} k ι E}

/-- Universal 2-morphisms with coefficients are classified by isomorphisms. -/
theorem isIso_classify {d d' : D.toGrayCat.hom i j} {g g' : d ⟶ d'} {a : E}
    {b : act D d a ≫ g ⟶ g'}
    (hb : ∀ e, Function.Bijective fun s : e ⟶ a => (centralAct D d).map s ▷ g ≫ b) :
    IsIso (classify D b) := by
  have h (e : E) (s : e ⟶ a) : s ≫ classify D b = classify D ((centralAct D d).map s ▷ g ≫ b) :=
    classify_unique (by
      rw [CategoryTheory.Functor.map_comp, comp_whiskerRight, Category.assoc,
        whiskerRight_classify])
  have h' (e : E) : Function.Bijective fun s : e ⟶ a => s ≫ classify D b :=
    (funext (h e) : _ = _) ▸ (Equiv.bijective _).comp (hb e)
  obtain ⟨s, hs⟩ := (h' _).2 (𝟙 _)
  refine ⟨s, (h' _).1 ?_, hs⟩
  simp only at hs ⊢
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- The 2-morphisms of a relative tensor product are given by a universal 2-morphism. -/
theorem bijective_toHom {P Q : Pair X D i j} {p q : PairHom P Q} {a : E}
    {b : act D P.snd a ≫ p.snd ⟶ q.snd}
    (hb : ∀ e, Function.Bijective fun s : e ⟶ a => (centralAct D P.snd).map s ▷ p.snd ≫ b) :
    Function.Bijective fun η : p.fst ⟶ q.fst ≫ act X Q.fst a => (PureTensor.mk a η b).toHom := by
  have := isIso_classify hb
  exact (whiskerLeftIso q.fst ((centralAct X _).mapIso (asIso (classify D b)))).homToEquiv.bijective

end Universal

variable {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] (X : CentralCat.{w, u} k ι E) (t : E ⥤ E') [t.Braided] [t.Additive]
  [t.Linear k]

theorem cell_coefficientMap {Y : CentralCat.{w, u} k ι E'} (Φ : X ⟶ restricted t Y)
    {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} {a : E} {s : E'} (ε : t.obj a ⟶ s)
    (η : f ⟶ g ≫ act X y a) : cell (coefficientMap Φ ε η) =
      cell ((((under Φ).fn i j).map x y).map η) * left ((((under Φ).fn i j).map x y).obj g)
        (value Φ y a * actMap Y ((under Φ).obj i j y) ε) :=
  (cell_comp _ _).trans (congrArg (_ * ·) ((cell_comp _ _).trans
    ((congrArg₂ (· * ·) (cell_eqToHom _) (left_cell _ _).symm).trans
      ((one_mul _).trans (congrArg (left _) (cell_comp _ _))))))

/-- Composition with equalities of the ends is bijective. -/
theorem bijective_eqToHom_comp {C : Type*} [Category* C] {x x' y y' : C} (h : x' = x)
    (h' : y = y') : Function.Bijective fun θ : x ⟶ y => eqToHom h ≫ θ ≫ eqToHom h' := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Function.bijective_id

theorem cell_eqToHom_comp_comp {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b}
    (h : f' = f) (h' : g = g') (θ : f ⟶ g) : cell (eqToHom h ≫ θ ≫ eqToHom h') = cell θ := by
  rw [cell_comp, cell_comp, cell_eqToHom, cell_eqToHom, one_mul, mul_one]

variable {κ : Type} (V : CentralCat.{w, u} k κ E')

/-- A linear Gray monoid over `E'` with one object, whose endomorphisms are the objects of `E'`. -/
structure IsDelooping : Prop where
  /-- It has one object. -/
  subsingleton (i j : κ) : Subsingleton (V.toGrayCat.hom i j)
  /-- Its endomorphisms are the objects of `E'`. -/
  isEquivalence (i : κ) : (V.central.fn i).IsEquivalence

/-- A linear Gray monoid over `E'` with the completion of a delooping: the endomorphisms of its unit
are the objects of `E'`, and all objects are retracts of the unit. -/
structure IsCompletedDelooping : Prop where
  /-- The endomorphisms of the unit are the objects of `E'`. -/
  isEquivalence (i : κ) : (V.central.fn i).IsEquivalence
  /-- All objects are retracts of the unit. -/
  exists_retract (i : κ) (d : V.toGrayCat.hom i i) : ∃ (l : d ⟶ V.toGrayCat.unit i)
    (r : V.toGrayCat.unit i ⟶ d), Nonempty (Retract (𝟙 d) (l ≫ r))

variable {V}

theorem IsDelooping.isCompletedDelooping (hV : IsDelooping V) : IsCompletedDelooping V where
  isEquivalence := hV.isEquivalence
  exists_retract i d := by
    have := hV.subsingleton i i
    obtain rfl := Subsingleton.elim d (V.toGrayCat.unit i)
    exact ⟨𝟙 _, 𝟙 _, ⟨Retract.ofIso (λ_ _).symm⟩⟩

variable [Subsingleton κ] (c : ι → κ) (hV : IsCompletedDelooping V)

include hV in
theorem IsCompletedDelooping.isEquivalence_centralAct (i j : κ) :
    (centralAct V (unitAt V.toGrayCat i j)).IsEquivalence := by
  obtain rfl := Subsingleton.elim i j
  have := hV.isEquivalence i
  change (centralAct V (V.toGrayCat.unit i)).IsEquivalence
  rw [centralAct, actRight_unit]
  infer_instance

include hV in
theorem IsCompletedDelooping.exists_retract_unitAt (i j : κ) (d : V.toGrayCat.hom i j) :
    ∃ (l : d ⟶ unitAt V.toGrayCat i j) (r : unitAt V.toGrayCat i j ⟶ d),
      Nonempty (Retract (𝟙 d) (l ≫ r)) := by
  obtain rfl := Subsingleton.elim i j
  exact hV.exists_retract i d

variable [IsAlgClosed k] [IsMultifusion k E]

/-- The 2-morphisms with coefficients between values are pure tensors. -/
theorem isTensor_coefficientMap {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} {a : E} {s : E'}
    (ε : t.obj a ⟶ s) (η : f ⟶ g ≫ act X y a) :
    IsTensor (D := restricted t (V.reindex c)) (p := firstHom c (restricted t V) f)
      (q := firstHom c (restricted t V) g ≫
        act (productOver X t (V.reindex c)) (firstObj c X (restricted t V) i j y) s)
      (coefficientMap (leg X t c V) ε η) a (cell η)
      (actMap V (unitAt V.toGrayCat (c i) (c j)) ε) := by
  refine IsTensorWord.isTensor ((((isPair_legFunctor X t c V η).word.cast rfl
    (firstHom_comp c (restricted t V) _ _)).comp_tensor (((word_actRight_balance X t c V a y).comp
      ((word_productMap X (D := restricted t (V.reindex c)) (V.reindex c).central i ε).actRight
        (firstObj c X (restricted t V) i j y))).whiskerLeft (firstHom c (restricted t V) g))).congr
          ?_ ?_ ?_)
  · refine Eq.trans ?_ (cell_coefficientMap X t (leg X t c V) ε η).symm
    rw [value_eq, actMap_eq]
    rfl
  · simp only [map_one, mul_one]
  · rw [map_one]
    have h : cell (pass (restricted t V) a (𝟙 (unitAt V.toGrayCat (c i) (c j)))).hom = 1 :=
      pass_id _ _ _
    have h' : left (𝟙 (unitAt V.toGrayCat (c i) (c j)))
        (actMap V (unitAt V.toGrayCat (c i) (c j)) ε) =
          actMap V (unitAt V.toGrayCat (c i) (c j)) ε := left_id_cell _
    refine (one_mul _).trans ((congrArg₂ (fun b c => right _ b * left _ c) h
      ((one_mul _).trans (actMap_eq V _ ε).symm)).trans ?_)
    exact (congrArg (· * _) (map_one _)).trans ((one_mul _).trans h')

include hV

theorem bijective_coefficientMap {x y : X.toGrayCat.hom i j} (f g : x ⟶ y) {a : E} {s : E'}
    (ε : t.obj a ⟶ s) (hε : IsUniversalArrow t ε) :
    Function.Bijective (coefficientMap (leg X t c V) (f := f) (g := g) ε) := by
  let V' := restricted t (V.reindex c)
  let F := centralAct V (unitAt V.toGrayCat (c i) (c j))
  have : F.IsEquivalence := hV.isEquivalence_centralAct (c i) (c j)
  let P := firstObj c X (restricted t V) i j x
  let Q := firstObj c X (restricted t V) i j y
  let p : P ⟶ Q := firstHom c (restricted t V) f
  let q : P ⟶ Q := firstHom c (restricted t V) g ≫ act (productOver X t (V.reindex c)) Q s
  have e₁ : g ≫ act X y a = PairHom.fst q ≫ act X y a :=
    congrArg (· ≫ act X y a) ((congrArg (g ≫ ·) (fst_actRight (D := V') Q _)).trans
      (Bicategory.Strict.comp_id g)).symm
  have e₂ : F.obj s = PairHom.snd q :=
    ((congrArg (𝟙 _ ≫ ·) (snd_actRight (D := V') Q _)).trans (Bicategory.Strict.id_comp _)).symm
  have e₃ (e : E) : act V' (Pair.snd P) e ≫ PairHom.snd p = F.obj (t.obj e) :=
    Bicategory.Strict.comp_id _
  have h {e : E} (θ : F.obj (t.obj e) ⟶ F.obj s) : cell (eqToHom (e₃ e) ≫ θ ≫ eqToHom e₂) =
      cell θ := cell_eqToHom_comp_comp _ _ θ
  have hb (e : E) : Function.Bijective fun s' : e ⟶ a =>
      (centralAct V' (Pair.snd P)).map s' ▷ PairHom.snd p ≫
        eqToHom (e₃ a) ≫ F.map ε ≫ eqToHom e₂ := by
    have h' (s' : e ⟶ a) : (centralAct V' (Pair.snd P)).map s' ▷ PairHom.snd p ≫
        eqToHom (e₃ a) ≫ F.map ε ≫ eqToHom e₂ =
          eqToHom (e₃ e) ≫ F.map (t.map s' ≫ ε) ≫ eqToHom e₂ :=
      cell_injective ((cell_comp _ _).trans ((congrArg₂ (· * ·) ((right_cell _ _).symm.trans
        (right_id_cell _)) (h _)).trans
          ((actMap_comp V (unitAt V.toGrayCat (c i) (c j)) _ ε).symm.trans (h _).symm)))
    refine (funext h' : _ = _) ▸ (bijective_eqToHom_comp _ _).comp
      ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective.comp (hε e))
  have h' : coefficientMap (leg X t c V) (f := f) (g := g) ε = (fun η => (PureTensor.mk (p := p)
      (q := q) a η (eqToHom (e₃ a) ≫ F.map ε ≫ eqToHom e₂)).toHom) ∘ (fun η => η ≫ eqToHom e₁) :=
    funext fun η => (isTensor_coefficientMap X t c ε η).eq ⟨_, _, rfl,
      (cell_comp _ _).trans ((congrArg (_ * ·) (cell_eqToHom _)).trans (mul_one _)), h _⟩
  rw [h']
  exact (bijective_toHom hb).comp (eqToIso e₁).homToEquiv.bijective

/-- The objects of the product with a completed delooping are retracts of values. -/
theorem exists_retract_leg {i j : ι} (P : (productOver X t (V.reindex c)).toGrayCat.hom i j) :
    ∃ (x : X.toGrayCat.hom i j) (l : P ⟶ (leg X t c V).functor.obj i j x)
      (r : (show (productOver X t (V.reindex c)).toGrayCat.hom i j from
        (leg X t c V).functor.obj i j x) ⟶ P), Nonempty (Retract (𝟙 P) (l ≫ r)) := by
  let V' := restricted t (V.reindex c)
  obtain ⟨l, r, ⟨h⟩⟩ := hV.exists_retract_unitAt (c i) (c j) (Pair.snd (D := V') P)
  let x := Pair.fst (D := V') P
  exact ⟨x, PairHom.mk (D := V') (P := P) (Q := firstObj c X (restricted t V) i j x) (𝟙 x) l,
    PairHom.mk (D := V') (P := firstObj c X (restricted t V) i j x) (Q := P) (𝟙 x) r,
    ⟨pairRetract (D := V') (Retract.ofIso (λ_ _).symm) h⟩⟩

/-- **The relative tensor product with a completed delooping is a base change.** -/
theorem isBaseChange_leg : IsBaseChange (leg X t c V) where
  bijective f g _ _ ε hε := bijective_coefficientMap X t c hV f g ε hε
  exists_retract {i j x y} h := by
    let V' := restricted t (V.reindex c)
    let F := centralAct V (unitAt V.toGrayCat (c i) (c j))
    have : F.IsEquivalence := hV.isEquivalence_centralAct (c i) (c j)
    let Q := firstObj c X (restricted t V) i j y
    let f : x ⟶ y := PairHom.fst (D := V') h
    let d := PairHom.snd (D := V') h
    have e₁ : f = f ≫ PairHom.fst (D := V')
        (act (productOver X t (V.reindex c)) Q (F.objPreimage d)) :=
      ((congrArg (f ≫ ·) (fst_actRight (D := V') Q _)).trans (Bicategory.Strict.comp_id f)).symm
    have e₂ : F.obj (F.objPreimage d) = 𝟙 _ ≫ PairHom.snd (D := V')
        (act (productOver X t (V.reindex c)) Q (F.objPreimage d)) :=
      ((congrArg (𝟙 _ ≫ ·) (snd_actRight (D := V') Q _)).trans (Bicategory.Strict.id_comp _)).symm
    exact ⟨f, F.objPreimage d, ⟨Retract.ofIso (pairIso (D := V') (eqToIso e₁)
      ((F.objObjPreimageIso d).symm ≪≫ eqToIso e₂))⟩⟩
  generates i j P := by
    obtain ⟨x, l, r, ⟨h⟩⟩ := exists_retract_leg X t c hV P
    exact ⟨1, fun _ => x, fun _ => l, fun _ => r, fun _ => h.i, fun _ => h.r,
      (Fin.sum_univ_one _).trans h.retract⟩

end FurtherProofs.RelativeProduct
