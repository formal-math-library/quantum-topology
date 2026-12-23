import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.WordPairs

/-!
# Central functors to relative tensor products

A central functor to the second factor of a relative tensor product gives one to the product.

## Main definitions

* `productCentral X J`: the central functor.
-/

universe w u v v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)
open MultifusionClassification (centralAct)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι}

section Classify

variable {d d' : D.toGrayCat.hom i j} {e : E} {g g' : d ⟶ d'}

theorem whiskerRight_classify (b : act D d e ≫ g ⟶ g') :
    (centralAct D d).map (classify D b) ▷ g ≫ eval D g g' = b := by
  refine cell_injective ?_
  rw [cell_comp, ← right_cell]
  exact classify_eval D b

theorem classify_unique {b : act D d e ≫ g ⟶ g'} {s : e ⟶ homObject D g g'}
    (h : (centralAct D d).map s ▷ g ≫ eval D g g' = b) : s = classify D b := by
  refine eq_classify D ?_
  rw [← h, cell_comp, ← right_cell]
  rfl

theorem classify_add (b b' : act D d e ≫ g ⟶ g') :
    classify D (b + b') = classify D b + classify D b' := by
  refine (classify_unique ?_).symm
  rw [(centralAct D d).map_add, LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp,
    whiskerRight_classify, whiskerRight_classify]

theorem classify_smul (r : k) (b : act D d e ≫ g ⟶ g') :
    classify D (r • b) = r • classify D b := by
  refine (classify_unique ?_).symm
  rw [(centralAct D d).map_smul, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
    whiskerRight_classify]

end Classify

variable (X) in
/-- An endomorphism of a unit of the second factor as one of the unit of the product. -/
def secondHom (z : D.toGrayCat.EndUnit i) : (relativeProduct X D).EndUnit i :=
  PairHom.mk (P := Pair.unit X D i) (Q := Pair.unit X D i) (𝟙 (X.toGrayCat.unit i)) z

variable (X) in
/-- A 2-morphism of endomorphisms of a unit of the second factor. -/
noncomputable def secondMap {z z' : D.toGrayCat.EndUnit i} (a : z ⟶ z') :
    secondHom X z ⟶ secondHom X z' :=
  (PureTensor.ofPair (P := Pair.unit X D i) (Q := Pair.unit X D i) (p := secondHom X z)
    (q := secondHom X z') (𝟙 (𝟙 (X.toGrayCat.unit i))) a).toHom

theorem isPair_secondMap {z z' : D.toGrayCat.EndUnit i} (a : z ⟶ z') :
    IsPair (secondMap X a) 1 (cell a) := ⟨𝟙 _, a, rfl, cell_id _, rfl⟩

variable (X D) in
/-- Endomorphisms of a unit of the second factor as endomorphisms of the unit of the product. -/
noncomputable def secondEnd (i : ι) : D.toGrayCat.EndUnit i ⥤ (relativeProduct X D).EndUnit i where
  obj := secondHom X
  map := secondMap X
  map_id _ := rfl
  map_comp {_ _ _} a b := (isPair_secondMap (a ≫ b)).eq
    (((isPair_secondMap a).comp (isPair_secondMap b)).congr (mul_one 1) (cell_comp _ _).symm)

theorem toHom_ofPair_add {P Q : Pair X D i j} {p q : PairHom P Q} (a : p.fst ⟶ q.fst)
    (b b' : p.snd ⟶ q.snd) :
    (PureTensor.ofPair a (b + b')).toHom =
      (PureTensor.ofPair a b).toHom + (PureTensor.ofPair a b').toHom := by
  change _ ≫ q.fst ◁ (centralAct X _).map (classify D (_ ≫ _ ≫ (b + b'))) =
    (show p.fst ⟶ _ from _ ≫ q.fst ◁ (centralAct X _).map (classify D (_ ≫ _ ≫ b))) +
      _ ≫ q.fst ◁ (centralAct X _).map (classify D (_ ≫ _ ≫ b'))
  rw [Preadditive.comp_add, Preadditive.comp_add, classify_add, (centralAct X _).map_add,
    LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]
  rfl

theorem toHom_ofPair_smul {P Q : Pair X D i j} {p q : PairHom P Q} (a : p.fst ⟶ q.fst) (r : k)
    (b : p.snd ⟶ q.snd) :
    (PureTensor.ofPair a (r • b)).toHom = r • (PureTensor.ofPair a b).toHom := by
  change _ ≫ q.fst ◁ (centralAct X _).map (classify D (_ ≫ _ ≫ (r • b))) =
    r • (show p.fst ⟶ _ from _ ≫ q.fst ◁ (centralAct X _).map (classify D (_ ≫ _ ≫ b)))
  rw [Linear.comp_smul, Linear.comp_smul, classify_smul, (centralAct X _).map_smul,
    LocallyLinear.whiskerLeft_smul, Linear.comp_smul]

instance (i : ι) : (secondEnd X D i).Additive := ⟨toHom_ofPair_add _ _ _⟩

instance (i : ι) : (secondEnd X D i).Linear k := ⟨fun _ _ => toHom_ofPair_smul _ _ _⟩

/-! ### Moved pairs -/

section

variable {P Q P' Q' : (homCore X D i j).toTwoCat} {x : Cells (X.toGrayCat.hom i j)}
  {y : Cells (D.toGrayCat.hom i j)}

theorem fst_castEnd (h : P = Q) (p : P ⟶ P) : PairHom.fst ((castEnd h).obj p) =
    (castEnd (congrArg Pair.fst h)).obj (PairHom.fst p) := by
  subst h; rfl

theorem snd_castEnd (h : P = Q) (p : P ⟶ P) : PairHom.snd ((castEnd h).obj p) =
    (castEnd (congrArg Pair.snd h)).obj (PairHom.snd p) := by
  subst h; rfl

end

section

variable (P : (relativeProduct X D).hom i j)

theorem fst_actRight (z : D.toGrayCat.EndUnit i) :
    PairHom.fst (((relativeProduct X D).actRight P).obj (secondHom X z)) = 𝟙 (Pair.fst P) :=
  (fst_castEnd _ _).trans ((congrArg (castEnd _).obj
    ((X.toGrayCat.right (Pair.fst P)).map_id _)).trans (castEnd_id _))

theorem snd_actRight (z : D.toGrayCat.EndUnit i) :
    PairHom.snd (((relativeProduct X D).actRight P).obj (secondHom X z)) =
      (D.toGrayCat.actRight (Pair.snd P)).obj z := snd_castEnd _ _

theorem fst_actLeft (z : D.toGrayCat.EndUnit j) :
    PairHom.fst (((relativeProduct X D).actLeft P).obj (secondHom X z)) = 𝟙 (Pair.fst P) :=
  (fst_castEnd _ _).trans ((congrArg (castEnd _).obj
    ((X.toGrayCat.left (Pair.fst P)).map_id _)).trans (castEnd_id _))

theorem snd_actLeft (z : D.toGrayCat.EndUnit j) :
    PairHom.snd (((relativeProduct X D).actLeft P).obj (secondHom X z)) =
      (D.toGrayCat.actLeft (Pair.snd P)).obj z := snd_castEnd _ _

/-- A half-braiding of the second factor as one of the product. -/
noncomputable def secondHalf {z : D.toGrayCat.EndUnit i} {z' : D.toGrayCat.EndUnit j}
    (b : (D.toGrayCat.actRight (Pair.snd P)).obj z ≅ (D.toGrayCat.actLeft (Pair.snd P)).obj z') :
    ((relativeProduct X D).actRight P).obj (secondHom X z) ≅
      ((relativeProduct X D).actLeft P).obj (secondHom X z') :=
  pairIso (eqToIso ((fst_actRight P z).trans (fst_actLeft P z').symm))
    (eqToIso (snd_actRight P z) ≪≫ b ≪≫ eqToIso (snd_actLeft P z').symm)

theorem isPair_secondHalf {z : D.toGrayCat.EndUnit i} {z' : D.toGrayCat.EndUnit j}
    (b : (D.toGrayCat.actRight (Pair.snd P)).obj z ≅ (D.toGrayCat.actLeft (Pair.snd P)).obj z') :
    IsPair (secondHalf P b).hom 1 (cell b.hom) := by
  refine (isPair_pairIso _ _).congr
    (cell_eqToHom ((fst_actRight P z).trans (fst_actLeft P z').symm)) ?_
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, cell_comp, cell_comp, cell_eqToHom,
    cell_eqToHom, one_mul, mul_one]

end

/-! ### The central functor -/

section

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] (J : D.toGrayCat.CentralFunctor B)

variable (X)

/-- The functors. -/
noncomputable def productFn (i : ι) : B ⥤ (relativeProduct X D).EndUnit i :=
  J.fn i ⋙ secondEnd X D i

/-- The comparison with the unit. -/
noncomputable def productUnit (i : ι) :
    𝟙 ((relativeProduct X D).unit i) ≅ (productFn X J i).obj (tensorUnit B) :=
  (secondEnd X D i).mapIso (unitIso J i)

theorem isPair_productUnit (i : ι) :
    IsPair (productUnit X J i).hom 1 (cell (unitIso J i).hom) := isPair_secondMap _

/-- The comparison with tensor products. -/
noncomputable def productMul (i : ι) (s s' : B) :
    (productFn X J i).obj s ≫ (productFn X J i).obj s' ≅ (productFn X J i).obj (tensorObj s s') :=
  pairIso (Bicategory.leftUnitor (𝟙 (X.toGrayCat.unit i))) (mulIso J i s s')

theorem isPair_productMul (i : ι) (s s' : B) :
    IsPair (productMul X J i s s').hom 1 (cell (mulIso J i s s').hom) :=
  (isPair_pairIso _ _).congr (cell_leftUnitor_hom _) rfl

/-- The half-braidings. -/
noncomputable def productHalf (s : B) (P : (relativeProduct X D).hom i j) :
    ((relativeProduct X D).actRight P).obj ((productFn X J i).obj s) ≅
      ((relativeProduct X D).actLeft P).obj ((productFn X J j).obj s) :=
  secondHalf P (J.halfBraiding s (Pair.snd P))

theorem isPair_productHalf (s : B) (P : (relativeProduct X D).hom i j) :
    IsPair (productHalf X J s P).hom 1 (cell (J.halfBraiding s (Pair.snd P)).hom) :=
  isPair_secondHalf _ _

theorem word_productMap (i : ι) {s s' : B} (a : s ⟶ s') :
    IsPairWord ((productFn X J i).obj s) ((productFn X J i).obj s')
      (cell ((productFn X J i).map a)) 1 (cell ((J.fn i).map a)) := (isPair_secondMap _).word

theorem word_productUnit (i : ι) : IsPairWord (𝟙 _) ((productFn X J i).obj (tensorUnit B))
    (cell (productUnit X J i).hom) 1 (cell (unitIso J i).hom) := (isPair_productUnit X J i).word

theorem word_productMul (i : ι) (s s' : B) :
    IsPairWord ((productFn X J i).obj s ≫ (productFn X J i).obj s')
      ((productFn X J i).obj (tensorObj s s')) (cell (productMul X J i s s').hom) 1
      (cell (mulIso J i s s').hom) := (isPair_productMul X J i s s').word

theorem word_productHalf (s : B) (P : (relativeProduct X D).hom i j) :
    IsPairWord (((relativeProduct X D).actRight P).obj ((productFn X J i).obj s))
      (((relativeProduct X D).actLeft P).obj ((productFn X J j).obj s))
      (cell (productHalf X J s P).hom) 1 (cell (J.halfBraiding s (Pair.snd P)).hom) :=
  (isPair_productHalf X J s P).word

/-- The data of the central functor. -/
noncomputable def productCore : CentralCore (relativeProduct X D) B where
  fn := productFn X J
  linear i := by
    have := (J.linear i).1
    have := (J.linear i).2
    exact ⟨inferInstanceAs (J.fn i ⋙ secondEnd X D i).Additive,
      inferInstanceAs ((J.fn i ⋙ secondEnd X D i).Linear k)⟩
  unit := productUnit X J
  mul := productMul X J
  natural_left i _ _ a s := (((word_productMap X J i a).whiskerRight _).comp
    (word_productMul X J i _ s)).eq ((word_productMul X J i _ s).comp (word_productMap X J i _))
      (by rw [map_one]) ((centralCore J).natural_left i a s)
  natural_right i s _ _ a := (((word_productMap X J i a).whiskerLeft _).comp
    (word_productMul X J i s _)).eq ((word_productMul X J i s _).comp (word_productMap X J i _))
      (by rw [map_one]) ((centralCore J).natural_right i s a)
  associative i s s' s'' := ((((word_productMul X J i s s').whiskerRight _).comp
    (word_productMul X J i _ s'')).comp (word_productMap X J i _)).eq
      ((((word_productMul X J i s' s'').whiskerLeft _).comp (word_productMul X J i s _)).cast
        (Bicategory.Strict.assoc _ _ _).symm rfl) (by simp only [map_one, mul_one])
      ((centralCore J).associative i s s' s'')
  unit_left i s := ((((word_productUnit X J i).whiskerRight _).comp
    (word_productMul X J i _ s)).comp (word_productMap X J i _)).eq
      (IsPairWord.one (Bicategory.Strict.id_comp _)) (by simp only [map_one, mul_one])
      ((centralCore J).unit_left i s)
  unit_right i s := ((((word_productUnit X J i).whiskerLeft _).comp
    (word_productMul X J i s _)).comp (word_productMap X J i _)).eq
      (IsPairWord.one (Bicategory.Strict.comp_id _)) (by simp only [map_one, mul_one])
      ((centralCore J).unit_right i s)
  braided i s s' := ((word_productMul X J i s s').comp (word_productMap X J i _)).eq
    ((IsPairWord.braiding _ _).comp (word_productMul X J i s' s))
      (congrArg (· * _) (crossInv_id_left _ _ _).symm) ((centralCore J).braided i s s')
  half s _ _ P := productHalf X J s P
  half_natural s i j P Q p := (((word_productHalf X J s P).whiskerRight p).comp
    (IsPairWord.swapLeft _ p)).eq ((IsPairWord.swapRight _ p).comp
      ((word_productHalf X J s Q).whiskerLeft p)) (by
        rw [map_one, map_one]
        exact (congrArg (1 * ·) (crossInv_id_right _ _ _)).trans
          (congrArg (· * 1) (cross_id_left _ _ _)).symm)
      ((centralCore J).half_natural s _)
  half_tensor s i j l P Q := (word_productHalf X J s _).eq
    ((((word_productHalf X J s P).tensorRight Q).cast
      ((relativeProduct X D).actRight_tensor P Q _).symm
      ((relativeProduct X D).act_middle P Q _)).comp
        (((word_productHalf X J s Q).tensorLeft P).cast rfl
          ((relativeProduct X D).actLeft_tensor P Q _).symm))
    (by rw [map_one, map_one, one_mul]) ((centralCore J).half_tensor s _ _)
  half_hom a i j P := (((word_productMap X J i a).actRight P).comp (word_productHalf X J _ P)).eq
    ((word_productHalf X J _ P).comp ((word_productMap X J j a).actLeft P))
    (by rw [map_one, map_one]) ((centralCore J).half_hom a _)
  half_mul s s' i j P := (((word_productMul X J i s s').actRight P).comp
    (word_productHalf X J _ P)).eq (((((word_productHalf X J s P).whiskerRight _).comp
      ((word_productHalf X J s' P).whiskerLeft _)).cast
        ((relativeProduct X D).actRight_comp P _ _).symm
        ((relativeProduct X D).actLeft_comp P _ _).symm).comp
          ((word_productMul X J j s s').actLeft P))
    (by simp only [map_one, one_mul]) (((centralCore J).half_mul s s' _).trans
      (congrArg₂ (fun a b => a * b * _)
        (congrArg (fun f => right f _) (snd_actRight P ((J.fn i).obj s')).symm)
        (congrArg (fun f => left f _) (snd_actLeft P ((J.fn j).obj s)).symm)))

/-- The central functor to a relative tensor product of one to its second factor. -/
noncomputable def productCentral : (relativeProduct X D).CentralFunctor B :=
  (productCore X J).toCentralFunctor

end

end FurtherProofs.RelativeProduct
