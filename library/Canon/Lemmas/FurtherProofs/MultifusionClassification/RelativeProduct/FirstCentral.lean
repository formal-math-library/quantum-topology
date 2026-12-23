import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.CentralFunctor

/-!
# Central functors to relative tensor products from the first factor

A central functor to the first factor of a relative tensor product gives one to the product.

## Main definitions

* `firstCentral D J`: the central functor.
-/

universe w u v v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι}

variable (D) in
/-- An endomorphism of a unit of the first factor as one of the unit of the product. -/
def firstEndHom (z : X.toGrayCat.EndUnit i) : (relativeProduct X D).EndUnit i :=
  PairHom.mk (P := Pair.unit X D i) (Q := Pair.unit X D i) z (𝟙 (D.toGrayCat.unit i))

variable (D) in
/-- A 2-morphism of endomorphisms of a unit of the first factor. -/
noncomputable def firstEndMap {z z' : X.toGrayCat.EndUnit i} (a : z ⟶ z') :
    firstEndHom D z ⟶ firstEndHom D z' :=
  (PureTensor.ofPair (P := Pair.unit X D i) (Q := Pair.unit X D i) (p := firstEndHom D z)
    (q := firstEndHom D z') a (𝟙 (𝟙 (D.toGrayCat.unit i)))).toHom

theorem isPair_firstEndMap {z z' : X.toGrayCat.EndUnit i} (a : z ⟶ z') :
    IsPair (firstEndMap D a) (cell a) 1 := ⟨a, 𝟙 _, rfl, rfl, cell_id _⟩

variable (X D) in
/-- Endomorphisms of a unit of the first factor as endomorphisms of the unit of the product. -/
noncomputable def firstEnd (i : ι) : X.toGrayCat.EndUnit i ⥤ (relativeProduct X D).EndUnit i where
  obj := firstEndHom D
  map := firstEndMap D
  map_id _ := rfl
  map_comp {_ _ _} a b := (isPair_firstEndMap (a ≫ b)).eq
    (((isPair_firstEndMap a).comp (isPair_firstEndMap b)).congr (cell_comp _ _).symm (mul_one 1))

theorem firstEnd_linear (i : ι) : (firstEnd X D i).Additive ∧ (firstEnd X D i).Linear k :=
  ⟨⟨fun {_ _ η θ} => (congrArg (· ≫ _) (Preadditive.add_comp _ _ _ η θ _)).trans
    (Preadditive.add_comp _ _ _ _ _ _)⟩, ⟨fun {_ _} η c =>
      (congrArg (· ≫ _) (Linear.smul_comp _ _ _ c η _)).trans (Linear.smul_comp _ _ _ _ _ _)⟩⟩

section

variable (P : (relativeProduct X D).hom i j)

theorem fst_actRight_first (z : X.toGrayCat.EndUnit i) :
    PairHom.fst (((relativeProduct X D).actRight P).obj (firstEndHom D z)) =
      (X.toGrayCat.actRight (Pair.fst P)).obj z := fst_castEnd _ _

theorem snd_actRight_first (z : X.toGrayCat.EndUnit i) :
    PairHom.snd (((relativeProduct X D).actRight P).obj (firstEndHom D z)) = 𝟙 (Pair.snd P) :=
  (snd_castEnd _ _).trans ((congrArg (castEnd _).obj
    ((D.toGrayCat.right (Pair.snd P)).map_id _)).trans (castEnd_id _))

theorem fst_actLeft_first (z : X.toGrayCat.EndUnit j) :
    PairHom.fst (((relativeProduct X D).actLeft P).obj (firstEndHom D z)) =
      (X.toGrayCat.actLeft (Pair.fst P)).obj z := fst_castEnd _ _

theorem snd_actLeft_first (z : X.toGrayCat.EndUnit j) :
    PairHom.snd (((relativeProduct X D).actLeft P).obj (firstEndHom D z)) = 𝟙 (Pair.snd P) :=
  (snd_castEnd _ _).trans ((congrArg (castEnd _).obj
    ((D.toGrayCat.left (Pair.snd P)).map_id _)).trans (castEnd_id _))

/-- A half-braiding of the first factor as one of the product. -/
noncomputable def firstHalf {z : X.toGrayCat.EndUnit i} {z' : X.toGrayCat.EndUnit j}
    (b : (X.toGrayCat.actRight (Pair.fst P)).obj z ≅ (X.toGrayCat.actLeft (Pair.fst P)).obj z') :
    ((relativeProduct X D).actRight P).obj (firstEndHom D z) ≅
      ((relativeProduct X D).actLeft P).obj (firstEndHom D z') :=
  pairIso (eqToIso (fst_actRight_first P z) ≪≫ b ≪≫ eqToIso (fst_actLeft_first P z').symm)
    (eqToIso ((snd_actRight_first P z).trans (snd_actLeft_first P z').symm))

theorem isPair_firstHalf {z : X.toGrayCat.EndUnit i} {z' : X.toGrayCat.EndUnit j}
    (b : (X.toGrayCat.actRight (Pair.fst P)).obj z ≅ (X.toGrayCat.actLeft (Pair.fst P)).obj z') :
    IsPair (firstHalf P b).hom (cell b.hom) 1 := by
  refine (isPair_pairIso _ _).congr ?_
    (cell_eqToHom ((snd_actRight_first P z).trans (snd_actLeft_first P z').symm))
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, cell_comp, cell_comp, cell_eqToHom,
    cell_eqToHom, one_mul, mul_one]

end

section

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] (J : X.toGrayCat.CentralFunctor B)

variable (D)

/-- The functors. -/
noncomputable def firstFn (i : ι) : B ⥤ (relativeProduct X D).EndUnit i := J.fn i ⋙ firstEnd X D i

theorem word_firstMap (i : ι) {s s' : B} (a : s ⟶ s') :
    IsPairWord ((firstFn D J i).obj s) ((firstFn D J i).obj s')
      (cell ((firstFn D J i).map a)) (cell ((J.fn i).map a)) 1 := (isPair_firstEndMap _).word

/-- The comparison with the unit. -/
noncomputable def firstUnit (i : ι) :
    𝟙 ((relativeProduct X D).unit i) ≅ (firstFn D J i).obj (tensorUnit B) :=
  (firstEnd X D i).mapIso (unitIso J i)

theorem word_firstUnit (i : ι) : IsPairWord (𝟙 _) ((firstFn D J i).obj (tensorUnit B))
    (cell (firstUnit D J i).hom) (cell (unitIso J i).hom) 1 := (isPair_firstEndMap _).word

/-- The comparison with tensor products. -/
noncomputable def firstMul (i : ι) (s s' : B) :
    (firstFn D J i).obj s ≫ (firstFn D J i).obj s' ≅ (firstFn D J i).obj (tensorObj s s') :=
  pairIso (mulIso J i s s') (Bicategory.leftUnitor (𝟙 (D.toGrayCat.unit i)))

theorem word_firstMul (i : ι) (s s' : B) :
    IsPairWord ((firstFn D J i).obj s ≫ (firstFn D J i).obj s')
      ((firstFn D J i).obj (tensorObj s s')) (cell (firstMul D J i s s').hom)
      (cell (mulIso J i s s').hom) 1 :=
  ((isPair_pairIso _ _).congr rfl (cell_leftUnitor_hom _)).word

/-- The half-braidings. -/
noncomputable def firstHalfBraiding (s : B) (P : (relativeProduct X D).hom i j) :
    ((relativeProduct X D).actRight P).obj ((firstFn D J i).obj s) ≅
      ((relativeProduct X D).actLeft P).obj ((firstFn D J j).obj s) :=
  firstHalf P (J.halfBraiding s (Pair.fst P))

theorem word_firstHalf (s : B) (P : (relativeProduct X D).hom i j) :
    IsPairWord (((relativeProduct X D).actRight P).obj ((firstFn D J i).obj s))
      (((relativeProduct X D).actLeft P).obj ((firstFn D J j).obj s))
      (cell (firstHalfBraiding D J s P).hom) (cell (J.halfBraiding s (Pair.fst P)).hom) 1 :=
  (isPair_firstHalf _ _).word

/-- The data of the central functor. -/
noncomputable def firstCore : CentralCore (relativeProduct X D) B where
  fn := firstFn D J
  linear i := by
    have := (J.linear i).1
    have := (J.linear i).2
    have := (firstEnd_linear (k := k) (X := X) (D := D) i).1
    have := (firstEnd_linear (k := k) (X := X) (D := D) i).2
    exact ⟨inferInstanceAs (J.fn i ⋙ firstEnd X D i).Additive,
      inferInstanceAs ((J.fn i ⋙ firstEnd X D i).Linear k)⟩
  unit := firstUnit D J
  mul := firstMul D J
  natural_left i _ _ a s := (((word_firstMap D J i a).whiskerRight _).comp
    (word_firstMul D J i _ s)).eq ((word_firstMul D J i _ s).comp (word_firstMap D J i _))
      ((centralCore J).natural_left i a s) (by rw [map_one])
  natural_right i s _ _ a := (((word_firstMap D J i a).whiskerLeft _).comp
    (word_firstMul D J i s _)).eq ((word_firstMul D J i s _).comp (word_firstMap D J i _))
      ((centralCore J).natural_right i s a) (by rw [map_one])
  associative i s s' s'' := ((((word_firstMul D J i s s').whiskerRight _).comp
    (word_firstMul D J i _ s'')).comp (word_firstMap D J i _)).eq
      ((((word_firstMul D J i s' s'').whiskerLeft _).comp (word_firstMul D J i s _)).cast
        (Bicategory.Strict.assoc _ _ _).symm rfl)
      ((centralCore J).associative i s s' s'') (by simp only [map_one, mul_one])
  unit_left i s := ((((word_firstUnit D J i).whiskerRight _).comp
    (word_firstMul D J i _ s)).comp (word_firstMap D J i _)).eq
      (IsPairWord.one (Bicategory.Strict.id_comp _)) ((centralCore J).unit_left i s)
        (by simp only [map_one, mul_one])
  unit_right i s := ((((word_firstUnit D J i).whiskerLeft _).comp
    (word_firstMul D J i s _)).comp (word_firstMap D J i _)).eq
      (IsPairWord.one (Bicategory.Strict.comp_id _)) ((centralCore J).unit_right i s)
        (by simp only [map_one, mul_one])
  braided i s s' := ((word_firstMul D J i s s').comp (word_firstMap D J i _)).eq
    ((IsPairWord.braiding _ _).comp (word_firstMul D J i s' s)) ((centralCore J).braided i s s')
      (congrArg (· * _) (crossInv_id_left _ _ _).symm)
  half s _ _ P := firstHalfBraiding D J s P
  half_natural s i j P Q p := (((word_firstHalf D J s P).whiskerRight p).comp
    (IsPairWord.swapLeft _ p)).eq ((IsPairWord.swapRight _ p).comp
      ((word_firstHalf D J s Q).whiskerLeft p)) ((centralCore J).half_natural s _) (by
        rw [map_one, map_one]
        exact (congrArg (1 * ·) (crossInv_id_right _ _ _)).trans
          (congrArg (· * 1) (cross_id_left _ _ _)).symm)
  half_tensor s i j l P Q := (word_firstHalf D J s _).eq
    ((((word_firstHalf D J s P).tensorRight Q).cast
      ((relativeProduct X D).actRight_tensor P Q _).symm
      ((relativeProduct X D).act_middle P Q _)).comp
        (((word_firstHalf D J s Q).tensorLeft P).cast rfl
          ((relativeProduct X D).actLeft_tensor P Q _).symm))
    ((centralCore J).half_tensor s _ _) (by rw [map_one, map_one, one_mul])
  half_hom a i j P := (((word_firstMap D J i a).actRight P).comp (word_firstHalf D J _ P)).eq
    ((word_firstHalf D J _ P).comp ((word_firstMap D J j a).actLeft P))
    ((centralCore J).half_hom a _) (by rw [map_one, map_one])
  half_mul s s' i j P := (((word_firstMul D J i s s').actRight P).comp
    (word_firstHalf D J _ P)).eq (((((word_firstHalf D J s P).whiskerRight _).comp
      ((word_firstHalf D J s' P).whiskerLeft _)).cast
        ((relativeProduct X D).actRight_comp P _ _).symm
        ((relativeProduct X D).actLeft_comp P _ _).symm).comp
          ((word_firstMul D J j s s').actLeft P))
    (((centralCore J).half_mul s s' _).trans
      (congrArg₂ (fun a b => a * b * _)
        (congrArg (fun f => right f _) (fst_actRight_first P ((J.fn i).obj s')).symm)
        (congrArg (fun f => left f _) (fst_actLeft_first P ((J.fn j).obj s)).symm)))
    (by simp only [map_one, one_mul])

/-- The central functor to a relative tensor product of one to its first factor. -/
noncomputable def firstCentral : (relativeProduct X D).CentralFunctor B :=
  (firstCore D J).toCentralFunctor

end

end FurtherProofs.RelativeProduct
