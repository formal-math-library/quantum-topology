/-
Values of terms and realisations.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.RealisationTensor
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.TermSeries

/-!
# Values of terms and realisations

Let `M` and `D` be structure maps like those of a Hopf monoid on objects `B` and `A` of two
symmetric monoidal categories with realisations `F` and `E` by modules over the same ring, and
suppose that `F` respects tensor products and forgets the variable.  A linear map from `F B` to
`E A` that respects the structure maps respects the values of all terms.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Realisation.IsReductionMap`: a linear map that respects the structure
  maps.

## Main results

* `FurtherTheorems.EtingofKazhdan.Realisation.IsReductionMap.eval`: it respects the values of all
  terms.
-/

noncomputable section

universe v u w v' u' w' t s

open CategoryTheory MonoidalCategory
open scoped TensorProduct Polynomial

namespace FurtherTheorems.EtingofKazhdan.Realisation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [BraidedCategory C'] [Preadditive C']
  {K : Type t} [CommRing K] (E : Realisation.{v, u, w, t} C K)
  {F : Realisation.{v', u', w', t} C' K}

/-- A realisation is strong if the modules of tensor products are tensor products, and the module of
the unit object is free on the unit element. -/
structure IsStrong (F : Realisation.{v', u', w', t} C' K) : Prop where
  tensorMap_bijective : ∀ X Y : C', Function.Bijective (F.tensorMap X Y)
  one_bijective : Function.Bijective (LinearMap.toSpanSingleton K (F.obj (𝟙_ C')) F.one)

/-- Linear maps from the module of a tensor product are determined by their values at the elements
`x ⊠ y`. -/
theorem IsStrong.ext_pair (hF : F.IsStrong) {X Y : C'} {N : Type*} [AddCommGroup N] [Module K N]
    {f g : F.obj (X ⊗ Y) →ₗ[K] N} (h : ∀ x y, f (F.pair x y) = g (F.pair x y)) : f = g := by
  have h1 : f ∘ₗ F.tensorMap X Y = g ∘ₗ F.tensorMap X Y := TensorProduct.ext' fun x y => by
    simp [h]
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := (hF.tensorMap_bijective X Y).2 z
  exact LinearMap.congr_fun h1 z

/-- Linear maps from the module of a triple tensor product are determined by their values at the
elements `(x ⊠ y) ⊠ z`. -/
theorem IsStrong.ext_triple (hF : F.IsStrong) {X Y Z : C'} {N : Type*} [AddCommGroup N] [Module K N]
    {f g : F.obj ((X ⊗ Y) ⊗ Z) →ₗ[K] N}
    (h : ∀ x y z, f (F.pair (F.pair x y) z) = g (F.pair (F.pair x y) z)) : f = g :=
  hF.ext_pair fun t z => LinearMap.congr_fun (hF.ext_pair (f := f ∘ₗ F.pair.flip z)
    (g := g ∘ₗ F.pair.flip z) fun x y => h x y z) t

/-- Linear maps from the module of a triple tensor product are determined by their values at the
elements `x ⊠ (y ⊠ z)`. -/
theorem IsStrong.ext_triple' (hF : F.IsStrong) {X Y Z : C'} {N : Type*} [AddCommGroup N]
    [Module K N] {f g : F.obj (X ⊗ (Y ⊗ Z)) →ₗ[K] N}
    (h : ∀ x y z, f (F.pair x (F.pair y z)) = g (F.pair x (F.pair y z))) : f = g :=
  hF.ext_pair fun x t => LinearMap.congr_fun (hF.ext_pair (f := f ∘ₗ F.pair x)
    (g := g ∘ₗ F.pair x) fun y z => h x y z) t

/-- Linear maps from the module of the unit object are determined by their values at the unit
element. -/
theorem IsStrong.ext_one (hF : F.IsStrong) {N : Type*} [AddCommGroup N] [Module K N]
    {f g : F.obj (𝟙_ C') →ₗ[K] N} (h : f F.one = g F.one) : f = g :=
  LinearMap.ext fun x => by
    obtain ⟨c, rfl⟩ := hF.one_bijective.2 x
    simp [h]

variable (F) in
/-- Every element of the module of `𝟙 ⊗ X` is of the form `1 ⊠ x`. -/
theorem exists_eq_one_pair {X : C'} (x : F.obj (𝟙_ C' ⊗ X)) : ∃ y, F.pair F.one y = x :=
  ⟨F.map (λ_ X).hom x, by
    rw [← F.map_leftUnitor_inv, ← F.map_comp, Iso.hom_inv_id, F.map_id]⟩

variable (F) in
/-- Every element of the module of `X ⊗ 𝟙` is of the form `x ⊠ 1`. -/
theorem exists_eq_pair_one {X : C'} (x : F.obj (X ⊗ 𝟙_ C')) : ∃ y, F.pair y F.one = x :=
  ⟨F.map (ρ_ X).hom x, by
    rw [← F.map_rightUnitor_inv, ← F.map_comp, Iso.hom_inv_id, F.map_id]⟩

variable {A : C} {B : C'} (hF : F.IsStrong) (α : F.obj B →ₗ[K] E.obj A)

/-- The extension of a linear map to the tensor powers that belong to words. -/
def wordMap : (a : Word) → F.obj (a.obj B) →ₗ[K] E.obj (a.obj A)
  | .unit => LinearMap.toSpanSingleton K _ E.one ∘ₗ
      (LinearEquiv.ofBijective _ hF.one_bijective).symm.toLinearMap
  | .letter => α
  | .tensor a b => E.tensorMap _ _ ∘ₗ TensorProduct.map (wordMap a) (wordMap b) ∘ₗ
      (LinearEquiv.ofBijective _ (hF.tensorMap_bijective (a.obj B) (b.obj B))).symm.toLinearMap

/-- The extension on the unit element. -/
theorem wordMap_one : E.wordMap hF α .unit F.one = E.one := by
  have h : (LinearEquiv.ofBijective _ hF.one_bijective).symm F.one = 1 :=
    (LinearEquiv.ofBijective _ hF.one_bijective).symm_apply_eq.2 (one_smul K F.one).symm
  change LinearMap.toSpanSingleton K _ E.one
    ((LinearEquiv.ofBijective _ hF.one_bijective).symm _) = _
  rw [h, LinearMap.toSpanSingleton_apply, one_smul]

/-- The extension on the tensor product of two elements. -/
theorem wordMap_pair (a b : Word) (x : F.obj (a.obj B)) (y : F.obj (b.obj B)) :
    E.wordMap hF α (.tensor a b) (F.pair x y) =
      E.pair (E.wordMap hF α a x) (E.wordMap hF α b y) := by
  have h : (LinearEquiv.ofBijective _ (hF.tensorMap_bijective (a.obj B) (b.obj B))).symm
      (F.pair x y) = x ⊗ₜ y :=
    (LinearEquiv.ofBijective _ (hF.tensorMap_bijective _ _)).symm_apply_eq.2
      (F.tensorMap_tmul x y).symm
  change E.tensorMap _ _ (TensorProduct.map _ _ ((LinearEquiv.ofBijective _
    (hF.tensorMap_bijective (a.obj B) (b.obj B))).symm (F.pair x y))) = _
  rw [h, TensorProduct.map_tmul, tensorMap_tmul]

/-- The extension on elements `(x ⊠ y) ⊠ z`. -/
theorem wordMap_triple (a b c : Word) (x : F.obj (a.obj B)) (y : F.obj (b.obj B))
    (z : F.obj (c.obj B)) : E.wordMap hF α (.tensor (.tensor a b) c) (F.pair (F.pair x y) z) =
      E.pair (E.pair (E.wordMap hF α a x) (E.wordMap hF α b y)) (E.wordMap hF α c z) :=
  (E.wordMap_pair hF α (.tensor a b) c (F.pair x y) z).trans
    (congrArg (E.pair · _) (E.wordMap_pair hF α a b x y))

/-- The extension on elements `x ⊠ (y ⊠ z)`. -/
theorem wordMap_triple' (a b c : Word) (x : F.obj (a.obj B)) (y : F.obj (b.obj B))
    (z : F.obj (c.obj B)) : E.wordMap hF α (.tensor a (.tensor b c)) (F.pair x (F.pair y z)) =
      E.pair (E.wordMap hF α a x) (E.pair (E.wordMap hF α b y) (E.wordMap hF α c z)) :=
  (E.wordMap_pair hF α a (.tensor b c) x (F.pair y z)).trans
    (congrArg (E.pair _) (E.wordMap_pair hF α b c y z))

/-- The extension on elements `1 ⊠ x`. -/
theorem wordMap_one_pair (a : Word) (x : F.obj (a.obj B)) :
    E.wordMap hF α (.tensor .unit a) (F.pair F.one x) = E.pair E.one (E.wordMap hF α a x) :=
  (E.wordMap_pair hF α .unit a F.one x).trans (congrArg (E.pair · _) (E.wordMap_one hF α))

/-- The extension on elements `x ⊠ 1`. -/
theorem wordMap_pair_one (a : Word) (x : F.obj (a.obj B)) :
    E.wordMap hF α (.tensor a .unit) (F.pair x F.one) = E.pair (E.wordMap hF α a x) E.one :=
  (E.wordMap_pair hF α a .unit x F.one).trans (congrArg (E.pair _) (E.wordMap_one hF α))

variable {α} in
/-- The extension of a surjective map to tensor powers is surjective if the modules of tensor
products are generated by the elements `x ⊠ y` and that of the unit object by the unit element. -/
theorem wordMap_surjective (hα : Function.Surjective α)
    (hE : ∀ X Y : C, Function.Surjective (E.tensorMap X Y))
    (hE' : Function.Surjective (LinearMap.toSpanSingleton K (E.obj (𝟙_ C)) E.one)) :
    ∀ a : Word, Function.Surjective (E.wordMap hF α a)
  | .unit => hE'.comp (LinearEquiv.surjective _)
  | .letter => hα
  | .tensor a b => (hE _ _).comp ((TensorProduct.map_surjective
      (wordMap_surjective hα hE hE' a) (wordMap_surjective hα hE hE' b)).comp
        (LinearEquiv.surjective _))

/-- The linear map `α` respects structure maps. -/
structure IsReductionMap (M : HopfMaps B) (D : HopfMaps A) : Prop where
  mul : ∀ x y, α (F.map M.mul (F.pair x y)) = E.map D.mul (E.pair (α x) (α y))
  one : α (F.map M.one F.one) = E.map D.one E.one
  comul : ∀ x, E.wordMap hF α (.tensor .letter .letter) (F.map M.comul x) = E.map D.comul (α x)
  counit : ∀ x, E.wordMap hF α .unit (F.map M.counit x) = E.map D.counit (α x)
  antipode : ∀ x, α (F.map M.antipode x) = E.map D.antipode (α x)
  antipodeInv : ∀ x, α (F.map M.antipodeInv x) = E.map D.antipodeInv (α x)
  cobracket : ∀ x,
    E.wordMap hF α (.tensor .letter .letter) (F.map M.cobracket x) = E.map D.cobracket (α x)

variable {k : Type} [CommRing k] [Algebra k K] [Linear k[X] C] [Linear k[X] C'] {E α hF}

/-- A linear map that respects the structure maps respects the values of all terms. -/
theorem IsReductionMap.eval {M : HopfMaps B} {D : HopfMaps A} (h : E.IsReductionMap hF α M D)
    (hE : ∀ (r : k) {X Y : C} (f : X ⟶ Y) (x : E.obj X),
      E.map (Polynomial.C r • f) x = algebraMap k K r • E.map f x)
    (hF' : ∀ (r : k[X]) {X Y : C'} (f : X ⟶ Y) (x : F.obj X),
      F.map (r • f) x = algebraMap k K (r.coeff 0) • F.map f x)
    {a b : Word} (t : HopfTerm.{s} k[X] a b) (x : F.obj (a.obj B)) :
    E.wordMap hF α b (F.map (M.eval (RingHom.id k[X]) t) x) =
      E.map (D.eval (constantPart k) t) (E.wordMap hF α a x) := by
  suffices H : E.wordMap hF α b ∘ₗ F.map (M.eval (RingHom.id k[X]) t) =
      E.map (D.eval (constantPart k) t) ∘ₗ E.wordMap hF α a from LinearMap.congr_fun H x
  clear x
  induction t with
  | id a =>
    refine LinearMap.ext fun x => ?_
    change E.wordMap hF α _ (F.map (𝟙 _) x) = E.map (𝟙 _) _
    rw [F.map_id, E.map_id]
  | comp f g hf hg =>
    refine LinearMap.ext fun x => ?_
    change E.wordMap hF α _ (F.map (_ ≫ _) x) = E.map (_ ≫ _) _
    rw [F.map_comp, E.map_comp]
    exact (LinearMap.congr_fun hg _).trans (congrArg _ (LinearMap.congr_fun hf x))
  | whiskerLeft a f hf =>
    refine hF.ext_pair fun x y => ?_
    change E.wordMap hF α (.tensor a _) (F.map (_ ◁ _) (F.pair x y)) =
      E.map (_ ◁ _) (E.wordMap hF α (.tensor a _) (F.pair x y))
    rw [map_whiskerLeft, wordMap_pair, wordMap_pair, map_whiskerLeft]
    exact congrArg _ (LinearMap.congr_fun hf y)
  | whiskerRight f a hf =>
    refine hF.ext_pair fun x y => ?_
    change E.wordMap hF α (.tensor _ a) (F.map (_ ▷ _) (F.pair x y)) =
      E.map (_ ▷ _) (E.wordMap hF α (.tensor _ a) (F.pair x y))
    rw [map_whiskerRight, wordMap_pair, wordMap_pair, map_whiskerRight]
    exact congrArg (E.pair · _) (LinearMap.congr_fun hf x)
  | associator a b c =>
    refine hF.ext_triple fun x y z => ?_
    exact (congrArg (E.wordMap hF α (.tensor a (.tensor b c))) (F.map_associator x y z)).trans
      ((E.wordMap_triple' hF α a b c x y z).trans ((congrArg (E.map (α_ _ _ _).hom)
        (E.wordMap_triple hF α a b c x y z)).trans (E.map_associator _ _ _)).symm)
  | associatorInv a b c =>
    refine hF.ext_triple' fun x y z => ?_
    exact (congrArg (E.wordMap hF α (.tensor (.tensor a b) c)) (F.map_associator_inv x y z)).trans
      ((E.wordMap_triple hF α a b c x y z).trans ((congrArg (E.map (α_ _ _ _).inv)
        (E.wordMap_triple' hF α a b c x y z)).trans (E.map_associator_inv _ _ _)).symm)
  | leftUnitor a =>
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := F.exists_eq_one_pair x
    exact (congrArg (E.wordMap hF α a) (F.map_leftUnitor x)).trans ((congrArg (E.map (λ_ _).hom)
      (E.wordMap_one_pair hF α a x)).trans (E.map_leftUnitor _)).symm
  | leftUnitorInv a =>
    refine LinearMap.ext fun x => ?_
    exact (congrArg (E.wordMap hF α (.tensor .unit a)) (F.map_leftUnitor_inv x)).trans
      ((E.wordMap_one_pair hF α a x).trans (E.map_leftUnitor_inv _).symm)
  | rightUnitor a =>
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := F.exists_eq_pair_one x
    exact (congrArg (E.wordMap hF α a) (F.map_rightUnitor x)).trans ((congrArg (E.map (ρ_ _).hom)
      (E.wordMap_pair_one hF α a x)).trans (E.map_rightUnitor _)).symm
  | rightUnitorInv a =>
    refine LinearMap.ext fun x => ?_
    exact (congrArg (E.wordMap hF α (.tensor a .unit)) (F.map_rightUnitor_inv x)).trans
      ((E.wordMap_pair_one hF α a x).trans (E.map_rightUnitor_inv _).symm)
  | braiding a b =>
    refine hF.ext_pair fun x y => ?_
    change E.wordMap hF α (.tensor b a) (F.map (β_ _ _).hom (F.pair x y)) =
      E.map (β_ _ _).hom (E.wordMap hF α (.tensor a b) (F.pair x y))
    rw [map_braiding, wordMap_pair, wordMap_pair, map_braiding]
  | zero a b =>
    refine LinearMap.ext fun x => ?_
    change E.wordMap hF α b (F.map 0 x) = E.map 0 (E.wordMap hF α a x)
    rw [map_zero_apply, map_zero_apply, _root_.map_zero]
  | add f g hf hg =>
    refine LinearMap.ext fun x => ?_
    change E.wordMap hF α _ (F.map (_ + _) x) = E.map (_ + _) _
    rw [F.map_add, E.map_add, _root_.map_add]
    exact congrArg₂ _ (LinearMap.congr_fun hf x) (LinearMap.congr_fun hg x)
  | smul r f hf =>
    refine LinearMap.ext fun x => ?_
    change E.wordMap hF α _ (F.map (r • _) x) = E.map (Polynomial.C (r.coeff 0) • _) _
    rw [hF', hE, _root_.map_smul]
    exact congrArg _ (LinearMap.congr_fun hf x)
  | mul =>
    refine hF.ext_pair fun x y => ?_
    refine (h.mul x y).trans ?_
    change _ = E.map D.mul (E.wordMap hF α (.tensor .letter .letter) (F.pair x y))
    rw [wordMap_pair]
    rfl
  | one =>
    refine hF.ext_one ?_
    exact h.one.trans (congrArg (E.map D.one) (E.wordMap_one hF α)).symm
  | comul => exact LinearMap.ext h.comul
  | counit => exact LinearMap.ext h.counit
  | antipode => exact LinearMap.ext h.antipode
  | antipodeInv => exact LinearMap.ext h.antipodeInv
  | cobracket => exact LinearMap.ext h.cobracket

end FurtherTheorems.EtingofKazhdan.Realisation
