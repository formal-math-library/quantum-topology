/-
A linear 2-category with adjoints in which an object is no direct sum of simple objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.SimpleObject
import Canon.Lemmas.Bicategory.Presemisimple.VectPair
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect
import Canon.Lemmas.FurtherNotions.Presemisimple.FullyFaithful
import Canon.Lemmas.FurtherNotions.Presemisimple.SemisimpleTransfer
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# A sum of two objects, one of which is missing

The linear 2-category `HalfSum` over the rational numbers has two objects, `half` and `sum`.  The
1-endomorphisms of `sum` are the pairs of finite-dimensional vector spaces, and the other
1-morphisms are the pairs whose second space is zero.  Composition is the tensor product, part by
part.  So `sum` behaves like a direct sum of `half` with a second object, which does not exist.

Every 1-morphism has adjoints and `half` is simple, with the vector spaces as its 1-endomorphisms.
The object `sum` is not simple, since it contains `half`, and it is not a direct sum of simple
objects either.

## Main results

* `FurtherNotions.HalfSum.isSemisimpleCategory_hom`: the categories of 1-morphisms are semisimple.
* `FurtherNotions.HalfSum.exists_adjunction`: 1-morphisms have adjoints.
* `FurtherNotions.HalfSum.isSimpleObject_iff`: `half` is the only simple object.
* `FurtherNotions.HalfSum.isEmpty_iso_id`: the identity of `sum` is not a direct sum of
  1-morphisms that pass through `half`.
-/

noncomputable section

namespace FurtherNotions

open CategoryTheory Limits MonoidalCategory ZeroObject

/-- The objects of the 2-category: a sum of two objects, and one of its two summands. -/
inductive HalfSum
  | half
  | sum

namespace HalfSum

/-- A 1-morphism is a pair of vector spaces, the second of which is zero unless the 1-morphism is
an endomorphism of `sum`. -/
structure Hom (a b : HalfSum) where
  /-- The first space. -/
  fst : FGModuleCat.{0} ℚ
  /-- The second space. -/
  snd : FGModuleCat.{0} ℚ
  /-- The second space is zero when the source is `half`. -/
  isZero_left : a = half → IsZero snd
  /-- The second space is zero when the target is `half`. -/
  isZero_right : b = half → IsZero snd

variable {a b c : HalfSum}

/-- The 2-morphisms are the pairs of linear maps. -/
instance homCategory (a b : HalfSum) : Category (Hom a b) where
  Hom X Y := (X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)
  id X := (𝟙 X.fst, 𝟙 X.snd)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)
  id_comp f := Prod.ext (Category.id_comp f.1) (Category.id_comp f.2)
  comp_id f := Prod.ext (Category.comp_id f.1) (Category.comp_id f.2)
  assoc f g h := Prod.ext (Category.assoc f.1 g.1 h.1) (Category.assoc f.2 g.2 h.2)

/-- Two isomorphisms of vector spaces form an invertible 2-morphism. -/
def mkIso {X Y : Hom a b} (e : X.fst ≅ Y.fst) (e' : X.snd ≅ Y.snd) : X ≅ Y where
  hom := (e.hom, e'.hom)
  inv := (e.inv, e'.inv)
  hom_inv_id := Prod.ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := Prod.ext e.inv_hom_id e'.inv_hom_id

/-- The second space of the identity of an object: zero for `half`, the line for `sum`. -/
def unitSnd : HalfSum → FGModuleCat.{0} ℚ
  | half => 0
  | sum => 𝟙_ _

/-- The identity of an object. -/
def one (a : HalfSum) : Hom a a where
  fst := 𝟙_ _
  snd := unitSnd a
  isZero_left h := by subst h; exact isZero_zero _
  isZero_right h := by subst h; exact isZero_zero _

/-- The composite of two 1-morphisms is their tensor product, part by part. -/
def comp (X : Hom a b) (Y : Hom b c) : Hom a c where
  fst := X.fst ⊗ Y.fst
  snd := X.snd ⊗ Y.snd
  isZero_left h := (tensorRight Y.snd).map_isZero (X.isZero_left h)
  isZero_right h := (tensorLeft X.snd).map_isZero (Y.isZero_right h)

/-- The second part of the left unitor. -/
def leftUnitorSnd : ∀ {a b : HalfSum} (X : Hom a b), unitSnd a ⊗ X.snd ≅ X.snd
  | half, _, X => ((tensorLeft _).map_isZero (X.isZero_left rfl)).iso (X.isZero_left rfl)
  | sum, _, X => λ_ X.snd

/-- The second part of the right unitor. -/
def rightUnitorSnd : ∀ {a b : HalfSum} (X : Hom a b), X.snd ⊗ unitSnd b ≅ X.snd
  | _, half, X => ((tensorRight _).map_isZero (X.isZero_right rfl)).iso (X.isZero_right rfl)
  | _, sum, X => ρ_ X.snd

/-- The second part of the naturality of the left unitor. -/
theorem unitSnd_whiskerLeft {X Y : Hom a b} (f : X.snd ⟶ Y.snd) :
    unitSnd a ◁ f = (leftUnitorSnd X).hom ≫ f ≫ (leftUnitorSnd Y).inv := by
  cases a with
  | half => exact ((tensorLeft _).map_isZero (X.isZero_left rfl)).eq_of_src _ _
  | sum => exact MonoidalCategory.id_whiskerLeft f

/-- The second part of the naturality of the right unitor. -/
theorem whiskerRight_unitSnd {X Y : Hom a b} (f : X.snd ⟶ Y.snd) :
    f ▷ unitSnd b = (rightUnitorSnd X).hom ≫ f ≫ (rightUnitorSnd Y).inv := by
  cases b with
  | half => exact ((tensorRight _).map_isZero (X.isZero_right rfl)).eq_of_src _ _
  | sum => cases a <;> exact MonoidalCategory.whiskerRight_id f

/-- The second part of the triangle identity. -/
theorem triangleSnd (X : Hom a b) (Y : Hom b c) :
    (α_ X.snd (unitSnd b) Y.snd).hom ≫ X.snd ◁ (leftUnitorSnd Y).hom =
      (rightUnitorSnd X).hom ▷ Y.snd := by
  cases b with
  | half => exact ((tensorRight _).map_isZero
      ((tensorRight _).map_isZero (X.isZero_right rfl))).eq_of_src _ _
  | sum => cases a <;> exact MonoidalCategory.triangle X.snd Y.snd

instance bicategory : Bicategory HalfSum where
  Hom := Hom
  id := one
  comp X Y := comp X Y
  whiskerLeft X _ _ f := (X.fst ◁ Prod.fst f, X.snd ◁ Prod.snd f)
  whiskerRight f Z := (Prod.fst f ▷ Z.fst, Prod.snd f ▷ Z.snd)
  associator X Y Z := mkIso (α_ X.fst Y.fst Z.fst) (α_ X.snd Y.snd Z.snd)
  leftUnitor {a _} X := mkIso (X := comp (one a) X) (Y := X) (λ_ X.fst) (leftUnitorSnd X)
  rightUnitor {_ b} X := mkIso (X := comp X (one b)) (Y := X) (ρ_ X.fst) (rightUnitorSnd X)
  whiskerLeft_id _ _ := Prod.ext (MonoidalCategory.whiskerLeft_id _ _)
    (MonoidalCategory.whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Prod.ext (MonoidalCategory.whiskerLeft_comp _ _ _)
    (MonoidalCategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft f := Prod.ext (MonoidalCategory.id_whiskerLeft (Prod.fst f))
    (unitSnd_whiskerLeft (Prod.snd f))
  comp_whiskerLeft X Y _ _ f := Prod.ext
    (MonoidalCategory.tensor_whiskerLeft X.fst Y.fst (Prod.fst f))
    (MonoidalCategory.tensor_whiskerLeft X.snd Y.snd (Prod.snd f))
  id_whiskerRight _ _ := Prod.ext (MonoidalCategory.id_whiskerRight _ _)
    (MonoidalCategory.id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Prod.ext (MonoidalCategory.comp_whiskerRight _ _ _)
    (MonoidalCategory.comp_whiskerRight _ _ _)
  whiskerRight_id f := Prod.ext (MonoidalCategory.whiskerRight_id (Prod.fst f))
    (whiskerRight_unitSnd (Prod.snd f))
  whiskerRight_comp f X Y := Prod.ext
    (MonoidalCategory.whiskerRight_tensor (Prod.fst f) X.fst Y.fst)
    (MonoidalCategory.whiskerRight_tensor (Prod.snd f) X.snd Y.snd)
  whisker_assoc X _ _ f Z := Prod.ext
    (MonoidalCategory.whisker_assoc X.fst (Prod.fst f) Z.fst)
    (MonoidalCategory.whisker_assoc X.snd (Prod.snd f) Z.snd)
  whisker_exchange f g := Prod.ext
    (MonoidalCategory.whisker_exchange (Prod.fst f) (Prod.fst g))
    (MonoidalCategory.whisker_exchange (Prod.snd f) (Prod.snd g))
  pentagon W X Y Z := Prod.ext (MonoidalCategory.pentagon W.fst X.fst Y.fst Z.fst)
    (MonoidalCategory.pentagon W.snd X.snd Y.snd Z.snd)
  triangle X Y := Prod.ext (MonoidalCategory.triangle X.fst Y.fst) (triangleSnd X Y)

instance homPreadditive (a b : HalfSum) : Preadditive (a ⟶ b) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)))
  add_comp _ _ _ f f' g :=
    Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1) (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' :=
    Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1) (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

instance homLinear (a b : HalfSum) : Linear ℚ (a ⟶ b) where
  homModule X Y := inferInstanceAs (Module ℚ ((X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)))
  smul_comp _ _ _ r f g :=
    Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1) (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g :=
    Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1) (Linear.comp_smul _ _ _ f.2 r g.2)

instance locallyLinear : Bicategory.LocallyLinear ℚ HalfSum where
  homFinite _ _ := ⟨fun X Y =>
    inferInstanceAs (FiniteDimensional ℚ ((X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)))⟩
  whiskerLeft_add _ _ _ f g := Prod.ext (MonoidalPreadditive.whiskerLeft_add f.1 g.1)
    (MonoidalPreadditive.whiskerLeft_add f.2 g.2)
  whiskerLeft_smul _ _ _ r f := Prod.ext (MonoidalLinear.whiskerLeft_smul _ r f.1)
    (MonoidalLinear.whiskerLeft_smul _ r f.2)
  add_whiskerRight f g _ := Prod.ext (MonoidalPreadditive.add_whiskerRight f.1 g.1)
    (MonoidalPreadditive.add_whiskerRight f.2 g.2)
  smul_whiskerRight r f _ := Prod.ext (MonoidalLinear.smul_whiskerRight r f.1 _)
    (MonoidalLinear.smul_whiskerRight r f.2 _)

/-! ### The categories of 1-morphisms -/

/-- The second space of a 1-morphism that starts or ends at `half` is zero. -/
theorem isZero_snd (h : a = half ∨ b = half) (X : a ⟶ b) : IsZero (Hom.snd X) :=
  h.elim (Hom.isZero_left X) (Hom.isZero_right X)

/-- The second space of a 1-morphism. -/
def second (a b : HalfSum) : (a ⟶ b) ⥤ FGModuleCat.{0} ℚ where
  obj X := Hom.snd X
  map f := Prod.snd f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (second a b).Additive where
  map_add := rfl

/-- A vector space, as a 1-morphism whose second space is zero. -/
def space (a b : HalfSum) : FGModuleCat.{0} ℚ ⥤ (a ⟶ b) where
  obj V := ⟨V, 0, fun _ => isZero_zero _, fun _ => isZero_zero _⟩
  map f := (f, 0)
  map_id _ := Prod.ext rfl ((isZero_zero _).eq_of_src _ _)
  map_comp _ _ := Prod.ext rfl ((isZero_zero _).eq_of_src _ _)

instance : (space a b).Additive where
  map_add := Prod.ext rfl ((isZero_zero _).eq_of_src _ _)

/-- The 1-morphisms that start or end at `half` are the vector spaces. -/
theorem isEquivalence_space (h : a = half ∨ b = half) : (space a b).IsEquivalence where
  faithful := ⟨fun h => congrArg Prod.fst h⟩
  full := ⟨fun f => ⟨Prod.fst f, Prod.ext rfl ((isZero_zero _).eq_of_src _ _)⟩⟩
  essSurj := ⟨fun X => ⟨Hom.fst X,
    ⟨mkIso (Iso.refl _) ((isZero_zero _).iso (isZero_snd h X))⟩⟩⟩

attribute [local instance] VectPair.preadditive

/-- The 1-endomorphisms of `sum` are the pairs of vector spaces. -/
def pair : VectPair ⥤ (sum ⟶ sum) where
  obj V := ⟨V.1, V.2, nofun, nofun⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : pair.Additive where
  map_add := rfl

instance : pair.IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨(Hom.fst X, Hom.snd X), ⟨Iso.refl _⟩⟩⟩

/-- The categories of 1-morphisms are semisimple. -/
theorem isSemisimpleCategory_hom (a b : HalfSum) : IsSemisimpleCategory (a ⟶ b) := by
  have key (h : a = half ∨ b = half) : IsSemisimpleCategory (a ⟶ b) :=
    have := isEquivalence_space h
    Presemisimple.isSemisimpleCategory_of_isEquivalence (space a b)
      (FinSemisimpleLinCat.isFiniteSemisimpleCategory_fgModuleCat ℚ).toIsSemisimpleCategory
  cases a with
  | half => exact key (.inl rfl)
  | sum =>
    cases b with
    | half => exact key (.inr rfl)
    | sum =>
      exact Presemisimple.isSemisimpleCategory_of_isEquivalence pair
        VectPair.isFiniteSemisimpleCategory.toIsSemisimpleCategory

/-! ### Adjoints -/

/-- The second part of the unit of an adjunction. -/
def unitMap (V W : FGModuleCat.{0} ℚ) [ExactPairing V W] : ∀ a : HalfSum, unitSnd a ⟶ V ⊗ W
  | half => 0
  | sum => η_ V W

/-- The second part of the counit of an adjunction. -/
def counitMap (V W : FGModuleCat.{0} ℚ) [ExactPairing V W] : ∀ a : HalfSum, W ⊗ V ⟶ unitSnd a
  | half => 0
  | sum => ε_ V W

/-- Dual vector spaces are adjoint 1-morphisms. -/
def adjunction (X : a ⟶ b) (Y : b ⟶ a) [ExactPairing (Hom.fst X) (Hom.fst Y)]
    [ExactPairing (Hom.snd X) (Hom.snd Y)] : Bicategory.Adjunction X Y where
  unit := (η_ (Hom.fst X) (Hom.fst Y), unitMap (Hom.snd X) (Hom.snd Y) a)
  counit := (ε_ (Hom.fst X) (Hom.fst Y), counitMap (Hom.snd X) (Hom.snd Y) b)
  left_triangle := by
    simp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Category.comp_id,
      Bicategory.id_whiskerRight]
    refine Prod.ext (ExactPairing.evaluation_coevaluation _ _) ?_
    cases a with
    | half => exact ((tensorLeft _).map_isZero (Hom.isZero_left X rfl)).eq_of_src _ _
    | sum =>
      cases b with
      | half => exact ((tensorLeft _).map_isZero (Hom.isZero_right X rfl)).eq_of_src _ _
      | sum => exact ExactPairing.evaluation_coevaluation _ _
  right_triangle := by
    simp only [Bicategory.rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Category.id_comp, Bicategory.id_whiskerRight]
    refine Prod.ext (ExactPairing.coevaluation_evaluation _ _) ?_
    cases a with
    | half => exact ((tensorRight _).map_isZero (Hom.isZero_right Y rfl)).eq_of_src _ _
    | sum =>
      cases b with
      | half => exact ((tensorRight _).map_isZero (Hom.isZero_left Y rfl)).eq_of_src _ _
      | sum => exact ExactPairing.coevaluation_evaluation _ _

/-- A vector space is zero when it is dual to the zero space. -/
theorem isZero_dual {V W : FGModuleCat.{0} ℚ} [ExactPairing V W] (h : IsZero V) : IsZero W := by
  have hz := ((tensorLeft W).map_isZero ((tensorRight W).map_isZero h)).eq_of_tgt (W ◁ η_ V W) 0
  have h' := ExactPairing.coevaluation_evaluation V W
  rw [hz, zero_comp, eq_comm, ← Iso.eq_inv_comp, comp_zero] at h'
  rw [IsZero.iff_id_eq_zero, ← (λ_ W).inv_hom_id, h', zero_comp]

/-- A vector space is zero when the zero space is dual to it. -/
theorem isZero_dual' {V W : FGModuleCat.{0} ℚ} [ExactPairing V W] (h : IsZero W) : IsZero V := by
  have hz := ((tensorLeft V).map_isZero h |> (tensorRight V).map_isZero).eq_of_src
    ((α_ V W V).hom ≫ V ◁ ε_ V W) 0
  have h' := ExactPairing.evaluation_coevaluation V W
  rw [hz, comp_zero, eq_comm, ← Iso.eq_inv_comp, comp_zero] at h'
  rw [IsZero.iff_id_eq_zero, ← (ρ_ V).inv_hom_id, h', zero_comp]

/-- Every 1-morphism has a right adjoint and a left adjoint, given by dual vector spaces. -/
theorem exists_adjunction (X : a ⟶ b) :
    (∃ Y : b ⟶ a, Nonempty (Bicategory.Adjunction X Y)) ∧
      ∃ Y : b ⟶ a, Nonempty (Bicategory.Adjunction Y X) := by
  obtain ⟨V, W, h, h'⟩ := X
  let : HasLeftDual V := BraidedCategory.hasLeftDualOfHasRightDual
  let : HasLeftDual W := BraidedCategory.hasLeftDualOfHasRightDual
  refine ⟨⟨⟨Vᘁ, Wᘁ, fun e => isZero_dual (h' e), fun e => isZero_dual (h e)⟩, ⟨?_⟩⟩,
    ⟨⟨ᘁV, ᘁW, fun e => isZero_dual' (h' e), fun e => isZero_dual' (h e)⟩, ⟨?_⟩⟩⟩
  · have : ExactPairing V Vᘁ := inferInstance
    have : ExactPairing W Wᘁ := inferInstance
    exact adjunction (X := (⟨V, W, h, h'⟩ : Hom a b)) _
  · have : ExactPairing (ᘁV) V := inferInstance
    have : ExactPairing (ᘁW) W := inferInstance
    exact adjunction (Y := (⟨V, W, h, h'⟩ : Hom a b)) _

/-! ### The simple object -/

/-- The line is not zero. -/
theorem not_isZero_line : ¬IsZero (𝟙_ (FGModuleCat.{0} ℚ)) :=
  have := MonoidalSingleObj.simple_unit_fgModuleCat ℚ
  Simple.not_isZero _

/-- The identity of `half`, a line, is simple. -/
theorem simple_id : Simple (𝟙 half) := by
  have := isEquivalence_space (a := half) (b := half) (.inl rfl)
  exact (BraidRep.simple_map_iff (space half half) (𝟙_ _)).2
    (MonoidalSingleObj.simple_unit_fgModuleCat ℚ)

/-- A fully faithful 1-endomorphism of `half` is an equivalence: the unit of the adjunction with
its dual is invertible, and the tensor product is commutative. -/
theorem isEquivalence_of_isFullyFaithful (f : half ⟶ half) (h : Bicategory.IsFullyFaithful f) :
    Bicategory.IsEquivalence f := by
  obtain ⟨hfull, hfaith⟩ := h half
  obtain ⟨g, ⟨adj⟩⟩ := (exists_adjunction f).1
  have := Presemisimple.isIso_unit adj
  exact ⟨g, ⟨asIso adj.unit⟩, ⟨mkIso (X := comp g f) (Y := comp f g)
    (β_ (Hom.fst g) (Hom.fst f)) (β_ (Hom.snd g) (Hom.snd f)) ≪≫ (asIso adj.unit).symm⟩⟩

/-- A 1-morphism from `sum` to `half` is not fully faithful: it forgets the second spaces. -/
theorem not_isFullyFaithful (f : sum ⟶ half) : ¬Bicategory.IsFullyFaithful f := fun h => by
  obtain ⟨-, hfaith⟩ := h sum
  let W : sum ⟶ sum := ⟨0, 𝟙_ _, nofun, nofun⟩
  have hW : IsZero (W ≫ f) := (IsZero.iff_id_eq_zero _).2
    (Prod.ext (((tensorRight (Hom.fst f)).map_isZero (isZero_zero _)).eq_of_src _ _)
      ((isZero_snd (.inr rfl) (W ≫ f)).eq_of_src _ _))
  have h0 : 𝟙 W = 0 := (Bicategory.postcomp sum f).map_injective (hW.eq_of_src _ _)
  exact not_isZero_line ((IsZero.iff_id_eq_zero _).2 (congrArg Prod.snd h0))

/-- The inclusion of `half` into `sum`. -/
def incl : half ⟶ sum :=
  (space half sum).obj (𝟙_ _)

/-- The inclusion of `half` into `sum` is fully faithful. -/
theorem isFullyFaithful_incl : Bicategory.IsFullyFaithful incl := fun c => by
  have h0 (X Y : c ⟶ half) (f g : Hom.snd X ⟶ Hom.snd Y) : f = g :=
    (isZero_snd (.inr rfl) X).eq_of_src _ _
  have h1 (X Y : c ⟶ half) (f g : Hom.snd (X ≫ incl) ⟶ Hom.snd (Y ≫ incl)) : f = g :=
    ((tensorLeft (Hom.snd X)).map_isZero (isZero_zero _)).eq_of_src _ _
  refine ⟨⟨fun {X Y} g => ⟨((ρ_ (Hom.fst X)).inv ≫ Prod.fst g ≫ (ρ_ (Hom.fst Y)).hom, 0),
    Prod.ext ?_ (h1 X Y _ _)⟩⟩, ⟨fun {X Y f g} h => Prod.ext ?_ (h0 X Y _ _)⟩⟩
  · let g' : Hom.fst X ⊗ 𝟙_ _ ⟶ Hom.fst Y ⊗ 𝟙_ _ := Prod.fst g
    have h : (ρ_ _).hom ≫ ((ρ_ _).inv ≫ g' ≫ (ρ_ _).hom) ≫ (ρ_ _).inv = g' := by
      simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]
    exact (MonoidalCategory.whiskerRight_id _).trans h
  · have h : Prod.fst f ▷ 𝟙_ (FGModuleCat.{0} ℚ) = Prod.fst g ▷ 𝟙_ _ := congrArg Prod.fst h
    rw [MonoidalCategory.whiskerRight_id, MonoidalCategory.whiskerRight_id] at h
    exact (cancel_mono _).1 ((cancel_epi _).1 h)

variable [Bicategory.LocallyPointed HalfSum]

/-- The object `half` is simple, and `sum`, which contains it, is not. -/
theorem isSimpleObject_iff : Bicategory.IsSimpleObject ℚ a ↔ a = half := by
  have h0 : ¬Bicategory.IsZeroObject half := fun h =>
    have := simple_id
    Simple.not_isZero (𝟙 half) ((Bicategory.isZeroObject_iff_isZero_id ℚ half).1 h)
  constructor
  · rintro ⟨-, h⟩
    cases a with
    | half => rfl
    | sum =>
      obtain ⟨g, -, ⟨e⟩⟩ := (h half incl isFullyFaithful_incl).resolve_left h0
      exact absurd (((tensorLeft (Hom.snd g)).map_isZero (isZero_zero _)).of_iso
        ((second sum sum).mapIso e).symm) not_isZero_line
  · rintro rfl
    refine ⟨h0, fun b f hf => Or.inr ?_⟩
    cases b with
    | half => exact isEquivalence_of_isFullyFaithful f hf
    | sum => exact absurd hf (not_isFullyFaithful f)

omit [Bicategory.LocallyPointed HalfSum] in
/-- The identity of `sum` is no direct sum of 1-morphisms that pass through `half`: their second
spaces are zero. -/
theorem isEmpty_iso_id {n : ℕ} {Y : Fin n → HalfSum} (hY : ∀ i, Y i = half)
    {ι : ∀ i, Y i ⟶ sum} {ρ : ∀ i, sum ⟶ Y i} {c : Bicone fun i => ρ i ≫ ι i} (hc : c.IsBilimit) :
    IsEmpty (c.pt ≅ 𝟙 sum) := ⟨fun e => by
  have h := congrArg (second sum sum).map (IsBilimit.total hc)
  rw [Functor.map_sum, CategoryTheory.Functor.map_id, Finset.sum_eq_zero fun i _ => ?_,
    eq_comm] at h
  · exact not_isZero_line (((IsZero.iff_id_eq_zero _).2 h).of_iso ((second sum sum).mapIso e).symm)
  · rw [Functor.map_comp]
    have hz : IsZero ((second sum sum).obj (ρ i ≫ ι i)) :=
      (tensorRight (Hom.snd (ι i))).map_isZero (isZero_snd (.inr (hY i)) (ρ i))
    rw [hz.eq_of_tgt ((second sum sum).map (c.π i)) 0, zero_comp]⟩

end HalfSum

end FurtherNotions
