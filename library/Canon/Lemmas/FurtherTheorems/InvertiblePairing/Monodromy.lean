/-
The automorphism of the identity functor of a braided monoidal category that an invertible object
defines by its double braidings.
-/
import Canon.Lemmas.TensorCat.InvertibleIso
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Double braidings with an invertible object

Let `X` be an invertible object of a braided monoidal category. Tensoring with `X` is faithful, so
there is at most one endomorphism `a` of an object `Y` for which `a ⊗ X` is the double braiding of
`Y` with `X`. It exists: it is the double braiding tensored with a right dual of `X` and closed up
along the coevaluation. These endomorphisms form a monoidal natural automorphism of the identity
functor, which is multiplicative in `X`.

* `FurtherTheorems.closedMonodromy`: the double braiding closed up along a coevaluation;
* `FurtherTheorems.closedMonodromy_whiskerRight`: tensored with `X` it is the double braiding, and it
  is the only endomorphism with this property (`FurtherTheorems.eq_closedMonodromy`);
* `FurtherTheorems.exists_aut_whiskerRight_eq_doubleBraiding`: the monoidal natural automorphism;
* `FurtherTheorems.exists_monoidHom_aut_identity`: the homomorphism from the group of isomorphism
  classes of invertible objects to the group of monoidal natural automorphisms of the identity
  functor.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace FurtherTheorems

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring on the right with an invertible object is faithful. -/
theorem whiskerRight_injective {X : C} (hX : TensorCat.IsInvertible X) {Y Z : C} {f g : Y ⟶ Z}
    (h : f ▷ X = g ▷ X) : f = g := by
  obtain ⟨W, _, -, hη⟩ := hX
  have h1 : ∀ t : Y ⟶ Z, t = (ρ_ Y).inv ≫ Y ◁ η_ X W ≫ (α_ Y X W).inv ≫ t ▷ X ▷ W ≫
      (α_ Z X W).hom ≫ Z ◁ inv (η_ X W) ≫ (ρ_ Z).hom := fun t => by
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    simp
  rw [h1 f, h1 g, h]

variable [BraidedCategory C]

/-- The double braiding of `Y` with `X`, closed up along the coevaluation of `X` with its right
dual `X'`: the composite of `Y ⟶ Y ⊗ X ⊗ X'`, the double braiding on the first two factors, and
the inverse of the first morphism. -/
noncomputable def closedMonodromy (X X' Y : C) [ExactPairing X X'] [IsIso (η_ X X')] : Y ⟶ Y :=
  (ρ_ Y).inv ≫ Y ◁ η_ X X' ≫ (α_ Y X X').inv ≫ ((β_ Y X).hom ≫ (β_ X Y).hom) ▷ X' ≫
    (α_ Y X X').hom ≫ Y ◁ inv (η_ X X') ≫ (ρ_ Y).hom

/-- The closed double braiding of `Y` with an invertible object `X`, tensored with `X`, is the
double braiding. -/
theorem closedMonodromy_whiskerRight {X X' : C} [ExactPairing X X'] [IsIso (η_ X X')]
    (hX' : TensorCat.IsInvertible X') (Y : C) :
    closedMonodromy X X' Y ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom := by
  refine whiskerRight_injective hX' ?_
  rw [← cancel_mono (α_ Y X X').hom, ← cancel_epi ((ρ_ Y).inv ≫ Y ◁ η_ X X' ≫ (α_ Y X X').inv),
    ← cancel_mono (Y ◁ inv (η_ X X') ≫ (ρ_ Y).hom)]
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  simp [closedMonodromy]

/-- An endomorphism of `Y` that becomes the double braiding with an invertible object `X` when it
is tensored with `X` is the closed double braiding. -/
theorem eq_closedMonodromy {X X' : C} [ExactPairing X X'] [IsIso (η_ X X')] [IsIso (ε_ X X')]
    {Y : C} {a : Y ⟶ Y} (ha : a ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom) : a = closedMonodromy X X' Y :=
  whiskerRight_injective ⟨X', ‹_›, ‹_›, ‹_›⟩ (ha.trans (closedMonodromy_whiskerRight
    (TensorCat.IsInvertible.of_tensorIso (asIso (ε_ X X')) (asIso (η_ X X')).symm) Y).symm)

section Monodromy

variable {X : C}

/-- The double braiding with `X` is natural. -/
theorem whiskerRight_comp_doubleBraiding {Y Z : C} (f : Y ⟶ Z) :
    f ▷ X ≫ (β_ Z X).hom ≫ (β_ X Z).hom = (β_ Y X).hom ≫ (β_ X Y).hom ≫ f ▷ X := by
  rw [braiding_naturality_left_assoc, braiding_naturality_right]

/-- If `a ⊗ X` and `b ⊗ X` are the double braidings of `Y` and `Z` with `X`, then `(a ⊗ b) ⊗ X` is
the double braiding of `Y ⊗ Z` with `X`. -/
theorem tensorHom_whiskerRight_eq_doubleBraiding {Y Z : C} {a : Y ⟶ Y} {b : Z ⟶ Z}
    (ha : a ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom) (hb : b ▷ X = (β_ Z X).hom ≫ (β_ X Z).hom) :
    (a ⊗ₘ b) ▷ X = (β_ (Y ⊗ Z) X).hom ≫ (β_ X (Y ⊗ Z)).hom := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, ← ha, ← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc,
    ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, ← hb]
  simp [MonoidalCategory.tensorHom_def']

/-- The double braiding of the unit object with `X` is trivial. -/
theorem doubleBraiding_unit : (β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ X) := by
  simp

/-- If `a ⊗ X₁` and `b ⊗ X₂` are the double braidings of `Y` with `X₁` and `X₂`, then
`(a ≫ b) ⊗ (X₁ ⊗ X₂)` is the double braiding of `Y` with `X₁ ⊗ X₂`. -/
theorem comp_whiskerRight_eq_doubleBraiding {X₁ X₂ Y : C} {a b : Y ⟶ Y}
    (ha : a ▷ X₁ = (β_ Y X₁).hom ≫ (β_ X₁ Y).hom) (hb : b ▷ X₂ = (β_ Y X₂).hom ≫ (β_ X₂ Y).hom) :
    (a ≫ b) ▷ (X₁ ⊗ X₂) = (β_ Y (X₁ ⊗ X₂)).hom ≫ (β_ (X₁ ⊗ X₂) Y).hom := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, ← hb, associator_inv_naturality_middle_assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, braiding_naturality_right, ← reassoc_of% ha]
  simp

end Monodromy

/-- An invertible object `X` defines a monoidal natural automorphism `a` of the identity functor
for which `a_Y ⊗ X` is the double braiding of `Y` with `X`. -/
theorem exists_aut_whiskerRight_eq_doubleBraiding {X : C} (hX : TensorCat.IsInvertible X) :
    ∃ ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)), ∀ Y : C,
      (ψ.hom.hom.app Y : Y ⟶ Y) ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom := by
  obtain ⟨X', hp, hε, hη⟩ := id hX
  have hX' : TensorCat.IsInvertible X' :=
    TensorCat.IsInvertible.of_tensorIso (asIso (ε_ X X')) (asIso (η_ X X')).symm
  have key := closedMonodromy_whiskerRight (X := X) hX'
  have : ∀ Y, IsIso (closedMonodromy X X' Y) := fun Y => by
    unfold closedMonodromy
    infer_instance
  let e : ∀ Y : C, Y ≅ Y := fun Y => asIso (closedMonodromy X X' Y)
  refine ⟨LaxMonoidalFunctor.isoOfComponents e
    (fun {Y Z} f => whiskerRight_injective hX ?_) (whiskerRight_injective hX ?_)
    fun Y Z => whiskerRight_injective hX ?_, key⟩
  · change (f ≫ closedMonodromy X X' Z) ▷ X = (closedMonodromy X X' Y ≫ f) ▷ X
    rw [comp_whiskerRight, comp_whiskerRight, key, key, whiskerRight_comp_doubleBraiding,
      Category.assoc]
  · change (𝟙 (𝟙_ C) ≫ closedMonodromy X X' (𝟙_ C)) ▷ X = 𝟙 (𝟙_ C) ▷ X
    rw [Category.id_comp, key, doubleBraiding_unit, id_whiskerRight]
  · change (𝟙 (Y ⊗ Z) ≫ closedMonodromy X X' (Y ⊗ Z)) ▷ X =
      ((closedMonodromy X X' Y ⊗ₘ closedMonodromy X X' Z) ≫ 𝟙 (Y ⊗ Z)) ▷ X
    rw [Category.id_comp, Category.comp_id, key,
      tensorHom_whiskerRight_eq_doubleBraiding (key Y) (key Z)]

omit [BraidedCategory C] in
/-- An object whose isomorphism class is a unit is invertible. -/
theorem isInvertible_of_toSkeleton_eq {X : C} {g : (Skeleton C)ˣ} (h : toSkeleton X = g.1) :
    TensorCat.IsInvertible X :=
  (exists_exactPairing_isIso_iff X).2 ((isUnit_toSkeleton_iff X).1 (h ▸ g.isUnit))

/-- If `a ⊗ X` is the double braiding of `Y` with `X`, the same holds for every object isomorphic
to `X`. -/
theorem whiskerRight_eq_doubleBraiding_of_iso {X X' Y : C} (i : X ≅ X') {a : Y ⟶ Y}
    (ha : a ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom) : a ▷ X' = (β_ Y X').hom ≫ (β_ X' Y).hom := by
  rw [← cancel_epi (Y ◁ i.hom), whisker_exchange, ha, braiding_naturality_right_assoc,
    braiding_naturality_left, Category.assoc]

variable (C) in
/-- **The double braidings with the invertible objects.** There is a homomorphism from the group
of isomorphism classes of invertible objects of a braided monoidal category to the group of
monoidal natural automorphisms of its identity functor. It sends the class of `X` to the
automorphism `a` for which `a_Y ⊗ X` is the double braiding of `Y` with `X`. -/
theorem exists_monoidHom_aut_identity :
    ∃ α : (Skeleton C)ˣ →* Aut (LaxMonoidalFunctor.of (𝟭 C)),
      ∀ (g : (Skeleton C)ˣ) (X : C), toSkeleton X = g.1 → ∀ Y : C,
        ((α g).hom.hom.app Y : Y ⟶ Y) ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom := by
  have hex : ∀ g : (Skeleton C)ˣ, ∃ ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)),
      ∀ X : C, toSkeleton X = g.1 → ∀ Y : C,
        (ψ.hom.hom.app Y : Y ⟶ Y) ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom := fun g => by
    obtain ⟨ψ, hψ⟩ := exists_aut_whiskerRight_eq_doubleBraiding
      (isInvertible_of_toSkeleton_eq (toSkeleton_fromSkeleton_obj g.1))
    refine ⟨ψ, fun X hX Y => ?_⟩
    obtain ⟨i⟩ : Nonempty ((fromSkeleton C).obj g.1 ≅ X) :=
      Quotient.exact (s := isIsomorphicSetoid C) ((toSkeleton_fromSkeleton_obj g.1).trans hX.symm)
    exact whiskerRight_eq_doubleBraiding_of_iso i (hψ Y)
  choose α hα using hex
  refine ⟨MonoidHom.mk' α fun g h => ?_, hα⟩
  refine Iso.ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun Y => ?_)))
  let X₁ := (fromSkeleton C).obj g.1
  let X₂ := (fromSkeleton C).obj h.1
  have h₁ : toSkeleton X₁ = g.1 := toSkeleton_fromSkeleton_obj g.1
  have h₂ : toSkeleton X₂ = h.1 := toSkeleton_fromSkeleton_obj h.1
  have h₁₂ : toSkeleton (X₁ ⊗ X₂) = (g * h).1 := by
    rw [Skeleton.toSkeleton_tensorObj, h₁, h₂, Units.val_mul]
  refine whiskerRight_injective (isInvertible_of_toSkeleton_eq h₁₂) ?_
  refine (hα _ _ h₁₂ Y).trans (Eq.trans ?_ (congrArg (· ▷ (X₁ ⊗ X₂))
    ((α h).hom.hom.naturality ((α g).hom.hom.app Y))))
  exact (comp_whiskerRight_eq_doubleBraiding (hα g X₁ h₁ Y) (hα h X₂ h₂ Y)).symm

end FurtherTheorems
