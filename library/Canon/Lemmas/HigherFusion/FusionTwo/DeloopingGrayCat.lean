import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.Bicategory.Semistrict.Basic
import Canon.Lemmas.DouglasReutter.Strictification.Prefusion
import Canon.TensorCat.Centralizer

/-!
# The delooping of a braided fusion category as a linear Gray category

The signed words of a braided fusion category `C` form a strict 2-category with one object, and
the braiding makes it a linear Gray category on one object whose endomorphisms of the unit are
the words.

## Main definitions

* `HigherFusion.Delooping.twoCat k C`: the 2-category.
* `HigherFusion.Delooping.grayCat k C`: the linear Gray category on one object.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter

namespace HigherFusion.Delooping

variable (k : Type w) [Field k] (C : Type u) [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [TensorCat.IsFusion k C]

/-- The linear 2-category with one object whose 1-morphisms are the words of `C`. -/
def twoCat : LinearTwoCat.{w, u} k where
  Obj := Deloop C
  locallyLinear := Deloop.locallyLinear k

variable [BraidedCategory C]

/-- Tensoring with the only object, the identity 2-functor. -/
def tensorWith (f : twoCat k C → twoCat k C) : LinearTwoFun (twoCat k C) (twoCat k C) f where
  map _ _ := 𝟭 (SignedWord C)
  linear x y := ⟨inferInstanceAs (𝟭 (x ⟶ y)).Additive, inferInstanceAs ((𝟭 (x ⟶ y)).Linear k)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The delooping of a braided fusion category: one object, the words as endomorphisms of the
unit and the braiding as interchange. -/
noncomputable def grayCat : LinearGrayCat.{w, u} k (Fin 1) where
  hom _ _ := twoCat k C
  unit _ := ⟨⟩
  tensor _ _ := ⟨⟩
  tensor_assoc _ _ _ := rfl
  unit_tensor _ := rfl
  tensor_unit _ := rfl
  left _ := tensorWith k C _
  right _ := tensorWith k C _
  left_unit _ _ := HEq.rfl
  right_unit _ _ := HEq.rfl
  left_tensor _ _ _ _ := HEq.rfl
  right_tensor _ _ _ _ := HEq.rfl
  left_right _ _ _ _ := HEq.rfl
  interchange f g := (Deloop.semistrict C).toGrayMonoid.interchange f g
  interchange_natural_left η g :=
    (Deloop.semistrict C).toGrayMonoid.interchange_naturality_left η g
  interchange_natural_right f _ _ θ :=
    (Deloop.semistrict C).toGrayMonoid.interchange_naturality_right f θ
  interchange_comp_left f f' g := (Deloop.semistrict C).toGrayMonoid.interchange_comp_left f f' g
  interchange_comp_right f g g' := (Deloop.semistrict C).toGrayMonoid.interchange_comp_right f g g'
  left_interchange := @fun _ _ _ _ _ _ _ _ _ f g =>
    (Deloop.semistrict C).toGrayMonoid.leftTensor_interchange ⟨⟩ f g
  right_interchange := @fun _ _ _ _ _ _ _ _ _ f g =>
    (Deloop.semistrict C).toGrayMonoid.rightTensor_interchange ⟨⟩ f g
  middle_interchange := @fun _ _ _ _ _ _ _ _ _ f g =>
    (Deloop.semistrict C).toGrayMonoid.interchange_middle ⟨⟩ f g

variable {k C}

/-- The exchange of a word with another past the only object is a braiding of words. -/
theorem swapLeft_hom (z : (grayCat k C).EndUnit 0) {x y : (grayCat k C).hom 0 0} (f : x ⟶ y) :
    ((grayCat k C).swapLeft z f).hom =
      (@BraidedCategory.braiding (SignedWord C) _ _ _ z f).hom := rfl

/-- The exchange on the other side is the inverse of the opposite braiding of words. -/
theorem swapRight_hom (z : (grayCat k C).EndUnit 0) {x y : (grayCat k C).hom 0 0} (f : x ⟶ y) :
    ((grayCat k C).swapRight z f).hom =
      (@BraidedCategory.braiding (SignedWord C) _ _ _ f z).inv := rfl

variable (k C) in
/-- The words as endomorphisms of the unit. -/
def toEndUnit (i : Fin 1) : SignedWord C ⥤ (grayCat k C).EndUnit i := 𝟭 (SignedWord C)

noncomputable instance (i : Fin 1) : (toEndUnit k C i).Monoidal :=
  CategoryTheory.Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun u v w => by
        exact (by simp : 𝟙 (u ⊗ v) ▷ w ≫ 𝟙 ((u ⊗ v) ⊗ w) ≫ (α_ u v w).hom =
          (α_ u v w).hom ≫ u ◁ 𝟙 (v ⊗ w) ≫ 𝟙 (u ⊗ (v ⊗ w)))
      left_unitality := fun u => by
        exact (by simp : (λ_ u).hom = 𝟙 (𝟙_ _) ▷ u ≫ 𝟙 (𝟙_ _ ⊗ u) ≫ (λ_ u).hom)
      right_unitality := fun u => by
        exact (by simp : (ρ_ u).hom = u ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (u ⊗ 𝟙_ _) ≫ (ρ_ u).hom) }

/-- The braiding of the endomorphisms of the unit of the delooping is that of the words. -/
noncomputable instance (i : Fin 1) : (toEndUnit k C i).Braided where
  braided u v := by
    refine ((Category.id_comp _).trans ?_).trans (Category.comp_id _).symm
    exact (eq_of_heq (((grayCat k C).grayMonoid i).endUnitBraiding_inv
      ((toEndUnit k C i).obj v) ((toEndUnit k C i).obj u))).symm

/-- A transparent word with identity half-braidings is a central endomorphism. -/
noncomputable def centralEnd (z : SignedWord C)
    (hz : TensorCat.mugerCenter (SignedWord C) z) : (grayCat k C).CentralEnd where
  app _ := z
  halfBraiding {i j} _ := Iso.refl z
  natural {i j x y} f := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change @MonoidalCategoryStruct.whiskerRight (SignedWord C) _ _ _ _
        (𝟙 (z : SignedWord C)) f ≫
        ((grayCat k C).swapLeft z f).hom =
      ((grayCat k C).swapRight z f).hom ≫
        @MonoidalCategoryStruct.whiskerLeft (SignedWord C) _ _ f _ _ (𝟙 (z : SignedWord C))
    refine ((congrArg (· ≫ _) (@MonoidalCategory.id_whiskerRight (SignedWord C) _ _ z f)).trans
      (Category.id_comp _)).trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
        (@MonoidalCategory.whiskerLeft_id (SignedWord C) _ _ f z)).trans (Category.comp_id _)).symm)
    exact (Iso.comp_hom_eq_id _).1 (hz (f : SignedWord C) trivial)
  tensor {i j l} _ _ := by
    change 𝟙 (z : SignedWord C) = 𝟙 z ≫ 𝟙 z ≫ 𝟙 z ≫ 𝟙 z ≫ 𝟙 z
    simp only [Category.comp_id]

section CentralFunctor

variable {E : Type*} [Category E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (j : E ⥤ SignedWord C) [j.Braided] [j.Additive] [j.Linear k]
  (hj : ∀ e, TensorCat.mugerCenter (SignedWord C) (j.obj e))

/-- A braided linear functor to transparent words, as a central functor to the delooping. -/
noncomputable def centralFunctor : (grayCat k C).CentralFunctor E where
  fn i := j ⋙ toEndUnit k C i
  linear i := ⟨inferInstanceAs (j ⋙ 𝟭 _).Additive, inferInstanceAs ((j ⋙ 𝟭 _).Linear k)⟩
  halfBraiding e {_ _} _ := Iso.refl (j.obj e)
  natural e {_ _ _ _} f := (centralEnd (j.obj e) (hj e)).natural f
  tensor e {_ _ _} x y := (centralEnd (j.obj e) (hj e)).tensor x y
  natural_hom := @fun _ _ a _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  monoidal e e' {_ _} _ := by
    change (𝟙 _ ≫ Functor.LaxMonoidal.μ j e e') ≫ 𝟙 _ =
      𝟙 _ ≫ @MonoidalCategoryStruct.whiskerRight (SignedWord C) _ _ _ _ (𝟙 (j.obj e)) (j.obj e') ≫
        @MonoidalCategoryStruct.whiskerLeft (SignedWord C) _ _ (j.obj e) _ _ (𝟙 (j.obj e')) ≫
          𝟙 _ ≫ (𝟙 _ ≫ Functor.LaxMonoidal.μ j e e')
    simp

end CentralFunctor

omit [Preadditive C] in
/-- An automorphism of a word that is its own square and intertwines both braidings with every
word makes the word transparent. -/
theorem mugerCenter_of_halfBraiding (w : SignedWord C) (h : w ≅ w)
    (h₁ : h.hom = 𝟙 w ≫ h.hom ≫ 𝟙 w ≫ h.hom ≫ 𝟙 w)
    (h₂ : ∀ f : SignedWord C, h.hom ▷ f ≫ (β_ w f).hom = (β_ f w).inv ≫ f ◁ h.hom) :
    TensorCat.mugerCenter (SignedWord C) w := by
  simp only [Category.id_comp, Category.comp_id] at h₁
  have e : h.hom = 𝟙 w := ((cancel_epi h.hom).1 ((Category.comp_id _).trans h₁)).symm
  intro f _
  have h₃ := h₂ f
  rw [e, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h₃
  exact (Iso.comp_hom_eq_id _).2 h₃

/-- The word of a central endomorphism of the delooping is transparent. -/
theorem mugerCenter_app (z : (grayCat k C).CentralEnd) :
    TensorCat.mugerCenter (SignedWord C) (z.app 0) :=
  let x₀ : (grayCat k C).hom 0 0 := (grayCat k C).unit 0
  mugerCenter_of_halfBraiding (z.app 0) (z.halfBraiding x₀) (z.tensor x₀ x₀)
    fun f => z.natural (x := x₀) (y := x₀) f

end HigherFusion.Delooping
