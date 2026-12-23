import Canon.Lemmas.InfinityCat.Operators.Structure
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of a category of operators

The objects over `{*, 1}` of an ordinary category of operators form a symmetric monoidal
category.  For a symmetric monoidal infinity-category this is the symmetric monoidal structure of
its homotopy category.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20 and Section 2.0.

## Main results

* `InfinityCat.Operators.Colours hP`: the category, with its instances of
  `MonoidalCategory` and `SymmetricCategory`.
-/

universe w u v

open CategoryTheory MonoidalCategory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

theorem tensorMap_id (x y : Colour P) :
    tensorMap hP (𝟙 x) (𝟙 y) = 𝟙 (tensorColour hP x y) :=
  tensorColour_hom_ext hP (by simp [combine_tensorMap])

theorem tensorMap_comp {x₁ y₁ z₁ x₂ y₂ z₂ : Colour P} (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂)
    (g₁ : y₁ ⟶ z₁) (g₂ : y₂ ⟶ z₂) :
    tensorMap hP f₁ f₂ ≫ tensorMap hP g₁ g₂ = tensorMap hP (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  tensorColour_hom_ext hP (by simp [combine_tensorMap, combine_tensorMap_assoc])

/-- The operation from a triple to the bracketing on the left is universal. -/
theorem isUniversalArrow_bracketLeft (x y z : Colour P) :
    IsUniversalArrow P (bracketLeft hP x y z) :=
  isUniversalArrow_combine hP _ (isUniversalArrow_combine hP _
    ((tripleObj_spec hP x y z).2.isUniversalArrow 0)
    ((tripleObj_spec hP x y z).2.isUniversalArrow 1))
    ((tripleObj_spec hP x y z).2.isUniversalArrow 2)

theorem assocIso_naturality {x x' y y' z z' : Colour P} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    tensorMap hP (tensorMap hP f g) h ≫ (assocIso hP x' y' z').hom =
      (assocIso hP x y z).hom ≫ tensorMap hP f (tensorMap hP g h) :=
  colourHom_ext (isUniversalArrow_bracketLeft hP x y z) (by
    simp [bracketLeft, combine_tensorMap, combine_tensorMap_assoc, combine_assocIso,
      combine_assocIso_assoc])

/-- The operation `x ⟶ 1 ⊗ x` is universal. -/
theorem isUniversalArrow_combine_unitLeft (x : Colour P) :
    IsUniversalArrow P (combine hP (unitOp hP x.1) (y := x) (𝟙 x.1)
      (disjoint_noPoint_selection hP _)) :=
  isUniversalArrow_combine hP _ (isUniversalArrow_unitOp hP _) (isUniversalArrow_of_isIso _)

/-- The operation `x ⟶ x ⊗ 1` is universal. -/
theorem isUniversalArrow_combine_unitRight (x : Colour P) :
    IsUniversalArrow P (combine hP (x := x) (𝟙 x.1) (unitOp hP x.1)
      (disjoint_selection_noPoint hP _)) :=
  isUniversalArrow_combine hP _ (isUniversalArrow_of_isIso _) (isUniversalArrow_unitOp hP _)

theorem unitLeft_naturality {x y : Colour P} (f : x ⟶ y) :
    tensorMap hP (𝟙 (unitColour hP)) f ≫ (unitLeft hP y).hom = (unitLeft hP x).hom ≫ f :=
  colourHom_ext (isUniversalArrow_combine_unitLeft hP x) (by
    simp [combine_tensorMap_assoc, combine_unitLeft, combine_unitLeft_assoc])

theorem unitRight_naturality {x y : Colour P} (f : x ⟶ y) :
    tensorMap hP f (𝟙 (unitColour hP)) ≫ (unitRight hP y).hom = (unitRight hP x).hom ≫ f :=
  colourHom_ext (isUniversalArrow_combine_unitRight hP x) (by
    simp [combine_tensorMap_assoc, combine_unitRight, combine_unitRight_assoc])

theorem assocIso_pentagon (v x y z : Colour P) :
    tensorMap hP (assocIso hP v x y).hom (𝟙 z) ≫
        (assocIso hP v (tensorColour hP x y) z).hom ≫
          tensorMap hP (𝟙 v) (assocIso hP x y z).hom =
      (assocIso hP (tensorColour hP v x) y z).hom ≫
        (assocIso hP v x (tensorColour hP y z)).hom := by
  obtain ⟨a, π, ha, hπ⟩ :=
    hP.exists_tuple (fun i : Fin 4 => (![v, x, y, z] i).1) fun i => (![v, x, y, z] i).2
  have dj : ∀ i j : Fin 4, i ≠ j → Disjoint (selection (π i)) (selection (π j)) := by
    intro i j h
    rw [selection_proj (x := ![v, x, y, z]) hπ ha i, selection_proj (x := ![v, x, y, z]) hπ ha j]
    exact (disjoint_rho h).comp _
  let p₀ : a ⟶ v.1 := π 0
  let p₁ : a ⟶ x.1 := π 1
  let p₂ : a ⟶ y.1 := π 2
  let p₃ : a ⟶ z.1 := π 3
  have h₀₁ : Disjoint (selection p₀) (selection p₁) := dj 0 1 (by decide)
  have h₀₂ : Disjoint (selection p₀) (selection p₂) := dj 0 2 (by decide)
  have h₁₂ : Disjoint (selection p₁) (selection p₂) := dj 1 2 (by decide)
  have h₀₃ : Disjoint (selection p₀) (selection p₃) := dj 0 3 (by decide)
  have h₁₃ : Disjoint (selection p₁) (selection p₃) := dj 1 3 (by decide)
  have h₂₃ : Disjoint (selection p₂) (selection p₃) := dj 2 3 (by decide)
  have H₁ : Disjoint (selection (combine hP p₀ p₁ h₀₁)) (selection p₂) := by
    rw [selection_combine, disjoint_union_left]; exact ⟨h₀₂, h₁₂⟩
  have H₂ : Disjoint (selection (combine hP (combine hP p₀ p₁ h₀₁) p₂ H₁)) (selection p₃) := by
    rw [selection_combine, disjoint_union_left, selection_combine, disjoint_union_left]
    exact ⟨⟨h₀₃, h₁₃⟩, h₂₃⟩
  refine colourHom_ext (f := combine hP (combine hP (combine hP p₀ p₁ h₀₁) p₂ H₁) p₃ H₂)
    (isUniversalArrow_combine hP _ (isUniversalArrow_combine hP _ (isUniversalArrow_combine hP _
      (hπ.isUniversalArrow 0) (hπ.isUniversalArrow 1)) (hπ.isUniversalArrow 2))
      (hπ.isUniversalArrow 3)) ?_
  simp [combine_tensorMap, combine_tensorMap_assoc, combine_assocIso, combine_assocIso_assoc]

theorem assocIso_triangle (x y : Colour P) :
    (assocIso hP x (unitColour hP) y).hom ≫ tensorMap hP (𝟙 x) (unitLeft hP y).hom =
      tensorMap hP (unitRight hP x).hom (𝟙 y) := by
  have h := disjoint_pairProj hP x y
  have H : Disjoint (selection (combine hP (pairFst hP x y) (unitOp hP (pairObj hP x y))
      (disjoint_selection_noPoint hP _))) (selection (pairSnd hP x y)) := by
    simpa using h
  refine colourHom_ext (f := combine hP (combine hP (pairFst hP x y) (unitOp hP (pairObj hP x y))
      (disjoint_selection_noPoint hP _)) (pairSnd hP x y) H)
    (isUniversalArrow_combine hP _ (isUniversalArrow_combine hP _
      ((pairObj_spec hP x y).2.isUniversalArrow 0) (isUniversalArrow_unitOp hP _))
      ((pairObj_spec hP x y).2.isUniversalArrow 1)) ?_
  simp [combine_tensorMap, combine_assocIso_assoc, combine_unitLeft, combine_unitRight]

theorem swapHom_swapHom (x y : Colour P) :
    swapHom hP x y ≫ swapHom hP y x = 𝟙 (tensorColour hP x y) :=
  tensorColour_hom_ext hP (by simp [combine_swap, combine_swap_assoc])

theorem swapHom_naturality {x x' y y' : Colour P} (f : x ⟶ x') (g : y ⟶ y') :
    tensorMap hP f g ≫ swapHom hP x' y' = swapHom hP x y ≫ tensorMap hP g f :=
  tensorColour_hom_ext hP (by
    simp [combine_tensorMap, combine_tensorMap_assoc, combine_swap, combine_swap_assoc])

theorem swapHom_hexagon (x y z : Colour P) :
    (assocIso hP x y z).hom ≫ swapHom hP x (tensorColour hP y z) ≫ (assocIso hP y z x).hom =
      tensorMap hP (swapHom hP x y) (𝟙 z) ≫ (assocIso hP y x z).hom ≫
        tensorMap hP (𝟙 y) (swapHom hP x z) :=
  colourHom_ext (isUniversalArrow_bracketLeft hP x y z) (by
    simp [bracketLeft, combine_tensorMap, combine_tensorMap_assoc, combine_assocIso,
      combine_assocIso_assoc, combine_swap, combine_swap_assoc])

/-- The category of objects over `{*, 1}` of a category of operators, with its tensor product. -/
def Colours (_ : IsOperatorCategory P) : Type u :=
  Colour P

noncomputable instance : Category.{v} (Colours hP) :=
  inferInstanceAs (Category.{v} (Colour P))

noncomputable instance : MonoidalCategoryStruct (Colours hP) where
  tensorObj x y := tensorColour hP x y
  whiskerLeft x _ _ g := tensorMap hP (𝟙 x) g
  whiskerRight f y := tensorMap hP f (𝟙 y)
  tensorHom f g := tensorMap hP f g
  tensorUnit := unitColour hP
  associator x y z := assocIso hP x y z
  leftUnitor x := unitLeft hP x
  rightUnitor x := unitRight hP x

noncomputable instance : MonoidalCategory (Colours hP) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun x y => tensorMap_id hP x y)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => tensorMap_comp hP f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => assocIso_naturality hP f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => unitLeft_naturality hP f)
    (rightUnitor_naturality := fun f => unitRight_naturality hP f)
    (pentagon := fun v x y z => assocIso_pentagon hP v x y z)
    (triangle := fun x y => assocIso_triangle hP x y)

/-- The braiding. -/
noncomputable def swapIso (x y : Colours hP) : x ⊗ y ≅ y ⊗ x :=
  ⟨swapHom hP x y, swapHom hP y x, swapHom_swapHom hP x y, swapHom_swapHom hP y x⟩

/-- The hexagon for the braiding of two objects with a third. -/
theorem hexagon_forward (x y z : Colours hP) :
    (α_ x y z).hom ≫ (swapIso hP x (y ⊗ z)).hom ≫ (α_ y z x).hom =
      (swapIso hP x y).hom ▷ z ≫ (α_ y x z).hom ≫ y ◁ (swapIso hP x z).hom :=
  swapHom_hexagon hP x y z

noncomputable instance : SymmetricCategory (Colours hP) where
  braiding := swapIso hP
  braiding_naturality_right x {_ _} f := swapHom_naturality hP (𝟙 x) f
  braiding_naturality_left f z := swapHom_naturality hP f (𝟙 z)
  hexagon_forward := hexagon_forward hP
  hexagon_reverse x y z := by
    have hinv : ∀ a b : Colours hP, (swapIso hP a b).inv = (swapIso hP b a).hom := fun _ _ => rfl
    have h : (α_ z x y ≪≫ swapIso hP z (x ⊗ y) ≪≫ α_ x y z).inv =
        (whiskerRightIso (swapIso hP z x) y ≪≫ α_ x z y ≪≫
          whiskerLeftIso x (swapIso hP z y)).inv :=
      congrArg Iso.inv (Iso.ext (hexagon_forward hP z x y))
    simpa [hinv, Category.assoc] using h
  symmetry x y := swapHom_swapHom hP x y

end Operators

end InfinityCat
