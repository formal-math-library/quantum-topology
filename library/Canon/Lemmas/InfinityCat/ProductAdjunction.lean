import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Products of adjunctions

The product of two adjunctions of quasicategories is an adjunction between the products, and the
components of its counit are the pairs of those of the two counits.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 2.1.7.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, §1.1; Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144;
Riehl–Verity, Infinity category theory from scratch, Proposition 1.3.7.

## Main results

* `InfinityCat.TwoCells.exists_tensorAdjunction`: the product adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.TwoCells

attribute [local instance] homCategoryQCat

open LocalizationExistence (pairEdge)

/-- The product of two transformations. -/
def tensorHomotopy {X X' Y Y' S : SSet.{u}} (h : X ⊗ S ⟶ Y) (k : X' ⊗ S ⟶ Y') :
    (X ⊗ X') ⊗ S ⟶ Y ⊗ Y' :=
  lift ((fst X X' ▷ S) ≫ h) ((snd X X' ▷ S) ≫ k)

/-- An end of a product of transformations is the product of the ends. -/
theorem lift_const_tensorHomotopy {X X' Y Y' S : SSet.{u}} (v : S _⦋0⦌) (h : X ⊗ S ⟶ Y)
    (k : X' ⊗ S ⟶ Y') :
    lift (𝟙 _) (SSet.const v) ≫ tensorHomotopy h k =
      ((lift (𝟙 X) (SSet.const v) ≫ h) ⊗ₘ (lift (𝟙 X') (SSet.const v) ≫ k)) := by
  ext m p <;> rfl

/-- A product of transformations commutes with restriction along a map into the parameters. -/
theorem whiskerLeft_tensorHomotopy {X X' Y Y' S R : SSet.{u}} (j : R ⟶ S) (h : X ⊗ S ⟶ Y)
    (k : X' ⊗ S ⟶ Y') :
    ((X ⊗ X') ◁ j) ≫ tensorHomotopy h k = tensorHomotopy ((X ◁ j) ≫ h) ((X' ◁ j) ≫ k) := by
  ext m p <;> rfl

variable {C C' D D' : SSet.QCat.{u}}

/-- The product of two functors. -/
def tensorMap (F : C ⟶ D) (F' : C' ⟶ D') : timesQCat C C' ⟶ timesQCat D D' :=
  ObjectProperty.homMk (F.hom ⊗ₘ F'.hom)

/-- The product of two adjunctions is an adjunction, with the pairs of the counits as counit. -/
theorem exists_tensorAdjunction {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}
    (adj : InfinityCat.Adjunction F G) (adj' : InfinityCat.Adjunction F' G') :
    ∃ a : Bicategory.Adjunction (tensorMap F F') (tensorMap G G'),
      ∀ (x : D.obj _⦋0⦌) (y : D'.obj _⦋0⦌),
        TwoCells.app a.counit ((x, y) : (timesQCat D D').obj _⦋0⦌) =
          Truncated.HomotopyCategory.homMk (pairEdge
            (componentEdge (f := G ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit adj.ι₁_counit x)
            (componentEdge (f := G' ≫ F') (g := 𝟙 D') adj'.counit adj'.ι₀_counit
              adj'.ι₁_counit y)).toTruncated := by
  obtain ⟨σ, hσ⟩ := adj.left_triangle
  obtain ⟨σ', hσ'⟩ := adj'.left_triangle
  obtain ⟨τ, hτ⟩ := adj.right_triangle
  obtain ⟨τ', hτ'⟩ := adj'.right_triangle
  have u₀ : ι₀ ≫ tensorHomotopy adj.unit adj'.unit =
      (𝟙 (timesQCat C C') : timesQCat C C' ⟶ timesQCat C C').hom := by
    refine (lift_const_tensorHomotopy _ _ _).trans ?_
    refine (congrArg₂ (fun a b => a ⊗ₘ b) adj.ι₀_unit adj'.ι₀_unit).trans ?_
    exact MonoidalCategory.id_tensorHom_id _ _
  have u₁ : ι₁ ≫ tensorHomotopy adj.unit adj'.unit =
      (tensorMap F F' ≫ tensorMap G G').hom := by
    refine (lift_const_tensorHomotopy _ _ _).trans ?_
    refine (congrArg₂ (fun a b => a ⊗ₘ b) adj.ι₁_unit adj'.ι₁_unit).trans ?_
    exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  have c₀ : ι₀ ≫ tensorHomotopy adj.counit adj'.counit =
      (tensorMap G G' ≫ tensorMap F F').hom := by
    refine (lift_const_tensorHomotopy _ _ _).trans ?_
    refine (congrArg₂ (fun a b => a ⊗ₘ b) adj.ι₀_counit adj'.ι₀_counit).trans ?_
    exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  have c₁ : ι₁ ≫ tensorHomotopy adj.counit adj'.counit =
      (𝟙 (timesQCat D D') : timesQCat D D' ⟶ timesQCat D D').hom := by
    refine (lift_const_tensorHomotopy _ _ _).trans ?_
    refine (congrArg₂ (fun a b => a ⊗ₘ b) adj.ι₁_counit adj'.ι₁_counit).trans ?_
    exact MonoidalCategory.id_tensorHom_id _ _
  refine ⟨{
    unit := twoCell (tensorHomotopy adj.unit adj'.unit) u₀ u₁
    counit := twoCell (tensorHomotopy adj.counit adj'.counit) c₀ c₁
    left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 ⟨tensorHomotopy σ σ', ?_, ?_, ?_⟩
    right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 ⟨tensorHomotopy τ τ', ?_, ?_, ?_⟩ },
    fun x y => ?_⟩
  · refine (whiskerLeft_tensorHomotopy _ _ _).trans ?_
    rw [hσ.1, hσ'.1]
    ext m p <;> rfl
  · refine (whiskerLeft_tensorHomotopy _ _ _).trans ?_
    rw [hσ.2.1, hσ'.2.1]
    ext m p <;> rfl
  · refine (whiskerLeft_tensorHomotopy _ _ _).trans ?_
    rw [hσ.2.2, hσ'.2.2]
    ext m p <;> rfl
  · refine (whiskerLeft_tensorHomotopy _ _ _).trans ?_
    rw [hτ.1, hτ'.1]
    ext m p <;> rfl
  · refine (whiskerLeft_tensorHomotopy _ _ _).trans ?_
    rw [hτ.2.1, hτ'.2.1]
    ext m p <;> rfl
  · refine (whiskerLeft_tensorHomotopy _ _ _).trans ?_
    rw [hτ.2.2, hτ'.2.2]
    ext m p <;> rfl
  · refine (app_twoCell _ _ _ _).trans ?_
    exact congrArg (fun d => Truncated.HomotopyCategory.homMk d) (Truncated.Edge.ext rfl)

end InfinityCat.TwoCells
