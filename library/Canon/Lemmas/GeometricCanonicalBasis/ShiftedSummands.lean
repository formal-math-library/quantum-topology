import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Direct sums of shifted objects

Morphisms `f j : X ⟶ (N j)⟦u j⟧` and `g j : N j ⟶ X⟦-u j⟧` that behave like the projections to the
summands and the inclusions show that `X` is the direct sum of the objects `(N j)⟦u j⟧`.
-/

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] [HasShift C ℤ]

/-- The identity of `A⟦u⟧`, as a morphism of degree `u` to `A`, has an inverse of degree `-u`. -/
theorem exists_shiftedHom_comp_eq_id (A : C) (u : ℤ) : ∃ σ : ShiftedHom A (A⟦u⟧) (-u),
    ShiftedHom.comp (X := A⟦u⟧) (Y := A) (𝟙 (A⟦u⟧)) σ (neg_add_cancel u) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (A⟦u⟧)) := by
  obtain ⟨σ, hσ⟩ := (shiftFunctor C u).map_surjective (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (A⟦u⟧)) ≫
    (shiftFunctorAdd' C (-u) u 0 (neg_add_cancel u)).hom.app _)
  refine ⟨σ, ?_⟩
  rw [ShiftedHom.comp, hσ]
  simp

/-- A composition of morphisms of degrees `u` and `v` is a composition with a morphism from `A⟦u⟧`.
-/
theorem shiftedHom_comp_eq {X A Z : C} {u v w : ℤ} (f : ShiftedHom X A u) (z : ShiftedHom A Z v)
    (e : v + u = w) : f.comp z e =
      f ≫ ShiftedHom.comp (X := A⟦u⟧) (Y := A) (𝟙 (A⟦u⟧)) z e := by
  simp [ShiftedHom.comp]

/-- A composition with a morphism of degree zero. -/
theorem comp_mk₀_eq {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ ShiftedHom.mk₀ (0 : ℤ) rfl g = ShiftedHom.mk₀ (0 : ℤ) rfl (f ≫ g) := by
  simp [ShiftedHom.mk₀]

variable [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C]

/-- Morphisms of degree `u j` and `-u j` that behave like projections and inclusions decompose an
object into shifted summands. -/
theorem nonempty_iso_biproduct_shift {X : C} {n : ℕ} {N : Fin n → C} {u : Fin n → ℤ}
    (f : ∀ j, ShiftedHom X (N j) (u j)) (g : ∀ j, ShiftedHom (N j) X (-u j))
    (hfg : ∑ j, (f j).comp (g j) (neg_add_cancel (u j)) = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X))
    (hgf : ∀ j, (g j).comp (f j) (add_neg_cancel (u j)) = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (N j)))
    (h0 : ∀ j k, j ≠ k → (g j).comp (f k) rfl = 0) : Nonempty (X ≅ ⨁ fun j => (N j)⟦u j⟧) := by
  choose σ hσ using fun j => exists_shiftedHom_comp_eq_id (N j) (u j)
  let τ (j) : ShiftedHom ((N j)⟦u j⟧) (N j) (u j) := 𝟙 ((N j)⟦u j⟧)
  let g' (j) : (N j)⟦u j⟧ ⟶ X := (ShiftedHom.homEquiv (0 : ℤ) rfl).symm
    ((τ j).comp (g j) (neg_add_cancel (u j)))
  have hg' (j) : ShiftedHom.mk₀ (0 : ℤ) rfl (g' j) = (τ j).comp (g j) (neg_add_cancel (u j)) :=
    (ShiftedHom.homEquiv (0 : ℤ) rfl).apply_symm_apply _
  have hinj {A B : C} {f g : A ⟶ B}
      (h : ShiftedHom.mk₀ (0 : ℤ) rfl f = ShiftedHom.mk₀ (0 : ℤ) rfl g) :
      f = g := (ShiftedHom.homEquiv (0 : ℤ) rfl).injective h
  have hf (j) : ShiftedHom.mk₀ (0 : ℤ) rfl (X := X) (Y := (N j)⟦u j⟧) (f j) =
      (f j).comp (σ j) (neg_add_cancel (u j)) := by
    rw [shiftedHom_comp_eq, hσ, comp_mk₀_eq, Category.comp_id]
  have hgf' (j k) : ShiftedHom.mk₀ (0 : ℤ) rfl (g' j ≫ f k) =
      (τ j).comp (((g j).comp (f k) rfl).comp (σ k) (by lia : -u k + (u k + -u j) = -u j))
        (neg_add_cancel (u j)) := by
    rw [← comp_mk₀_eq, hf, ← ShiftedHom.mk₀_comp 0 rfl, hg',
      ShiftedHom.comp_assoc _ _ _ _ (zero_add _) (by simp),
      ShiftedHom.comp_assoc _ _ _ rfl (neg_add_cancel (u k)) (by simp)]
  refine ⟨⟨biproduct.lift f, biproduct.desc g', ?_, ?_⟩⟩
  · rw [biproduct.lift_desc]
    refine hinj (Eq.trans ?_ hfg)
    have h1 (j) : (f j).comp (g j) (neg_add_cancel (u j)) =
        ShiftedHom.mk₀ (0 : ℤ) rfl (f j ≫ g' j) := by
      rw [shiftedHom_comp_eq, ← comp_mk₀_eq, hg']
    simp only [h1, ShiftedHom.mk₀, Preadditive.sum_comp]
  · ext k j
    rw [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    refine hinj ((hgf' j k).trans ?_)
    by_cases h : j = k
    · subst h
      have h1 (w : ℤ) (e : u j + -u j = w) :
          (g j).comp (f j) e = ShiftedHom.mk₀ w (by rw [← e, add_neg_cancel]) (𝟙 (N j)) := by
        obtain rfl : w = 0 := by rw [← e, add_neg_cancel]
        exact hgf j
      rw [h1, ShiftedHom.mk₀_id_comp, biproduct.ι_π_self]
      exact hσ j
    · rw [biproduct.ι_π_ne _ h, h0 j k h]
      simp

end ComparisonTheorems.GeometricCanonicalBasis
