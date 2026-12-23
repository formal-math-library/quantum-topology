import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# A criterion for the Baer sum

Three extensions of `N` by `A` have classes with `e = e₁ + e₂` as soon as the difference of the
kernel components extends to their common fibre product over `N`. This avoids forming the Baer
sum when the extensions are given by local data: only a morphism to `A` has to be glued.

* `CategoryTheory.ShortComplex.ShortExact.extClass_eq_add_of_defect`: the criterion.
-/

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

open Limits Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A N E E₁ E₂ : C}
  {f : A ⟶ E} {g : E ⟶ N} {w₀ : f ≫ g = 0} {f₁ : A ⟶ E₁} {g₁ : E₁ ⟶ N} {w₁ : f₁ ≫ g₁ = 0}
  {f₂ : A ⟶ E₂} {g₂ : E₂ ⟶ N} {w₂ : f₂ ≫ g₂ = 0}

/-- If on the triple fibre product over `N` some morphism to `A` restricts on the kernels to
`a - a₁ - a₂`, then the class of the first extension is the sum of those of the other two. -/
theorem extClass_eq_add_of_defect (h : (ShortComplex.mk f g w₀).ShortExact)
    (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact)
    (δ : pullback (pullback.fst g₁ g₂ ≫ g₁) g ⟶ A)
    (hδ : ∀ {Z : C} (z : Z ⟶ pullback (pullback.fst g₁ g₂ ≫ g₁) g) (a a₁ a₂ : Z ⟶ A),
      z ≫ pullback.snd _ _ = a ≫ f → z ≫ pullback.fst _ _ ≫ pullback.fst g₁ g₂ = a₁ ≫ f₁ →
      z ≫ pullback.fst _ _ ≫ pullback.snd g₁ g₂ = a₂ ≫ f₂ → z ≫ δ = a - a₁ - a₂) :
    h.extClass = h₁.extClass + h₂.extClass := by
  have : Epi g := h.epi_g
  have : Epi g₁ := h₁.epi_g
  have : Epi g₂ := h₂.epi_g
  set r := pullback.fst g₁ g₂ ≫ g₁
  have : Epi r := epi_comp _ _
  set π := pullback.snd r g ≫ g
  have : Epi π := epi_comp _ _
  have hT : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
  have hr : pullback.fst r g ≫ pullback.fst g₁ g₂ ≫ g₁ = π := pullback.condition
  have hr₂ : pullback.fst r g ≫ pullback.snd g₁ g₂ ≫ g₂ = π := by
    rw [← pullback.condition (f := g₁) (g := g₂)]
    exact hr
  have := h.mono_f
  have := h₁.mono_f
  have := h₂.mono_f
  let a := h.exact.lift (kernel.ι π ≫ pullback.snd r g)
    (by rw [Category.assoc]; exact kernel.condition π)
  let a₁ := h₁.exact.lift (kernel.ι π ≫ pullback.fst r g ≫ pullback.fst g₁ g₂)
    (by simp only [Category.assoc]; rw [hr, kernel.condition])
  let a₂ := h₂.exact.lift (kernel.ι π ≫ pullback.fst r g ≫ pullback.snd g₁ g₂)
    (by simp only [Category.assoc]; rw [hr₂, kernel.condition])
  have e := extClass_naturality hT h
    { τ₁ := a
      τ₂ := pullback.snd r g
      τ₃ := 𝟙 N
      comm₁₂ := h.exact.lift_f _ _
      comm₂₃ := (Category.comp_id π).symm }
  have e₁ := extClass_naturality hT h₁
    { τ₁ := a₁
      τ₂ := pullback.fst r g ≫ pullback.fst g₁ g₂
      τ₃ := 𝟙 N
      comm₁₂ := h₁.exact.lift_f _ _
      comm₂₃ := by simp [hr] }
  have e₂ := extClass_naturality hT h₂
    { τ₁ := a₂
      τ₂ := pullback.fst r g ≫ pullback.snd g₁ g₂
      τ₃ := 𝟙 N
      comm₁₂ := h₂.exact.lift_f _ _
      comm₂₃ := by simp [hr₂] }
  dsimp only at e e₁ e₂
  rw [Ext.mk₀_id_comp] at e e₁ e₂
  have hsum : kernel.ι π ≫ δ = a - a₁ - a₂ :=
    hδ _ a a₁ a₂ (h.exact.lift_f _ _).symm (h₁.exact.lift_f _ _).symm (h₂.exact.lift_f _ _).symm
  have h0 : hT.extClass.comp (Ext.mk₀ (kernel.ι π ≫ δ)) (add_zero 1) = 0 := by
    rw [← Ext.mk₀_comp_mk₀]
    exact hT.extClass_comp_assoc (Ext.mk₀ δ) (h := add_zero 1)
  rw [hsum, sub_sub, sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.mk₀_add] at h0
  simp only [Ext.comp_neg, Ext.comp_add, e, e₁, e₂] at h0
  exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h0)

end CategoryTheory.ShortComplex.ShortExact
