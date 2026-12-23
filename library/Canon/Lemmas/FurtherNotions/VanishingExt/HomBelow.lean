/-
Vanishing of morphisms of low degree in a pretriangulated category.
-/
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Morphisms of low degree

`HasNoHomBelow a M Y` says that there are no morphisms from `M` to `Y` of degree below `a`, in a
category with a shift.  In a pretriangulated category this passes to the third term of a
distinguished triangle, with a change of `a`.
-/

open CategoryTheory Limits Pretriangulated

namespace FurtherNotions.VanishingExt

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]

/-- There are no morphisms from `M` to `Y` of degree below `a`. -/
def HasNoHomBelow (a : ℤ) (M Y : C) : Prop :=
  ∀ m < a, ∀ φ : M ⟶ Y⟦m⟧, φ = 0

namespace HasNoHomBelow

variable {a b : ℤ} {M N Y Z : C}

/-- If there are no morphisms of degree below `b`, then there are none of degree below a smaller
number. -/
theorem mono (h : HasNoHomBelow b M Y) (hab : a ≤ b) : HasNoHomBelow a M Y :=
  fun m hm => h m (hm.trans_le hab)

/-- It only depends on the target up to isomorphism. -/
theorem of_iso_target (h : HasNoHomBelow a M Y) (e : Y ≅ Z) : HasNoHomBelow a M Z :=
  fun m hm φ => by
    rw [← cancel_mono ((shiftFunctor C m).map e.inv), zero_comp]
    exact h m hm _

/-- It only depends on the source up to isomorphism. -/
theorem of_iso_source (h : HasNoHomBelow a M Y) (e : M ≅ N) : HasNoHomBelow a N Y :=
  fun m hm φ => by
    rw [← cancel_epi e.hom, comp_zero]
    exact h m hm _

/-- The degrees after a shift of the target. -/
theorem shift_target {n : ℤ} (h : HasNoHomBelow (a + n) M Y) : HasNoHomBelow a M (Y⟦n⟧) :=
  fun m hm φ => by
    rw [← cancel_mono ((shiftFunctorAdd C n m).inv.app Y), zero_comp]
    exact h (n + m) (by lia) _

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The degrees after a shift of the source. -/
theorem shift_source {n : ℤ} (h : HasNoHomBelow (a - n) M Y) : HasNoHomBelow a (M⟦n⟧) Y :=
  fun m hm φ => by
    obtain ⟨g, hg⟩ := (shiftFunctor C n).map_surjective
      (φ ≫ (shiftFunctorAdd' C (m - n) n m (by lia)).hom.app Y)
    rw [← cancel_mono ((shiftFunctorAdd' C (m - n) n m (by lia)).hom.app Y), ← hg,
      h (m - n) (by lia) g, Functor.map_zero, zero_comp]

variable [HasZeroObject C] [Pretriangulated C] {T : Triangle C} (hT : T ∈ distTriang C)
include hT

/-- Triangles of targets, middle term. -/
theorem obj₂ (h₁ : HasNoHomBelow a M T.obj₁) (h₃ : HasNoHomBelow a M T.obj₃) :
    HasNoHomBelow a M T.obj₂ := fun m hm φ => by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT m) φ
    (h₃ m hm _)
  exact hg.trans ((congrArg (· ≫ _) (h₁ m hm g)).trans zero_comp)

/-- Triangles of targets, last term. -/
theorem obj₃ (h₂ : HasNoHomBelow a M T.obj₂) (h₁ : HasNoHomBelow (a + 1) M T.obj₁) :
    HasNoHomBelow a M T.obj₃ :=
  obj₂ (rot_of_distTriang _ hT) h₂ h₁.shift_target

/-- Triangles of targets, first term. -/
theorem obj₁ (h₂ : HasNoHomBelow a M T.obj₂) (h₃ : HasNoHomBelow (a - 1) M T.obj₃) :
    HasNoHomBelow a M T.obj₁ :=
  obj₂ (inv_rot_of_distTriang _ hT) h₃.shift_target h₂

/-- Triangles of sources, middle term. -/
theorem source₂ (h₁ : HasNoHomBelow a T.obj₁ Y) (h₃ : HasNoHomBelow a T.obj₃ Y) :
    HasNoHomBelow a T.obj₂ Y := fun m hm φ => by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT φ (h₁ m hm _)
  rw [hg, h₃ m hm g, comp_zero]

/-- Triangles of sources, last term. -/
theorem source₃ (h₂ : HasNoHomBelow a T.obj₂ Y) (h₁ : HasNoHomBelow (a - 1) T.obj₁ Y) :
    HasNoHomBelow a T.obj₃ Y :=
  source₂ (rot_of_distTriang _ hT) h₂ h₁.shift_source

end HasNoHomBelow

end FurtherNotions.VanishingExt
