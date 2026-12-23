import Canon.GradedModule.Shift
import Mathlib.CategoryTheory.ObjectProperty.ShiftAdditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Lemmas on the grading shift of graded modules

The shift functors of `GradedModuleCatB 𝒜` are additive, `M⟦a⟧` is `M.shift a`, and the
finitely generated projective graded modules are stable under the shifts.
-/

universe u w

open CategoryTheory

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The shift `M⟦a⟧` of a graded module in the sense of the shift on the category is the
module `M.shift a`. -/
theorem shiftFunctor_obj (a : ℤ) (M : GradedModuleCatB 𝒜) :
    (CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) a).obj M = M.shift a :=
  rfl

/-- The component of degree `n` of `M.shift a` is the component of degree `n - a` of `M`. -/
theorem shift_deg (a n : ℤ) (M : GradedModuleCatB 𝒜) : (M.shift a).deg n = M.deg (n - a) :=
  rfl

/-- An element lies in the component of degree `n` of `M.shift a` exactly when it lies in the
component of degree `n - a` of `M`. -/
theorem mem_shift_deg (a n : ℤ) (M : GradedModuleCatB 𝒜) (x : M) :
    x ∈ (M.shift a).deg n ↔ x ∈ M.deg (n - a) :=
  Iff.rfl

instance instAdditiveShiftFunctor (a : ℤ) :
    (CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) a).Additive :=
  ⟨rfl⟩

/-- A shift of a graded module is finitely generated projective exactly when the module
is. -/
theorem isFGProjective_shift_iff (a : ℤ) (M : GradedModuleCatB 𝒜) :
    isFGProjective 𝒜 (M.shift a) ↔ isFGProjective 𝒜 M :=
  Iff.rfl

/-- The shift by `a` of a finitely generated projective graded module, as an object of their
category. -/
def fgShift (a : ℤ) (P : (isFGProjective 𝒜).FullSubcategory) :
    (isFGProjective 𝒜).FullSubcategory :=
  ⟨P.obj.shift a, P.property⟩

instance instIsStableUnderShift : (isFGProjective 𝒜).IsStableUnderShift ℤ :=
  ⟨fun _ => ⟨fun _ hM => hM⟩⟩

end GradedModuleCatB
