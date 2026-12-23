/-
Additive functions and the snake lemma.
-/
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Additive functions in the snake lemma

For a function on the objects of an abelian category that is additive in short exact sequences the
difference of its values at the kernel and at the cokernel of a map is additive, too.

## Main results

* `Supplements.IsAdditiveOn.kernel_sub_cokernel`.
-/

noncomputable section

open CategoryTheory Limits

open scoped ZeroObject

namespace Supplements

/-- A short exact sequence of functors, composed with a functor. -/
theorem shortExact_whiskerLeft {C D A : Type*} [Category* C] [Category* D] [Category* A] [Abelian A]
    (P : C ⥤ D) {S : ShortComplex (D ⥤ A)} (hS : S.ShortExact) :
    (S.map ((Functor.whiskeringLeft C D A).obj P)).ShortExact :=
  have : PreservesFiniteLimits ((Functor.whiskeringLeft C D A).obj P) := ⟨fun _ => inferInstance⟩
  have : PreservesFiniteColimits ((Functor.whiskeringLeft C D A).obj P) := ⟨fun _ => inferInstance⟩
  hS.map_of_exact _

variable {C : Type*} [Category* C] [Abelian C] {K : Type*} [AddCommGroup K]

/-- A function on the objects with the property `P`, which is inherited by subobjects and quotients,
that is additive in short exact sequences. -/
structure IsAdditiveOn (P : C → Prop) (e : C → K) : Prop where
  of_mono {X Y : C} (f : X ⟶ Y) [Mono f] (hY : P Y) : P X
  of_epi {X Y : C} (f : X ⟶ Y) [Epi f] (hX : P X) : P Y
  add {S : ShortComplex C} (hS : S.ShortExact) (h : P S.X₂) : e S.X₂ = e S.X₁ + e S.X₃

namespace IsAdditiveOn

variable {P : C → Prop} {e : C → K} (he : IsAdditiveOn P e)

include he

theorem eq_zero {X : C} (hX : IsZero X) (h : P X) : e X = 0 := by
  have h1 := he.add (S := .mk (0 : X ⟶ X) (0 : X ⟶ X) (by simp))
    { exact := ShortComplex.exact_of_isZero_X₂ _ hX
      mono_f := hX.mono _
      epi_g := hX.epi _ } h
  exact left_eq_add.1 h1

theorem eq_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] (h : P X) : e X = e Y := by
  have h1 := he.add (S := .mk (0 : 0 ⟶ X) f (by simp))
    { exact := (ShortComplex.exact_iff_mono _ rfl).2 inferInstance
      mono_f := (isZero_zero C).mono _
      epi_g := inferInstance } h
  have h2 : P (0 : C) := he.of_mono (0 : 0 ⟶ X) h
  rw [he.eq_zero (isZero_zero C) h2, zero_add] at h1
  exact h1

/-- The value at a kernel. -/
theorem eq_kernel {S : ShortComplex C} (hS : S.Exact) [Mono S.f] (h : P S.X₁) :
    e S.X₁ = e (kernel S.g) :=
  he.eq_of_isIso (hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)).hom h

/-- The value at a cokernel. -/
theorem eq_cokernel {S : ShortComplex C} (hS : S.Exact) [Epi S.g] (h : P S.X₃) :
    e S.X₃ = e (cokernel S.f) :=
  he.eq_of_isIso (hS.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)).hom h

theorem eq_image_add_image {S : ShortComplex C} (hS : S.Exact) (h : P S.X₂) :
    e S.X₂ = e (image S.f) + e (image S.g) := by
  let S' : ShortComplex C := .mk S.f (factorThruImage S.g) (by
    rw [← cancel_mono (image.ι S.g), Category.assoc, image.fac, S.zero, zero_comp])
  let S'' : ShortComplex C := .mk (image.ι S.f) (factorThruImage S.g) (by
    rw [← cancel_epi (factorThruImage S.f), image.fac_assoc, comp_zero]
    exact S'.zero)
  let φ : S' ⟶ S := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι S.g }
  let ψ : S' ⟶ S'' := { τ₁ := factorThruImage S.f, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  have hS' : S'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hS
  have hS'' : S''.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hS'
  exact he.add (S := S'') ⟨hS''⟩ h

theorem eq_image_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] (h : P X) : e X = e (image f) := by
  have : Mono (factorThruImage f) := mono_of_mono_fac (image.fac f)
  have : IsIso (factorThruImage f) := isIso_of_mono_of_epi _
  exact he.eq_of_isIso (factorThruImage f) h

theorem eq_image_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] (h : P Y) : e Y = e (image f) := by
  have : Epi (image.ι f) := epi_of_epi_fac (image.fac f)
  have : IsIso (image.ι f) := isIso_of_mono_of_epi _
  exact (he.eq_of_isIso (image.ι f) (he.of_mono (image.ι f) h)).symm

/-- The difference of the values at the source and at the target of a map. -/
theorem sub_eq {X Y : C} (f : X ⟶ Y) (hX : P X) (hY : P Y) :
    e X - e Y = e (kernel f) - e (cokernel f) := by
  have h1 := he.eq_image_add_image
    (S := .mk _ _ (kernel.condition f)) (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)) hX
  have h2 := he.eq_image_add_image (S := .mk _ _ (cokernel.condition f))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)) hY
  rw [he.eq_image_of_mono (kernel.ι f) (he.of_mono (kernel.ι f) hX),
    he.eq_image_of_epi (cokernel.π f) (he.of_epi (cokernel.π f) hY), show e X = _ from h1,
    show e Y = _ from h2]
  abel

/-- **The difference of the values at kernel and cokernel is additive.** -/
theorem kernel_sub_cokernel {L₁ L₂ : ShortComplex C} (h₁ : L₁.ShortExact) (h₂ : L₂.ShortExact)
    (φ : L₁ ⟶ L₂) (hk₂ : P (kernel φ.τ₂)) (hk₃ : P (kernel φ.τ₃)) (hc₁ : P (cokernel φ.τ₁))
    (hc₂ : P (cokernel φ.τ₂)) : e (kernel φ.τ₂) - e (cokernel φ.τ₂) =
      (e (kernel φ.τ₁) - e (cokernel φ.τ₁)) + (e (kernel φ.τ₃) - e (cokernel φ.τ₃)) := by
  let S : ShortComplex.SnakeInput C :=
    { L₀ := kernel φ
      L₁ := L₁
      L₂ := L₂
      L₃ := cokernel φ
      v₀₁ := kernel.ι φ
      v₁₂ := φ
      v₂₃ := cokernel.π φ
      h₀ := kernelIsKernel φ
      h₃ := cokernelIsCokernel φ
      L₁_exact := h₁.exact
      epi_L₁_g := h₁.epi_g
      L₂_exact := h₂.exact
      mono_L₂_f := h₂.mono_f }
  let i₁ : S.L₀.X₁ ≅ kernel φ.τ₁ := S.h₀τ₁.conePointUniqueUpToIso (limit.isLimit _)
  let i₂ : S.L₀.X₂ ≅ kernel φ.τ₂ := S.h₀τ₂.conePointUniqueUpToIso (limit.isLimit _)
  let i₃ : S.L₀.X₃ ≅ kernel φ.τ₃ := S.h₀τ₃.conePointUniqueUpToIso (limit.isLimit _)
  let j₁ : S.L₃.X₁ ≅ cokernel φ.τ₁ :=
    S.h₃τ₁.coconePointUniqueUpToIso (colimit.isColimit _)
  let j₂ : S.L₃.X₂ ≅ cokernel φ.τ₂ :=
    S.h₃τ₂.coconePointUniqueUpToIso (colimit.isColimit _)
  let j₃ : S.L₃.X₃ ≅ cokernel φ.τ₃ :=
    S.h₃τ₃.coconePointUniqueUpToIso (colimit.isColimit _)
  have p₂ := he.of_mono i₂.hom hk₂
  have p₃ := he.of_mono i₃.hom hk₃
  have q₁ := he.of_mono j₁.hom hc₁
  have q₂ := he.of_mono j₂.hom hc₂
  have : Mono S.L₁.f := h₁.mono_f
  have : Epi S.L₂.g := h₂.epi_g
  have : Mono S.L₀.f := S.mono_L₀_f
  have : Epi S.L₃.g := S.epi_L₃_g
  have p₁ := he.of_mono S.L₀.f p₂
  have q₃ := he.of_epi S.L₃.g q₂
  rw [← he.eq_of_isIso i₁.hom p₁, ← he.eq_of_isIso i₂.hom p₂, ← he.eq_of_isIso i₃.hom p₃,
    ← he.eq_of_isIso j₁.hom q₁, ← he.eq_of_isIso j₂.hom q₂, ← he.eq_of_isIso j₃.hom q₃]
  have a₁ := he.eq_image_of_mono S.L₀.f p₁
  have a₂ := he.eq_image_add_image S.L₀_exact p₂
  have a₃ : e S.L₀.X₃ = e (image S.L₀.g) + e (image S.δ) := he.eq_image_add_image S.L₁'_exact p₃
  have a₄ : e S.L₃.X₁ = e (image S.δ) + e (image S.L₃.f) := he.eq_image_add_image S.L₂'_exact q₁
  have a₅ := he.eq_image_add_image S.L₃_exact q₂
  have a₆ := he.eq_image_of_epi S.L₃.g q₃
  rw [a₁, a₂, a₃, a₄, a₅, a₆]
  abel

end IsAdditiveOn

end Supplements

end
