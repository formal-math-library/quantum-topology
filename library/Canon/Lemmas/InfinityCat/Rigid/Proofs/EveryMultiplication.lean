/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.Rigid.Proofs

/-!
# Rigidity on every tensor square

The definition of a rigid category speaks of the multiplication `A ⊗ A ⟶ A` and its right adjoint.
For a compactly generated `A` the choice of the tensor square, of the multiplication and of its
right adjoint does not matter.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.isRigid_iff_forall_isMultiplication`
-/

universe w u

open CategoryTheory SSet Simplicial
open scoped Cardinal

namespace InfinityCat.SymmetricMonoidalInfinityCategory

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- **Rigidity does not depend on the tensor square.**  A compactly generated presentably stable
`A` is rigid if and only if its unit is compact and every right adjoint of every multiplication, on
any tensor square of `A`, preserves small colimits and is linear for the actions of `A` from both
sides. -/
theorem isRigid_iff_forall_isMultiplication
    {A : SymmetricMonoidalInfinityCategory.{max u (w + 1)}}
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{max u (w + 1)})) :
    A.IsRigid.{w} ↔ (∀ x, A.IsUnitObject x → SSet.IsCardinalCompact.{w} ℵ₀ x) ∧
      ∀ {B : SymmetricMonoidalInfinityCategory.{max u (w + 1)}}
        {i : Fin 2 → (A.total ⟶ B.total)} (h : ∀ k, i k ≫ B.proj = A.proj) {m : B.total ⟶ A.total}
        (hm : IsSymmetricMonoidalFunctor B A m) {R : underlyingQCat A ⟶ underlyingQCat B}
        (adj : Adjunction (underlyingFunctor hm) R),
        A.IsMultiplication.{w} i m → IsRigid.IsContinuousLinearAdjoint.{w} A h hm adj := by
  refine ⟨fun hr => ⟨hr.2.1, fun {B i} h {m} hm {R} adj hmul => ?_⟩, fun ⟨hu, H⟩ => ?_⟩
  · obtain ⟨U, S, a, ha, hS, hp⟩ := exists_pointData.{w, u}
      InfinityFoundations.isStableCategory_spectra
      (fun _ hL => InfinityFoundations.isCardinalCompact_sphere hL le_rfl) A hA hgen
    have hd := ((rigidSymmetricMonoidalCategories_proved.{w, u}.1 A hA hgen).1.1 hr).2
    have hR := preservesSmallColimits_multiplication_rightAdjoint hA hgen hr.2.1 hd hmul.1
      (fun _ _ _ hP x y => isCardinalCompact_exterior_of_points (T := underlyingQCat B) ha hS hp
        hP x y) hm adj
    exact ⟨hR, exists_invertible_projectionMap_multiplication hA.1 hgen hd hmul.1 h hm adj hR⟩
  · obtain ⟨B, i, m, hmul⟩ := exists_isMultiplication.{w, u} A hA
    obtain ⟨hB, hm, hmc, -⟩ := id hmul
    obtain ⟨⟨_, hBp⟩, -⟩ := hB.1.1
    obtain ⟨⟨_, hAp⟩, -⟩ := hA.1
    obtain ⟨-, hi, -⟩ := id hB
    obtain ⟨R, hR⟩ := (InfinityFoundations.adjointFunctorTheorem_proved.1 _ _ hBp hAp
      (underlyingMap m hm.1)).1.2 hmc
    obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := underlyingFunctor hm)
      (G := (ObjectProperty.homMk R : underlyingQCat A ⟶ underlyingQCat B)) hR
    exact ⟨hA, hu, B, i, fun k => (hi k).1, m, hm, _, adj, hmul,
      H (fun k => (hi k).1) hm adj hmul⟩

end InfinityCat.SymmetricMonoidalInfinityCategory
