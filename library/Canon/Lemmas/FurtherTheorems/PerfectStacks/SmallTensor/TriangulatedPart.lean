import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryExact
import Canon.Lemmas.InfinityCat.Stable.SquareTriangle
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Stable full subcategories from triangulated subcategories

A triangulated subcategory of the homotopy category of a stable infinity-category is the homotopy
category of a stable full subcategory, with exact inclusion.

## Main results

* `FurtherTheorems.PerfectStacks.isStableCategory_of_isTriangulated`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Pretriangulated InfinityCat
  InfinityFoundations

namespace FurtherTheorems.PerfectStacks

variable {C : SSet.{u}} [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]
  [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]

/-- **The objects of a triangulated subcategory of the homotopy category span a stable
infinity-category, and its inclusion is exact.** -/
theorem isStableCategory_of_isTriangulated (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hφ : ∀ T, IsCofiberTriangle φ T → T ∈ distTriang (hoFunctor.obj C))
    (Q : ObjectProperty (hoFunctor.obj C)) [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulated] :
    IsStableCategory (InfinityCat.fullSubcomplex C {x | Q (hoObj x)} : SSet.{u}) ∧
      SSet.IsRightExact (InfinityCat.fullSubcomplex C {x | Q (hoObj x)}).ι := by
  have := hC.quasicategory
  have hz : ∃ v ∈ {x : C _⦋0⦌ | Q (hoObj x)}, IsZeroVertex C v := by
    obtain ⟨v, hv⟩ := hC.exists_zero
    obtain ⟨Z, hZ, hQ⟩ := Q.exists_prop_of_containsZero
    exact ⟨v, Q.prop_of_iso (hZ.iso (isZero_hoObj_of_isZeroVertex hv)) hQ, hv⟩
  have htri : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      ∃ f g h, Triangle.mk (X := hoObj (z.app _ (unitSquareVertex 0 0)))
        (Y := hoObj (z.app _ (unitSquareVertex 1 0)))
        (Z := hoObj (z.app _ (unitSquareVertex 1 1))) f g h ∈ distTriang _ := fun z hz h => by
    obtain ⟨δ, hδ⟩ := exists_isCofiberTriangle_of_square hC φ hz h
      ((unitSquareEdge 0 0 1 0).map z) ((unitSquareEdge 1 0 1 1).map z) rfl rfl
    exact ⟨_, _, _, hφ _ hδ⟩
  have hcof (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hz) (h) (h₀ : Q (hoObj (z.app _
      (unitSquareVertex 0 0)))) (h₁ : Q (hoObj (z.app _ (unitSquareVertex 1 0)))) :
      Q (hoObj (z.app _ (unitSquareVertex 1 1))) :=
    have ⟨_, _, _, hT⟩ := htri z hz h
    Q.ext_of_isTriangulatedClosed₃ _ hT h₀ h₁
  have hfib (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hz) (h) (h₁ : Q (hoObj (z.app _
      (unitSquareVertex 1 0)))) (h₂ : Q (hoObj (z.app _ (unitSquareVertex 1 1)))) :
      Q (hoObj (z.app _ (unitSquareVertex 0 0))) :=
    have ⟨_, _, _, hT⟩ := htri z hz ((hC.pullback_iff_pushout _ _ hz).1 h)
    Q.ext_of_isTriangulatedClosed₁ _ hT h₁ h₂
  exact ⟨isStableCategory_fullSubcomplex hC hz (fun e => Q.prop_of_iso e) hcof hfib,
    (isExact_fullSubcomplex_ι hC hz (fun e => Q.prop_of_iso e) hcof hfib).1⟩

end FurtherTheorems.PerfectStacks
