import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitLaw
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Relative tensor products of presentable stable infinity-categories

A tensor product of `M` and `N` over `A` is universal among all infinity-categories with small
colimits, and a stable one among the presentable stable ones.  A tensor product that is presentable
and stable is a stable one, and if there is one, then every stable one is a tensor product.

## Main results

* `FurtherTheory.IsRelativeTensor.isStableRelativeTensor_iff`: the two notions agree.
* `FurtherTheory.exists_isStableRelativeTensor_unit`: the unit law `M ⊗_A A = M`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory Limits InfinityCat

namespace FurtherTheory

variable {A M N T T' : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- A tensor product that is presentable and stable is one among presentable stable
infinity-categories. -/
theorem IsRelativeTensor.isStableRelativeTensor {P : pullback r l ⟶ T}
    (h : IsRelativeTensor.{w} p r l P)
    (hT : ∃ _ : T.Quasicategory, InfinityCat.IsPresentable.{w} T)
    (hs : SSet.IsStableCategory T) : IsStableRelativeTensor.{w} p r l P :=
  (InfinityCat.isStableRelativeTensor_iff h.isBalancedCocontinuous).2 ⟨hT, hs, fun _ _ hE _ =>
    h.isEquivalence_balancedRestriction hE.1⟩

/-- **The two notions of tensor product agree** when the one among all infinity-categories with
small colimits exists and is presentable and stable. -/
theorem IsRelativeTensor.isStableRelativeTensor_iff {Q : pullback r l ⟶ T'}
    (hQ : IsRelativeTensor.{w} p r l Q)
    (hT' : ∃ _ : T'.Quasicategory, InfinityCat.IsPresentable.{w} T')
    (hs : SSet.IsStableCategory T') {P : pullback r l ⟶ T} :
    IsStableRelativeTensor.{w} p r l P ↔ IsRelativeTensor.{w} p r l P := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨φ, -, hφ, e⟩ := (hQ.isStableRelativeTensor hT' hs).exists_isEquivalence h
    have := hφ.2.1
    exact (hQ.comp_isEquivalence hφ).of_areNaturallyEquivalent e
  · obtain ⟨φ, -, hφ, -⟩ := hQ.exists_isEquivalence h
    obtain ⟨_, hT'⟩ := hT'
    have := hφ.2.1
    exact h.isStableRelativeTensor ⟨this, hφ.isPresentable_iff.1 hT'⟩
      (isStableCategory_of_isEquivalence hφ hs)

/-- **The unit law.**  A presentable stable infinity-category on which `A` acts cocontinuously from
the right is its own tensor product with `A`, among presentable stable infinity-categories. -/
theorem exists_isStableRelativeTensor_unit
    (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hM : ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (tensoredUnderlying p r : SSet.{w + 1}))
    (hs : SSet.IsStableCategory (tensoredUnderlying p r : SSet.{w + 1})) :
    ∃ P, IsStableRelativeTensor.{w} p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))
      (T := tensoredUnderlying p r) P := by
  obtain ⟨P, -, hP, -⟩ := exists_isRelativeTensor_unit hr
  exact ⟨P, hP.isStableRelativeTensor hM hs⟩

end FurtherTheory
