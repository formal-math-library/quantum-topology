import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Finite limits in stable infinity-categories

A stable infinity-category has finite limits: its opposite is stable, so has finite colimits.

## Main results

* `InfinityCat.exists_isFinalCone_of_isStableCategory`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- A finite diagram in a stable infinity-category has a limit cone. -/
theorem exists_isFinalCone_of_isStableCategory {C K : SSet.{u}} (hC : IsStableCategory C)
    [K.Finite] (d : K ⟶ C) :
    ∃ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x := by
  have := hC.quasicategory
  have := SSet.finite_op K
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨c, hc⟩ := hasFiniteColimits_of_stable (isStableCategory_op hC) K.op (opFunctor.map d)
  obtain ⟨c', rfl⟩ : ∃ c' : (coneSpace d) _⦋0⦌,
      (coneOpIso K d).hom.app _ (opObjEquiv.symm c') = c :=
    ⟨opObjEquiv ((coneOpIso K d).inv.app _ c), by
      rw [Equiv.symm_apply_apply]
      exact Iso.inv_hom_id_app_apply (coneOpIso K d) _ c⟩
  exact ⟨coneCylinder c', coneApex c', ι₁_coneCylinder c', ι₀_coneCylinder c',
    (isLimitCone_iff_isFinalCone c').1 ((isLimitCone_iff_isColimitCocone_coneOpIso K d c').2 hc)⟩

end InfinityCat
