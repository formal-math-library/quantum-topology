/-
Changes of variable act on the integrable modules of one level.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Intertwiner
import Canon.Lemmas.FurtherProofs.LevelVacua.LevelData

/-!
# Changes of coordinate

The highest weight vector of an integrable module is an eigenvector of `L 0`, so every change of
the variable of the loops is carried out by an automorphism of the module.

## Main results

* `LevelVacua.exists_intertwiner`: the automorphism of a change of variable.
-/

noncomputable section

open LieAlgebra LieAlgebra.AffineLaurent LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData)

/-- **Changes of variable act on the modules of one level.** -/
theorem exists_intertwiner (w : D.Label) (σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ)
    (hσ : ∀ N, ∀ f ∈ orderFrom ℂ N, σ f ∈ orderFrom ℂ N)
    (hσ1 : (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0) :
    ∃ G : D.module w ≃ₗ[ℂ] D.module w, ∀ f x u,
      G (loopAction (D.rep w) f x u) = loopAction (D.rep w) (σ f) x (G u) :=
  exists_intertwiner_of_eigenvector (D.isSmoothModule_rep w) D.form_nondegenerate
    (Module.finBasis ℂ D.algebra) (D.sum_lie_lie_dualBasis _) D.level_add_coxeter_ne_zero
    (D.isIntegrable w).ne_zero
    (fun m hm x => (D.isIntegrable w).pos _ x fun k hk => HahnSeries.coeff_single_of_ne (by omega))
    (D.sugawara_zero_highestVector w) (D.eq_bot_or_top w) σ hσ hσ1

end LevelVacua

end
