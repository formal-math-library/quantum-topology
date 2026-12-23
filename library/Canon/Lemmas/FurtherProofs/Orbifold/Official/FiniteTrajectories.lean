/-
The entries of the instanton differential of a closed bifold are finite counts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ClassNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold

/-!
# Finitely many trajectories

For good data on a closed connected bifold, finitely many trajectories of index one start at a
generator of the instanton complex, so the differential counts them.

## Main results

* `InstantonWeb.FloerData.finite_unparametrisedTrajectory`: there are finitely many trajectories.
* `InstantonWeb.FloerData.differential_single_apply`: the entries of the differential.
-/

open scoped Manifold ContDiff
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open GaugeAnalysis.BifoldConnection (isIso_refl)

noncomputable section

namespace InstantonWeb.FloerData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {K U w : Set M}
  (a : FloerData (𝓡 3) K U w) (x : a.CriticalClass)

/-- **Finitely many trajectories** of index one start at a generator, up to translation. -/
theorem finite_unparametrisedTrajectory : Finite (Σ y, a.UnparametrisedTrajectory x y) := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep x
  obtain ⟨S, hS, hN, -⟩ := exists_isRegularModTwo a a.convex_domain
    (isSlight_compl_regular a.atlas) c.1
  obtain ⟨b, -, hb⟩ := exists_carries (c' := c.1) hS (isIso_refl c.1).1 (isIso_refl c.1).2.2 c.2
  rw [toClass_mk] at hb
  exact hb ▸ Official.finite_unparametrisedTrajectory hS hN b

/-- **The entry of the differential** from `x` to `y` is the parity of the number of trajectories of
index one from `x` to `y` up to translation, of which there are finitely many. -/
theorem differential_single_apply (y : a.CriticalClass) :
    Finite (a.UnparametrisedTrajectory x y) ∧ a.differential (Finsupp.single x 1) y =
      ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2) := by
  have := a.finite_unparametrisedTrajectory x
  have h : (Function.support fun y =>
      Finsupp.single y ((Nat.card (a.UnparametrisedTrajectory x y) : ℕ) : ZMod 2)).Finite := by
    refine (Set.finite_range (Sigma.fst : (Σ y, a.UnparametrisedTrajectory x y) → _)).subset
      fun y hy => ?_
    by_contra h0
    have : IsEmpty (a.UnparametrisedTrajectory x y) := ⟨fun q => h0 ⟨⟨y, q⟩, rfl⟩⟩
    exact hy (by simp)
  refine ⟨Finite.of_injective (Sigma.mk y) sigma_mk_injective, ?_⟩
  rw [differential, Finsupp.linearCombination_single, one_smul]
  refine ((Finsupp.applyAddHom y).map_finsum h).trans
    ((finsum_eq_single _ y fun z hz => ?_).trans ?_)
  · exact Finsupp.single_eq_of_ne' hz
  · exact Finsupp.single_eq_same

end InstantonWeb.FloerData

end
