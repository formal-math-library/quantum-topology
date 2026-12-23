/-
Covariantly constant sections of the vacua depend smoothly on the pointed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Charts
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Canon.Lemmas.FurtherProofs.LaszloRoute.LinearSystems

/-!
# Smooth families of vacua

Along a smooth family of pointed curves the values of a covariantly constant section at a fixed
tensor form a smooth function of the parameters: over a transport chart finitely many of them solve
a linear system with smooth coefficients, and determine the others.

## Main results

* `LaszloRoute.hasLineDerivAt_flatSections`: the derivatives, by the motions of a chart.
* `LaszloRoute.contDiff_flatSections`: smoothness.
-/

noncomputable section

open BordismB CFT FarTopology.ConformalBlocks Set
open scoped ContDiff Topology

namespace LaszloRoute

variable {S : MarkedSurface} {m : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {c : T → PointedCurve S m} {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {l : S.points → Weight N K}
  {Φ : FormFamily hN l}

/-- The derivatives of a covariantly constant section along a smooth family of curves. -/
theorem hasLineDerivAt_flatSections [DecidableEq (PointIndex S m)] [FiniteDimensional ℝ T]
    (hc : PointedCurve.IsSmoothFamily c) (hΦ : Φ ∈ flatSections hN l) {J : Set T}
    {ℓ : T → T → PointIndex S m → LaurentSeries ℂ} {σ : T → PointIndex S m → LaurentSeries ℂ}
    (hJ : IsTransportChart c J ℓ σ) {t : T} (ht : t ∈ J) (v : T) (u : StateSpace hN l m) :
    HasLineDerivAt ℝ (fun t => Φ m (c t) u)
      (Φ m (c t) (connectionOperator hN l (ℓ t v) (σ t) u)) t v := by
  obtain ⟨V, hV⟩ := hJ.isMotion t ht v
  have h1 := hasDerivAt_of_mem_flatSections S.isIntegralLagrangian hΦ
    (hc.isSmoothPath_comp (γ := fun τ : ℝ => t + τ • v) (by fun_prop)) hV
    (by simpa using hJ.isNormalised t ht) u
  simpa [HasLineDerivAt] using h1

/-- **Covariantly constant sections are smooth** along smooth families of curves. -/
theorem contDiff_flatSections [FiniteDimensional ℝ T] (hc : PointedCurve.IsSmoothFamily c)
    (hΦ : Φ ∈ flatSections hN l) (u : StateSpace hN l m) :
    ContDiff ℝ ∞ fun t => Φ m (c t) u := by
  classical
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  obtain ⟨J, ℓ, σ, ht₀, hJ⟩ := hc.hasTransportCharts t₀
  obtain ⟨r, U, π, hred⟩ := exists_isReduction_slRelations (hN := hN) (pointWeight hN l)
    hJ.hasFunctionFamilies
  have hR := isRelationFamilies_relationFamilies (n := ∞) (J := J)
    (fun i => isSmoothModule_slRep hN (pointWeight hN l i)) hJ.hasFunctionFamilies.exists_eq
  have hsum : ∀ t ∈ J, ∀ u, Φ m (c t) u = ∑ k, π t u k * Φ m (c t) (U k) := fun t ht u => by
    rw [hred.apply_eq hR ht (vacua_eq_dualAnnihilator (hN := hN) (l := l) (c t) ▸ hΦ.1 m (c t)),
      Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hA : ∀ v, ContDiffOn ℝ ∞ (fun t => reducedMap fun i k =>
      π t (connectionOperator hN l (ℓ t v) (σ t) (U i)) k) J := fun v =>
    contDiffOn_clm_apply.2 fun x => contDiffOn_pi.2 fun i => by
      simp only [reducedMap_apply]
      exact ContDiffOn.sum fun k _ => (contDiffOn_pi.1 (contDiffOn_apply_family hred.contDiffOn
        (connectionOperator_mem_finiteFamilies (hJ.isMotionSeries v).isSeriesFamily
          hJ.isSeriesFamily_connection (U i))) k).mul contDiffOn_const
  have hy : ContDiffOn ℝ ∞ (fun t k => Φ m (c t) (U k)) J :=
    contDiffOn_of_linear_lineDeriv hJ.isOpen hA fun v t ht => hasDerivAt_pi.2 fun i => by
      rw [reducedMap_apply, ← hsum t ht]
      exact hasLineDerivAt_flatSections hc hΦ hJ ht v (U i)
  refine ContDiffOn.contDiffAt (s := J) ?_ (hJ.isOpen.mem_nhds ht₀)
  exact (ContDiffOn.sum fun k _ => (contDiffOn_pi.1 (hred.contDiffOn u) k).mul
    (contDiffOn_pi.1 hy k)).congr fun t ht => hsum t ht u

end LaszloRoute

end
