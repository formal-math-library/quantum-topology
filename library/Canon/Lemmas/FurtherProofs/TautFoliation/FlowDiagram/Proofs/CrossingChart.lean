/-
Charts of the surface between the graphs at the feet of orbits between saddles.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Collar
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CrossingBox

/-!
# Crossing curves on the surface of a flow collar

The first two coordinates of a crossing box are constant on orbits, so they are coordinates of the
surface at the foot of the orbit.  In them the feet of the two discs are the coordinate axes.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_chart`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : X × ℝ → M.carrier}

namespace IsFlowCollar

variable (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
include hC

variable [IsManifold (𝓡 2) ∞ X]

/-- **The feet of two transverse discs are the axes of a chart.** -/
theorem exists_chart {q q' : M.carrier} (hq : q ∈ H.zeros 1) (hq' : q' ∈ H.zeros 2) {z : X} {t : ℝ}
    {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (he : IsCrossingBox H q q' (C (z, t)) e) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X, z ∈ c.source ∧ c z = 0 ∧
      (∀ y ∈ c.source, (∃ k ∈ H.zeros 1, y ∈ comingFrom C k) ↔ c y 1 = 0) ∧
      ∀ y ∈ c.source, (∃ k ∈ H.zeros 2, y ∈ goingTo C k) ↔ c y 0 = 0 := by
  set U : Set X := {y | C (y, t) ∈ e.source}
  have hCt : ContMDiff (𝓡 2) (𝓡 3) ∞ fun y => C (y, t) :=
    hC.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hU : IsOpen U := e.open_source.preimage hCt.continuous
  have hzU : z ∈ U := he.mem_source
  have heC : ContMDiffOn (𝓡 2) (𝓡 3) ∞ (fun y => e (C (y, t))) U :=
    (contMDiffOn_of_mem_maximalAtlas he.mem_maximalAtlas).comp hCt.contMDiffOn fun y hy => hy
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])
  have hL0 : ∀ x, L x 0 = x 0 := fun x => rfl
  have hL1 : ∀ x, L x 1 = x 1 := fun x => rfl
  have hL : ∀ x, L x = 0 → x = x 2 • EuclideanSpace.single 2 (1 : ℝ) := fun x hx => by
    refine PiLp.ext fun k => ?_
    fin_cases k
    · simpa [hx] using (hL0 x).symm
    · simpa [hx] using (hL1 x).symm
    · simp
  have hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun y => L (e (C (y, t)))) U :=
    L.contMDiff.comp_contMDiffOn heC
  have hFd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun y => L (e (C (y, t)))) z :=
    (hF.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hzero : ∀ v : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡 2) (𝓡 2) (fun y => L (e (C (y, t)))) z v =
      (0 : EuclideanSpace ℝ (Fin 2)) → v = 0 := by
    intro v hv
    set D := mfderiv (𝓡 3) (𝓡 3) e (C (z, t))
    set w := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (z, t) (v, (0 : ℝ))
    have hed := Canon.MorseDynamics.mdifferentiable_chart he.mem_maximalAtlas
    have hchain : mfderiv (𝓡 2) (𝓡 2) (fun y => L (e (C (y, t)))) z v =
        L (show EuclideanSpace ℝ (Fin 3) from D w) := by
      have h1 : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun y : X => (y, t)) z
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
        (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const t z)
      have h2 := ((hC.isLocalDiffeomorph (z, t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h1
      have h3 := (hed.mdifferentiableAt he.mem_source).hasMFDerivAt.comp z h2
      have h4 := (L.hasMFDerivAt (x := e (C (z, t)))).comp z h3
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v)
        h4.mfderiv
    rw [hchain] at hv
    have hw : w = mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (z, t)
        ((0 : EuclideanSpace ℝ (Fin 2)), (show EuclideanSpace ℝ (Fin 3) from D w) 2) := by
      refine hed.mfderiv_injective he.mem_source ?_
      rw [hC.mfderiv_vertical]
      refine Eq.trans ?_ (map_smul D _ _).symm
      rw [he.vertical _ he.mem_source]
      exact hL _ hv
    have hinj : Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (z, t)) :=
      ((hC.isLocalDiffeomorph (z, t)).mfderivToContinuousLinearEquiv (by simp)).injective
    exact congrArg Prod.fst (hinj hw)
  have hb : Bijective (fderiv ℝ ((fun y => L (e (C (y, t)))) ∘ (extChartAt (𝓡 2) z).symm)
      (extChartAt (𝓡 2) z z)) := by
    have hinj : Injective (fderiv ℝ ((fun y => L (e (C (y, t)))) ∘ (extChartAt (𝓡 2) z).symm)
        (extChartAt (𝓡 2) z z)) := (injective_iff_map_eq_zero _).2 fun v hv => by
      refine hzero v (Eq.trans ?_ hv)
      rw [hFd.mfderiv]
      simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
      rfl
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨c, hzc, hsub, hev, hc, hci⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv hU hzU hF hb
  refine ⟨c, c.mem_maximalAtlas_of_contMDiffOn hc hci, hzc, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hev z hzc, he.map_eq, map_zero]
  · rw [hev y hy, hL1]
    simp only [← hC.tendsto_atBot_iff (s := t)]
    exact ⟨fun ⟨k, hk, h⟩ => ((he.comesFrom_iff _ (hsub hy).1 k hk).1 h).2,
      fun h => ⟨q, hq, (he.comesFrom_iff _ (hsub hy).1 q hq).2 ⟨rfl, h⟩⟩⟩
  · rw [hev y hy, hL0]
    simp only [← hC.tendsto_atTop_iff (s := t)]
    exact ⟨fun ⟨k, hk, h⟩ => ((he.goesTo_iff _ (hsub hy).1 k hk).1 h).2,
      fun h => ⟨q', hq', (he.goesTo_iff _ (hsub hy).1 q' hq').2 ⟨rfl, h⟩⟩⟩

end IsFlowCollar

end FurtherProofs.TautFoliation

end
