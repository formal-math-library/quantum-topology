/-
The charge between two times.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy

/-!
# The charge between two times

The charge of a connection on a cylinder between two times is the difference of the values of the
Chern–Simons function.

* `FurtherProofs.PropertyP.IsConnectionOver.integral_chargeDensity_eq_chernSimons`: the charge.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame chernSimons starCurvature l2Inner)

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {B : Fin 4 → ℝ × N → ℍ[ℝ]}

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

/-- **The charge between two times** is the difference of the values of the Chern-Simons function in
the temporal gauge. -/
theorem IsConnectionOver.integral_chargeDensity_eq_chernSimons
    (hB : IsConnectionOver (𝓡 3) q univ B) {u : ℝ → N → ℍ[ℝ]} {C : ℝ → Form N}
    (hu : ∀ t, u t ∈ gaugeGroup (𝓡 3) q) (hC : IsConnectionPath (𝓡 3) q C)
    (hCu : ∀ t, C t = gaugeTransform f.toFun (u t) (timeSlice B t))
    (hv : ∀ t i y, formVelocity C t i y = (u t y)⁻¹ *
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y) * u t y) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame) B
      (t, y) ∂frameVolume f.toFun =
        2 * Real.pi ^ 2 * (chernSimons f (C b) - chernSimons f (C a)) := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (B i) := fun i p =>
    hB.contMDiffAt i p (mem_univ _)
  have h1 : ∀ t, HasDerivAt (fun t => 2 * Real.pi ^ 2 * chernSimons f (C t))
      (∫ y, chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y)
        ∂frameVolume f.toFun) t := fun t => by
    refine ((hasDerivAt_chernSimons f hC.contMDiff (fun s i => ⟨(hC.isConnection s i).1,
      (hC.isConnection s i).2.1⟩) t).const_mul (2 * Real.pi ^ 2)).congr_deriv ?_
    have hBt := (hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection t
    have h2 : ∀ y, ∑ i, ⟪starCurvature f (C t) i y, formVelocity C t i y⟫ =
        -chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame) B (t, y) := fun y => by
      rw [chargeDensity, neg_neg]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : starCurvature f (gaugeTransform f.toFun (u t) (timeSlice B t)) i y =
          (u t y)⁻¹ * starCurvature f (timeSlice B t) i y * u t y :=
        curvature_gaugeTransform f.isFrame (hu t).1 (ne_zero_of_mem_gaugeGroup (hu t))
          (fun i => (hBt i).1) _ _ y
      rw [hCu, h3, hv, inner_conj ((hu t).2.1 y), real_inner_comm,
        curvature_cylinderFrame_succ_succ f.isFrame hs]
      rfl
    rw [l2Inner]
    simp only [h2, integral_neg]
    have := Real.pi_ne_zero
    field_simp
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => h1 t)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (integrable_restrict_prod f.isFrame
      fun p _ => (tendsto_finsetSum _ fun i _ => (hB.continuousAt_curvature f.isFrame isOpen_univ
        (mem_univ p.1) 0 _).inner (hB.continuousAt_curvature f.isFrame isOpen_univ (mem_univ p.1)
          _ _)).neg).integral_prod_left)
  rw [h2, mul_sub]

end FurtherProofs.PropertyP
