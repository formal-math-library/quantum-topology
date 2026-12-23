/-
Gauge directions with a given divergence along flow lines of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeEquation

/-!
# Gauge directions with a given divergence

Along a flow line between monopoles there are gauge directions with any given square integrable
divergence.

## Main result

* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_deriv2_eq`: the gauge directions.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction contMDiff_direction spinorSMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame e.isFrame u q)
  (hx : IsMonopole e.isFrame u q x) (hy : IsMonopole e.isFrame u q y)
  (hz : IsFlowLine e.isFrame u q x y z)

include hx hy hz

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The spinor of a flow line is bounded. -/
theorem IsFlowLine.exists_norm_spinor_le : ∃ C : ℝ, ∀ t p, ‖(z t).2 p‖ ≤ C :=
  exists_norm_le_of_eventually hz.smooth.2.continuous hx.smooth.2.continuous hy.smooth.2.continuous
    (hz.tendsto_atBot.2 [] 1 one_pos) (hz.tendsto_atTop.2 [] 1 one_pos)

include hu hu0 hq

/-- **Gauge directions with a given divergence** along a flow line, in square mean. -/
theorem IsFlowLine.exists_deriv2_eq {g : ℝ × Y → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ g)
    (hg2 : MemLp g 2 (frameVolume (cylinderFrame e.toFun))) :
    ∃ θ : ℝ → Y → ℝ, FarTopology.InstantonClosed.IsSmoothFamily θ ∧
      MemLp (fun p : ℝ × Y => θ p.1 p.2) 2 (frameVolume (cylinderFrame e.toFun)) ∧
      (∀ i, MemLp (frameDeriv (cylinderFrame e.toFun) i fun p : ℝ × Y => θ p.1 p.2) 2
        (frameVolume (cylinderFrame e.toFun))) ∧
      ∀ t p, deriv (fun s => deriv (fun r => θ r p) s) t =
        orbitAdjoint e.isFrame u (z t) (orbitDirection e.isFrame u (z t) (θ t)) p + g (t, p) := by
  obtain ⟨C, hC⟩ := hz.exists_norm_spinor_le hx hy
  obtain ⟨K, hK⟩ := hz.exists_integral_sq_le hu0 hu hq hx hy
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ‖(z p.1).2 p.2‖ ^ 2 :=
    (contDiff_norm_sq ℝ (n := ∞)).contMDiff.comp hz.smooth.2
  obtain ⟨θ, hθ, h1, h2, h3⟩ := exists_scalarSolution e.isFrame hm (fun p => sq_nonneg _)
    (fun p => pow_le_pow_left₀ (norm_nonneg _) (hC p.1 p.2) 2) hK hg.neg hg2.neg
  refine ⟨fun t p => θ (t, p), hθ, h1, h2, fun t p => ?_⟩
  have hd (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (frameDeriv (cylinderFrame e.toFun) i θ) := contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame e.isFrame) i) hθ
  have h5 (q : ℝ × Y) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) θ q :=
    hθ.mdifferentiableAt (by simp)
  have h6 (i : Fin 4) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ)
      (frameDeriv (cylinderFrame e.toFun) i θ) (t, p) := (hd i).mdifferentiableAt (by simp)
  have h4 := h3 (t, p)
  rw [Fin.sum_univ_succ] at h4
  simp only [PropertyP.frameDivergence_cylinderFrame e.isFrame,
    PropertyP.frameDeriv_cylinderFrame_zero (h6 0), PropertyP.frameDeriv_cylinderFrame_zero (h5 _),
    PropertyP.frameDeriv_cylinderFrame_succ (h6 _), PropertyP.frameDeriv_cylinderFrame_succ (h5 _),
    Fin.cases_zero, Fin.cases_succ, zero_mul, add_zero] at h4
  have h7 := orbitAdjoint_orbitDirection (e := e) hu0 (x := z t) (f := fun y => θ (t, y))
    (hθ.comp (contMDiff_const.prodMk contMDiff_id)) p
  linear_combination -h4 - h7

end FurtherProofs.MonopoleKnot
