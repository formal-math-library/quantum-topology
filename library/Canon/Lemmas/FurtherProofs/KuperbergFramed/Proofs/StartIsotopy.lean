/-
The balls in which a fan starts, in two charts of the surface, are exchanged by an isotopy.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DilatedFraming
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SurfaceBalls

/-!
# The starts of a fan in two charts

The fans of one side of a Heegaard surface start in a ball around a point of the surface. In two
charts with the same point these balls are exchanged by an isotopy which keeps the point and the two
sides of the surface.

## Main result

* `FurtherProofs.KuperbergFramed.exists_isotopy_startBall`: the isotopy.
-/

open Set Metric Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ}
  {χ χ' : VecThree → M}

/-- **The balls in which a fan starts**, in two charts with the same centre of these balls, are
exchanged by an isotopy which keeps the centre, the two sides of the surface and the points near a
closed set off the charts. -/
theorem exists_isotopy_startBall (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hχ' : IsSurfaceChart o h χ') (h0 : χ' !₂[0, σ / 2, 0] = χ !₂[0, σ / 2, 0]) {S : Set M}
    (hS : IsClosed S) (hoff : ∀ v, ‖v‖ ≤ 1 → χ v ∉ S) (hoff' : ∀ v, ‖v‖ ≤ 1 → χ' v ∉ S) :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧ (∀ p, Ψ 0 p = p) ∧
        (∀ t, Ψ t (χ !₂[0, σ / 2, 0]) = χ !₂[0, σ / 2, 0]) ∧
        (∀ t p, SignType.sign (h (Ψ t p)) = SignType.sign (h p)) ∧
        (∀ᶠ p in 𝓝ˢ S, ∀ t, Ψ t p = p) ∧ ∀ᶠ v in 𝓝ˢ (startBall σ), Ψ 1 (χ' v) = χ v := by
  set c : VecThree := !₂[0, σ / 2, 0]
  have hc : c 2 = 0 := by simp [c]
  have hball : ∀ v ∈ closedBall (0 : VecThree) 1, ‖c + (1 / 2 : ℝ) • v‖ ≤ 1 := fun v hv => by
    refine norm_le_one_of_mem_startBall hσ (mem_closedBall_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg one_half_pos.le]
    exact mul_le_of_le_one_right one_half_pos.le (mem_closedBall_zero_iff.1 hv)
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨS, hΨc, he⟩ := exists_isotopy_concentricBalls
    (isSurfaceChart_comp_smul (isSurfaceChart_comp_add hχ' hc) one_half_pos)
    (isSurfaceChart_comp_smul (isSurfaceChart_comp_add hχ hc) one_half_pos) (by simpa using h0.symm)
    hS (disjoint_left.2 (forall_mem_image.2 fun v hv => hoff' _ (hball v hv)))
    (disjoint_left.2 (forall_mem_image.2 fun v hv => hoff _ (hball v hv)))
  simp only [smul_zero, add_zero, h0] at hΨc
  refine ⟨Ψ, hΨ, hΨ0, hΨc, hΨs, hΨS, ?_⟩
  have ht : Continuous fun v : VecThree => (2 : ℝ) • (v - c) := by fun_prop
  have hm : MapsTo (fun v : VecThree => (2 : ℝ) • (v - c)) (startBall σ) (closedBall 0 1) := by
    intro v hv
    rw [startBall, mem_closedBall_iff_norm] at hv
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_ofNat]
    linarith
  filter_upwards [(ht.tendsto_nhdsSet hm).eventually he] with v hv
  simpa using hv

end FurtherProofs.KuperbergFramed
