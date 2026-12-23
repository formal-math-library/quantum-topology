/-
The conditions on a fan for a framing which is changed in charts of the fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.ChartFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SideAngle

/-!
# Fans of a framing which is changed in charts

The framing of a fan is changed in two parts of the surface in which the fan is a surface chart. The
conditions on the fan hold for the new framing wherever the third coordinate direction of the charts
satisfies them.

## Main results

* `IsChartFan.lt_norm_fanVelocity`, `IsChartFan.arrivesAt`, `IsChartFan.isFanNear`: the conditions.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT Metric
open IsPresentedFraming (fanVelocity IsFan IsFanNear)
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The fan `Θ` of the framing `G` on the side `h ≤ 0` is the surface chart `κ i` in a half ball
around the point `x i` of the plane. The framing `G'` is the same on this side, except on the part
`V` of the charts. There, off the set `N`, it does not point against the third coordinate direction,
which is normal to the surface. -/
structure IsChartFan (o : Manifold.Orientation (𝓡 3) M) (h : M → ℝ) {g : ℕ} (γ : Fin g → Circle → M)
    (e Θ : VecThree → M) (κ : Fin 2 → VecThree → M) (x : Fin 2 → VecThree) (r : ℝ) (V N : Set M)
    (G G' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop where
  isFraming : IsFraming o G
  isFraming' : IsFraming o G'
  isFan : IsFan G {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} γ (-1) e Θ
  chart : ∀ i, IsSurfaceChart o h (κ i)
  pos : 0 < r
  plane : ∀ i, x i 2 = 0
  apply_eq : ∀ i v, ‖v‖ ≤ 1 → v 2 ≤ 0 → Θ (x i + r • v) = κ i v
  base : ∀ i v j, ‖v‖ ≤ 1 → κ i v ≠ γ j 1
  subset : ∃ ρ < 1, V ⊆ ⋃ i, κ i '' closedBall 0 ρ
  eq_out : ∀ p, h p ≤ 0 → p ∉ V → G' p = G p
  lt_in : ∀ i v, ‖v‖ < 1 → v 2 ≤ 0 → κ i v ∈ V → κ i v ∉ N →
    -1 * frameColumn G' (κ i) 2 v 0 < ‖frameColumn G' (κ i) 2 v‖ ∧
      (v 2 = 0 → ∃ c : ℝ, frameColumn G' (κ i) 2 v = c • gradVec G' h (κ i v))

variable {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ} {γ : Fin g → Circle → M}
  {e Θ : VecThree → M} {κ : Fin 2 → VecThree → M} {x : Fin 2 → VecThree} {r : ℝ} {V N : Set M}
  {G G' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace IsChartFan

variable (hf : IsChartFan o h γ e Θ κ x r V N G G')
include hf

/-- The points of the half space which go to the charts. -/
theorem eq_of_apply_eq {v w : VecThree} {i : Fin 2} (hv : v 2 ≤ 0) (hw : ‖w‖ < 1)
    (he : Θ v = κ i w) : v = x i + r • w := by
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (κ i) :=
    Manifold.Orientation.Preserves.isLocalDiffeomorph (hf.chart i).2.2.1 (hf.chart i).1
  refine KuperbergFramed.eq_of_apply_eq (continuousOn_of_isFan hf.isFan)
    (hf.isFan.2.2.1.mono fun v (hv : v 2 < 0) => ?_) hf.pos (hf.plane i) (hf.apply_eq i)
    (fun O hO => hloc.isLocalHomeomorph.isOpenMap.image_mem_nhds hO) (fun v w hv he => ?_) hv hw he
  · show 0 < -1 * v 2
    linarith
  · have h1 := neg_of_isFan hf.isFan hv
    rwa [he, ← sign_eq_neg_one_iff, (hf.chart i).2.2.2, sign_eq_neg_one_iff] at h1

/-- The part of the charts in which the framing changes is far from the other points. -/
theorem eventually_notMem {p : M} (hp : ∀ i, p ∉ κ i '' ball 0 1) : ∀ᶠ q in 𝓝 p, q ∉ V := by
  obtain ⟨ρ, hρ, hV⟩ := hf.subset
  have h1 : IsClosed (⋃ i, κ i '' closedBall 0 ρ) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 ρ).image (hf.chart i).1.continuous).isClosed
  have h2 : p ∉ ⋃ i, κ i '' closedBall 0 ρ := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hp i (image_mono (closedBall_subset_ball hρ) hi)
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with q hq hqV using hq (hV hqV)

/-- **The new framing does not point against the fan.** -/
theorem lt_norm_fanVelocity {v : VecThree} (hv : v 2 < 0) (hN : Θ v ∉ N) :
    -1 * fanVelocity G' Θ v 0 < ‖fanVelocity G' Θ v‖ := by
  by_cases hV : Θ v ∈ V
  · obtain ⟨ρ, hρ, hVρ⟩ := hf.subset
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 (hVρ hV)
    have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hρ
    have hw2 : w 2 < 0 := by
      have h1 := neg_of_isFan hf.isFan hv
      rwa [← he, ← sign_eq_neg_one_iff, (hf.chart i).2.2.2, sign_eq_neg_one_iff] at h1
    rw [hf.eq_of_apply_eq hv.le hw1 he.symm, fanVelocity_of_chart (hf.chart i).1 hf.pos
      (hf.apply_eq i) hw1 hw2, PiLp.smul_apply, smul_eq_mul, mul_left_comm, norm_smul, norm_inv,
      Real.norm_of_nonneg hf.pos.le]
    rw [← he] at hV hN
    exact mul_lt_mul_of_pos_left (hf.lt_in i w hw1 hw2.le hV hN).1 (inv_pos.2 hf.pos)
  · rw [fanVelocity, hf.eq_out _ (nonpos_of_isFan hf.isFan hv.le) hV]
    exact hf.isFan.2.2.2.2.2.2.1 v (by linarith)

/-- **The fan arrives in the right way for the new framing.** -/
theorem arrivesAt (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) {y : VecThree} (hy : y 2 = 0)
    (hN : Θ y ∉ N) (hγ : ∀ j, Θ y ≠ γ j 1) : ArrivesAt G' h Θ y := by
  by_cases hp : ∃ i, Θ y ∈ κ i '' ball 0 1
  · obtain ⟨i, w, hw, he⟩ := hp
    have hw1 := mem_ball_zero_iff.1 hw
    obtain rfl := hf.eq_of_apply_eq hy.le hw1 he.symm
    have hw2 : w 2 = 0 := by
      have h1 : (x i + r • w) 2 = r * w 2 := by simp [hf.plane i]
      exact (mul_eq_zero.1 (h1.symm.trans hy)).resolve_left hf.pos.ne'
    have key : -1 * frameColumn G' (κ i) 2 w 0 < ‖frameColumn G' (κ i) 2 w‖ ∧
        ∃ c : ℝ, frameColumn G' (κ i) 2 w = c • gradVec G' h (κ i w) := by
      rw [← he] at hN
      by_cases hV : κ i w ∈ V
      · have h1 := hf.lt_in i w hw1 hw2.le hV hN
        exact ⟨h1.1, h1.2 hw2⟩
      · have h1 := hf.eq_out _ (apply_eq_zero_of_mem (hf.chart i) hw2).le hV
        have h2 : frameColumn G' (κ i) 2 w = frameColumn G (κ i) 2 w := by
          rw [frameColumn, frameColumn, h1]
        have h3 : gradVec G' h (κ i w) = gradVec G h (κ i w) := by
          ext j
          rw [gradVec_apply, gradVec_apply, frameGradient, frameGradient, h1]
        rw [h2, h3]
        refine frameColumn_of_isFan hf.isFraming hh (hf.chart i) hf.isFan (hf.plane i) hf.pos
          (hf.apply_eq i) hw1 hw2 (fun j => hf.base i w j hw1.le)
            (gradVec_ne_zero (hreg _ (apply_eq_zero_of_mem (hf.chart i) hw2)))
    exact arrivesAt_of_chart hf.isFraming' hh (hf.chart i) (hf.plane i) hf.pos (hf.apply_eq i) hw1
      hw2 key.1 key.2
  · push Not at hp
    refine ArrivesAt.congr_frame (G := G) (hf.isFan.2.2.2.2.2.2.2.1 y hy hγ) hy ?_
    filter_upwards [eventually_nhdsWithin_iff.1 ((continuousOn_of_isFan hf.isFan y hy.le).eventually
      (hf.eventually_notMem hp))] with v hv hv2
    exact hf.eq_out _ (nonpos_of_isFan hf.isFan hv2) (hv hv2)

/-- **The condition near the base points for the new framing.** -/
theorem isFanNear (j : Fin g) :
    IsFanNear G' {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} (-1) Θ (γ j 1) := by
  refine isFanNear_congr_frame (hf.isFan.2.2.2.2.2.2.2.2 j) (continuousOn_of_isFan hf.isFan)
    (fun v hv => ?_) ?_
  · have h1 := nonpos_of_isFan hf.isFan hv
    show 0 ≤ -1 * h (Θ v)
    linarith
  · have h1 : ∀ i, γ j 1 ∉ κ i '' ball 0 1 := fun i => by
      rintro ⟨w, hw, he⟩
      exact hf.base i w j (mem_ball_zero_iff.1 hw).le he
    filter_upwards [hf.eventually_notMem h1] with q hq hB
    refine hf.eq_out q ?_ hq
    linarith [show 0 ≤ -1 * h q from hB]

end IsChartFan

end FurtherProofs.KuperbergFramed

end
