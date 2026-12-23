/-
Lifts along segments, the turns of transition factors, and sets off the trajectories.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerFlow
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.NotConstantClass

/-!
# Transition factors along segments

Two maps without zeros joined by segments without zeros have lifts along the segments, starting
at a given one.  When on a loop a vector off all the segments has equal turns in lifts of the two
maps, the factor from the second lift to the transported first one turns zero times.

## Main results

* `FloerAnalysis.SpinClass.exists_lift_path`
* `FloerAnalysis.SpinClass.winds_factor_zero`
* `FloerAnalysis.SpinClass.LowerFlow.disjoint_trajectory`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- The point at time `τ` of the segment from `a` to `b`. -/
def segmentAt (τ : ℝ) (a b : ℝ × ℂ) : ℝ × ℂ := (1 - τ) • a + τ • b

/-- **Lifts along segments.** -/
theorem exists_lift_path {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {P : Set X} (hP : IsCompact P)
    {a b : X → ℝ × ℂ} (ha : ContinuousOn a P) (hb : ContinuousOn b P)
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, segmentAt τ (a q) (b q) ≠ 0) {s : X → ℂ × ℂ}
    (hs : ContinuousOn s P) (hsp : ∀ q ∈ P, IsSpinor (a q) (s q) ∧ s q ≠ 0) :
    ∃ S : ℝ × X → ℂ × ℂ, ContinuousOn S (Icc 0 1 ×ˢ P) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
        IsSpinor (segmentAt τ (a q) (b q)) (S (τ, q)) ∧ S (τ, q) ≠ 0) ∧
      ∀ q ∈ P, S (0, q) = s q := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - t) * τ ∈ Icc (0 : ℝ) 1 :=
    fun t ht τ hτ => ⟨by nlinarith [ht.2, hτ.1], by nlinarith [ht.1, ht.2, hτ.1, hτ.2]⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ × X => segmentAt ((1 - p.1) * p.2.1) (a p.2.2) (b p.2.2))
      (Icc 0 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ P)) := by
    have hk : ContinuousOn (fun p : ℝ × ℝ × X => (1 - p.1) * p.2.1)
        (Icc 0 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ P)) := by fun_prop
    exact ((continuousOn_const.sub hk).smul
      (ha.comp (continuous_snd.comp continuous_snd).continuousOn fun p hp => hp.2.2)).add
      (hk.smul (hb.comp (continuous_snd.comp continuous_snd).continuousOn fun p hp => hp.2.2))
  obtain ⟨S, hS, hSp, hrel⟩ := exists_lift_rel (isCompact_Icc.prod hP)
    (f := fun p : ℝ × ℝ × X => segmentAt ((1 - p.1) * p.2.1) (a p.2.2) (b p.2.2)) hc
    (fun p hp => h0 _ (hseg _ hp.1 _ hp.2.1) _ hp.2.2)
    (s₁ := fun p => s p.2) (hs.comp continuous_snd.continuousOn fun p hp => hp.2)
    fun p hp => by simpa [segmentAt] using hsp p.2 hp.2
  exact ⟨S, hS, fun τ hτ q hq => by simpa using hSp (τ, q) ⟨hτ, hq⟩, fun q hq =>
    hrel (0, q) ⟨left_mem_Icc.2 zero_le_one, hq⟩ fun t _ => by simp⟩

/-- **The factor turns zero times.** -/
theorem winds_factor_zero {M : Type*} [TopologicalSpace M] {P : Set M} {a b : M → ℝ × ℂ}
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, segmentAt τ (a q) (b q) ≠ 0) {η : ℝ → M}
    (hη : Continuous η) (hηp : Periodic η (2 * π)) (hηP : ∀ θ, η θ ∈ P) {Y : ℝ → ℝ × ℂ}
    (hY : Continuous Y) (hYp : Periodic Y (2 * π))
    (hYn : ∀ θ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, Y θ ≠ r • segmentAt τ (a (η θ)) (b (η θ)))
    {S : ℝ × M → ℂ × ℂ} (hS : ContinuousOn S (Icc 0 1 ×ˢ P))
    (hSp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
      IsSpinor (segmentAt τ (a q) (b q)) (S (τ, q)) ∧ S (τ, q) ≠ 0)
    {s' : M → ℂ × ℂ} (hs' : ContinuousOn s' P) (hs'p : ∀ q ∈ P, IsSpinor (b q) (s' q) ∧ s' q ≠ 0)
    {m : ℤ} (hm : Winds (fun θ => normal (S (0, η θ)) (Y θ)) m)
    (hm' : Winds (fun θ => normal (s' (η θ)) (Y θ)) m) :
    Winds (fun θ => spinorFactor (s' (η θ)) (S (1, η θ))) 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hW := winds_of_homotopy (G := fun τ θ => normal (S (τ, η θ)) (Y θ))
    (continuous_normal.comp_continuousOn
      (f := fun p : ℝ × ℝ => (S (p.1, η p.2), Y p.2))
      ((hS.comp (continuous_fst.prodMk (hη.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hηP p.2⟩).prodMk (hY.comp continuous_snd).continuousOn))
    (fun τ hτ θ => normal_ne_zero (h0 τ hτ _ (hηP θ)) (hSp τ hτ _ (hηP θ)).1
      (hSp τ hτ _ (hηP θ)).2 (hYn θ τ hτ))
    (fun τ _ θ => by simp only [hηp θ, hYp θ]) hm
  set μ : ℝ → ℂ := fun θ => spinorFactor (s' (η θ)) (S (1, η θ))
  have hb : ∀ q ∈ P, segmentAt 1 (a q) (b q) = b q := fun q _ => by simp [segmentAt]
  have hfac : ∀ θ, S (1, η θ) = (μ θ * (s' (η θ)).1, μ θ * (s' (η θ)).2) := fun θ => by
    have hq := hηP θ
    have h := (hSp 1 h1 _ hq).1
    rw [hb _ hq] at h
    have hb0 : b (η θ) ≠ 0 := hb _ hq ▸ h0 1 h1 _ hq
    exact eq_spinorFactor hb0 (hs'p _ hq).1 (hs'p _ hq).2 h
  have hμc : Continuous μ := (continuousOn_spinorFactor hs'
    (hS.comp (continuousOn_const.prodMk continuousOn_id) fun q hq => ⟨h1, hq⟩)
    fun q hq => (hs'p q hq).2).comp_continuous hη hηP
  obtain ⟨k, hk⟩ := exists_winds hμc (fun θ e => (hSp 1 h1 _ (hηP θ)).2 (by
    rw [hfac θ, e]; simp)) (fun θ => by simp only [μ, hηp θ])
  have h2 : Winds (fun θ => normal (S (1, η θ)) (Y θ)) (k + k + m) := by
    convert (hk.mul hk).mul hm' using 1
    funext θ
    rw [hfac θ, normal_mul, sq]
  have := h2.unique hW
  obtain rfl : k = 0 := by omega
  exact hk

namespace LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g)

/-- A set without zeros which does not exit at a point of the level misses the closed trajectory
through it. -/
theorem disjoint_trajectory {K : Set M} {γ : ℝ → M} (hγ : IsMIntegralCurve γ w)
    (hp : γ 0 ∈ F.level) (hK : ∀ q ∈ K, w q ≠ 0 ∧ (q ∈ F.crossing → F.exit q ≠ γ 0)) :
    Disjoint K (closure (range γ)) := by
  have hγeq : γ = fun t => F.Θ t (γ 0) := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (F.field_smooth.of_le (by simp)) hγ (F.integral (γ 0)) (t₀ := 0) (F.flow_zero _).symm
  have h0 : w (F.Θ 0 (γ 0)) ≠ 0 := by
    rw [F.flow_zero]
    exact F.ne_zero_of_level hp
  obtain ⟨p₁, hp₁, hl₁, -⟩ := exists_tendsto_atBot F.field_smooth F.mdifferentiable_f F.finite
    (fun _ => Iff.rfl) F.increasing (F.integral (γ 0)) h0
  obtain ⟨p₂, hp₂, hl₂, -⟩ := exists_tendsto_atTop F.field_smooth F.mdifferentiable_f F.finite
    (fun _ => Iff.rfl) F.increasing (F.integral (γ 0)) h0
  rw [hγeq]
  refine disjoint_left.2 fun q hq hqc => ?_
  have hc : Continuous fun t => F.Θ t (γ 0) :=
    F.continuous_flow.comp (continuous_id.prodMk continuous_const)
  rcases closure_range_subset hc hl₁ hl₂ hqc with ⟨t, rfl⟩ | rfl | rfl
  · exact (hK _ hq).2 (F.flow_mem_crossing (F.mem_crossing_of_level hp) t)
      ((F.exit_flow (F.mem_crossing_of_level hp) t).trans (F.exit_level hp))
  · exact (hK _ hq).1 hp₁
  · exact (hK _ hq).1 hp₂

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
