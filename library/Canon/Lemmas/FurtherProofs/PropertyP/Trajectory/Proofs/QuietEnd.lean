/-
Twisted gradient lines of the perturbed Chern-Simons function with little energy on half lines.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietSegment

/-!
# Twisted gradient lines with little energy on half lines

A gradient line which comes with little energy from the infinite past comes exponentially from a
critical point, with all derivatives, and one which goes with little energy into the infinite future
goes to a critical point.  The solutions of the equation of anti-self-duality on the ends of a
four-manifold are such lines, with the time reversed.

## Main results

* `FurtherProofs.PropertyP.exists_jets_decay_atBot`,
  `FurtherProofs.PropertyP.exists_jets_decay_atTop`: the decay of all derivatives.
* `FurtherProofs.PropertyP.IsRegularSystem.exists_near_atBot`,
  `FurtherProofs.PropertyP.IsRegularSystem.exists_near_atTop`: the limits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily IsExpSmall criticalSet vectorField
  l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

section Decay

variable {A : ℝ → Form M} {δ K : ℝ} {B : ℕ → List (Fin 3) → ℝ}

/-- All derivatives of the velocity decay at the times in `S` where the velocity does, if curves
whose velocity decays there are bounded and all derivatives of the path are bounded in gauges which
may depend on the time. -/
private theorem exists_jets_decay (hA : IsSmoothPath A)
    (hA' : ∀ t, InstantonFloer.Closed.IsConnection (A t)) (hδ : 0 < δ) (hK : 0 ≤ K) {S : Set ℝ}
    {d : ℝ → ℝ} {b : ℝ} (hd : ∀ t ∈ S, 0 ≤ d t)
    (hmove : ∀ κ > 0, ∀ (c c' : ℝ → ℍ[ℝ]) (C : ℝ), (∀ t, HasDerivAt c (c' t) t) →
      (∀ t ∈ S, ‖c' t‖ ≤ C * Real.exp (-κ * d t)) → ∀ t ∈ S, ‖c t - c b‖ ≤ C * (1 / κ))
    (hwin : ∀ t ∈ S, ∃ h ∈ InstantonFloer.Closed.gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k w i y,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun r => gaugeTransform e.toFun h (A r)) s i) y‖ ≤
        B k w)
    (hV : ∀ t ∈ S, ∀ s ∈ Icc t (t + 1), ∀ i y,
      ‖formVelocity A s i y‖ ≤ K * Real.exp (-δ * d t)) (j : ℕ) (w : List (Fin 3)) :
    ∃ C, ∀ t ∈ S, ∀ i y,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) y‖ ≤ C * Real.exp (-(δ / 12) * d t) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  obtain ⟨G, hG⟩ := exists_norm_connection_le (hA' b)
  refine exists_velocity_small_of_step hA (S := S) (R := G + K * (1 / δ)) (t₀ := b)
    (L := 1 / (δ / 12)) (E := fun t => Real.exp (-(δ / 12) * d t)) (fun t ht i y => ?_)
    (fun c c' C hc hb t ht => hmove _ (by positivity) c c' C hc hb t ht) (fun n R k => ?_) j w
  · have h1 := hmove δ hδ _ _ K (fun s => hasDerivAt_formVelocity hA s i y)
      (fun s hs => hV s hs s ⟨le_rfl, (lt_add_one s).le⟩ i y) t ht
    linarith [norm_le_norm_add_norm_sub' (A t i y) (A b i y), hG i y]
  · obtain ⟨C, -, hC⟩ := exists_step_of_windows e B n R
      (H := 3 * K * K * (frameVolume e.toFun).real univ) (by positivity) k
    refine ⟨C, fun t ht hbd => hC A hA hA' t _ (Real.exp_pos _)
      (Real.exp_le_one_iff.2 (by nlinarith [hd t ht])) (hwin t ht) hbd fun s hs => ?_⟩
    refine ((le_abs_self _).trans (abs_l2Inner_le (by positivity) (hV t ht s hs)
      (hV t ht s hs))).trans_eq ?_
    rw [← Real.exp_nat_mul, show ((24 : ℕ) : ℝ) * (-(δ / 12) * d t) = -δ * d t + -δ * d t by
      push_cast; ring, Real.exp_add]
    ring

/-- **All derivatives of the velocity decay** on a half line where the velocity does, if all
derivatives of the path are bounded in gauges which may depend on the time. -/
theorem exists_jets_decay_atBot (hA : IsSmoothPath A)
    (hA' : ∀ t, InstantonFloer.Closed.IsConnection (A t)) (hδ : 0 < δ) (hK : 0 ≤ K) {b : ℝ}
    (hwin : ∀ t ≤ b, ∃ h ∈ InstantonFloer.Closed.gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k w i y,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun r => gaugeTransform e.toFun h (A r)) s i) y‖ ≤
        B k w)
    (hV : ∀ t ≤ b + 1, ∀ i y, ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * (b + 1 - t))) (j : ℕ)
    (w : List (Fin 3)) : ∃ C, ∀ t ≤ b, ∀ i y,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) y‖ ≤ C * Real.exp (-(δ / 12) * (b - t)) := by
  refine exists_jets_decay hA hA' hδ hK (S := Iic b) (d := fun t => b - t) (b := b)
    (fun t ht => sub_nonneg.2 ht) (fun κ hκ c c' C hc hb t ht => ?_) hwin
    (fun t ht s hs i y => ?_) j w
  · rw [norm_sub_rev]
    simpa [div_eq_mul_inv] using norm_sub_le_of_exp_growth (b := b) hκ (show t ≤ b from ht)
      (fun s _ => hc s) fun s hs => hb s hs.2
  · exact (hV s (by linarith [hs.2, show t ≤ b from ht]) i y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hs.2])) hK)

/-- All derivatives of the velocity decay on a half line in the other direction. -/
theorem exists_jets_decay_atTop (hA : IsSmoothPath A)
    (hA' : ∀ t, InstantonFloer.Closed.IsConnection (A t)) (hδ : 0 < δ) (hK : 0 ≤ K) {a : ℝ}
    (hwin : ∀ t ≥ a, ∃ h ∈ InstantonFloer.Closed.gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k w i y,
      ‖e.iteratedDeriv w (formVelocity^[k] (fun r => gaugeTransform e.toFun h (A r)) s i) y‖ ≤
        B k w)
    (hV : ∀ t ≥ a, ∀ i y, ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * (t - a))) (j : ℕ)
    (w : List (Fin 3)) : ∃ C, ∀ t ≥ a, ∀ i y,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) y‖ ≤ C * Real.exp (-(δ / 12) * (t - a)) := by
  refine exists_jets_decay hA hA' hδ hK (S := Ici a) (d := fun t => t - a) (b := a)
    (fun t ht => sub_nonneg.2 ht) (fun κ hκ c c' C hc hb t ht => ?_) hwin
    (fun t ht s hs i y => ?_) j w
  · rw [norm_sub_rev]
    simpa [div_eq_mul_inv] using norm_sub_le_of_exp_decay (a := a) hκ (show a ≤ t from ht)
      (fun s _ => hc s) fun s hs => hb s hs.1
  · exact (hV s (le_trans ht hs.1) i y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hs.1])) hK)

end Decay

namespace IsRegularSystem

variable {P : PerturbationFamily e} {π : P.Element} {G κ : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {x : κ → Form M} [Finite G] [Finite κ]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [Finite G] [Finite κ] in
/-- A path of twisted connections which has a critical point as limit has one of the connections `x`
as limit, in one twisted gauge. -/
private theorem exists_norm_sub_eq (h : IsRegularSystem P π q x) {A : ℝ → Form M}
    (hA : IsConnectionPath (𝓡 3) q A) {l : Filter ℝ} [l.NeBot] {S : Set ℝ} (hS : S ∈ l)
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) {β : Form M} (hβ : β ∈ criticalSet P π)
    (hend : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - β)) :
    (∀ i y, Tendsto (fun t => A t i y) l (𝓝 (β i y))) ∧ ∃ j, ∃ w ∈ gaugeGroup (𝓡 3) q, ∀ t i y,
      ‖gaugeTransform e.toFun w (A t) i y - x j i y‖ = ‖A t i y - β i y‖ := by
  have hlim : ∀ i y, Tendsto (fun t => A t i y) l (𝓝 (β i y)) := fun i y =>
    Metric.tendsto_nhds.2 fun η hη => by
      filter_upwards [eventually_norm_sub_le_of_isExpSmall hS hl hend (half_pos hη)] with t htb
      rw [dist_eq_norm]
      exact (htb i y).trans_lt (half_lt_self hη)
  have hβq : IsConnection (𝓡 3) q β := fun i => ⟨(hβ.1 i).1, (hβ.1 i).2, fun g y =>
    tendsto_nhds_unique (hlim i (g • y)) ((((hlim i y).const_mul (q g)).mul_const (q g)⁻¹).congr
      fun t => ((hA.isConnection t i).2.2 g y).symm)⟩
  obtain ⟨j, w, hw, hwj⟩ := h.exists_gaugeTransform_eq β hβq hβ.2
  refine ⟨hlim, j, w, hw, fun t i y => ?_⟩
  have h2 : gaugeTransform e.toFun w (A t) i y - x j i y = (w y)⁻¹ * (A t i y - β i y) * w y := by
    rw [← hwj]
    simp only [gaugeTransform, mul_sub, sub_mul]
    abel
  rw [h2, norm_mul, norm_mul, norm_inv, hw.2.1, inv_one, one_mul, mul_one]

/-- **Gradient lines with little energy come exponentially from a critical point**, in one twisted
gauge. -/
theorem exists_near_atBot (h : IsRegularSystem P π q x) (ht : IsTwist e.toFun q) :
    ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ A, IsConnectionPath (𝓡 3) q A → ∀ b,
      (∀ s < b, formVelocity A s = vectorField P π (A s)) →
        (∀ a, ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε) →
          ∃ j, ∃ w ∈ gaugeGroup (𝓡 3) q, ∀ t ≤ b - 1, ∀ i y,
            ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * (b - t)) ∧
            ‖gaugeTransform e.toFun w (A t) i y - x j i y‖ ≤ K * Real.exp (-δ * (b - t)) := by
  obtain ⟨ε, hε, δ, hδ, K, hK, hdec⟩ := h.exists_velocity_decay ht
  obtain ⟨B, hB⟩ := exists_jet_bound P (P.norm π) K 2 (δ := 1 / 2) (by norm_num)
  refine ⟨ε, hε, δ, hδ, K + K / δ, by positivity, fun A hA b hflow hE => ?_⟩
  have hA' := fun t => (hA.isConnection t).closed
  have hV : ∀ t ≤ b - 1, ∀ i y, ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * (b - t)) :=
    fun t htb i y => by
      have h1 := hdec A hA (2 * t - b - 1) b (fun s hs => hflow s hs.2) (hE _) t
        ⟨by linarith, htb⟩ i y
      rwa [min_eq_right (by linarith)] at h1
  have hjets := exists_jets_decay_atBot hA.contMDiff hA' (b := b - 3) hδ hK (B := B)
    (fun t htb => by
      obtain ⟨g, hg, hg'⟩ := hB π le_rfl A hA.contMDiff hA' (t - 1 / 2) (t + 3 / 2) (by linarith)
        fun s hs => ⟨hflow s (by linarith [hs.2]), fun i y => (hV s (by linarith [hs.2]) i y).trans
          (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by nlinarith [hs.2])))⟩
      exact ⟨g, hg, fun s hs => hg' s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    fun t htb i y => (hV t (by linarith) i y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hK)
  obtain ⟨β, hβ, hend⟩ := exists_end_atBot_of_decay (P := P) (π := π) hA.contMDiff hA'
    (b := b - 3) (δ := δ / 12) (by positivity) (fun t htb => hflow t (by linarith)) hjets
  obtain ⟨hlim, j, w, hw, hwj⟩ := h.exists_norm_sub_eq hA (Iic_mem_atBot 0)
    tendsto_abs_atBot_atTop hβ hend
  refine ⟨j, w, hw, fun t htb i y => ?_⟩
  rw [hwj, add_mul]
  exact ⟨(hV t htb i y).trans (le_add_of_nonneg_right (by positivity)), le_add_of_nonneg_of_le
    (by positivity) (le_of_tendsto ((hlim i y).const_sub (A t i y)).norm
      ((eventually_le_atBot t).mono fun p hp => norm_sub_le_of_exp_growth hδ hp
        (fun s _ => hasDerivAt_formVelocity hA.contMDiff s i y) fun s hs => hV s (hs.2.trans htb)
          i y))⟩

/-- **Gradient lines with little energy go exponentially to a critical point**, in one twisted
gauge. -/
theorem exists_near_atTop (h : IsRegularSystem P π q x) (ht : IsTwist e.toFun q) :
    ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ A, IsConnectionPath (𝓡 3) q A → ∀ a,
      (∀ s > a, formVelocity A s = vectorField P π (A s)) →
        (∀ b, ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε) →
          ∃ j, ∃ w ∈ gaugeGroup (𝓡 3) q, ∀ t ≥ a + 1, ∀ i y,
            ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * (t - a)) ∧
            ‖gaugeTransform e.toFun w (A t) i y - x j i y‖ ≤ K * Real.exp (-δ * (t - a)) := by
  obtain ⟨ε, hε, δ, hδ, K, hK, hdec⟩ := h.exists_velocity_decay ht
  obtain ⟨B, hB⟩ := exists_jet_bound P (P.norm π) K 2 (δ := 1 / 2) (by norm_num)
  refine ⟨ε, hε, δ, hδ, K + K / δ, by positivity, fun A hA a hflow hE => ?_⟩
  have hA' := fun t => (hA.isConnection t).closed
  have hV : ∀ t ≥ a + 1, ∀ i y, ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * (t - a)) :=
    fun t hta i y => by
      have h1 := hdec A hA a (2 * t - a + 1) (fun s hs => hflow s hs.1) (hE _) t
        ⟨hta, by linarith⟩ i y
      rwa [min_eq_left (by linarith)] at h1
  have hjets := exists_jets_decay_atTop hA.contMDiff hA' (a := a + 2) hδ hK (B := B)
    (fun t hta => by
      obtain ⟨g, hg, hg'⟩ := hB π le_rfl A hA.contMDiff hA' (t - 1 / 2) (t + 3 / 2) (by linarith)
        fun s hs => ⟨hflow s (by linarith [hs.1]), fun i y => (hV s (by linarith [hs.1]) i y).trans
          (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by nlinarith [hs.1])))⟩
      exact ⟨g, hg, fun s hs => hg' s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    fun t hta i y => (hV t (by linarith) i y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hK)
  obtain ⟨β, hβ, hend⟩ := exists_end_atTop_of_decay (P := P) (π := π) hA.contMDiff hA'
    (a := a + 2) (δ := δ / 12) (by positivity) (fun t hta => hflow t (by linarith)) hjets
  obtain ⟨hlim, j, w, hw, hwj⟩ := h.exists_norm_sub_eq hA (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop hβ hend
  refine ⟨j, w, hw, fun t hta i y => ?_⟩
  rw [hwj, add_mul]
  exact ⟨(hV t hta i y).trans (le_add_of_nonneg_right (by positivity)), le_add_of_nonneg_of_le
    (by positivity) (le_of_tendsto ((hlim i y).const_sub (A t i y)).norm
      ((eventually_ge_atTop t).mono fun p hp => norm_sub_le_of_exp_decay hδ hp
        (fun s _ => hasDerivAt_formVelocity hA.contMDiff s i y) fun s hs => hV s
          (le_trans hta hs.1) i y))⟩

end IsRegularSystem

end FurtherProofs.PropertyP
