/-
Lifts to spinors of maps defined on a handlebody or on a piece with a convex model only.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LogBeside
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerLift

/-!
# Lifts over parts of a manifold

The field of another manifold, carried to a handlebody of this one by a map of the common part,
is only given on that handlebody.  It still lifts to spinors there: a smooth map near it misses a
direction on the core, into a neighbourhood of which the flow carries the handlebody.  Over the
image of a compact set which is star shaped, such as a tunnel, every map without zeros lifts.

## Main results

* `FloerTheory.NegativeDefinite.exists_lift_below_of_continuousOn`: over a handlebody.
* `FloerTheory.NegativeDefinite.exists_lift_starConvex`: over a piece.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree EulerVect FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- A map without zeros on the image of a compact star shaped set lifts to spinors. -/
theorem exists_lift_starConvex {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : IsCompact C) {p : E}
    (hp : StarConvex ℝ p C) (hpC : p ∈ C) {j : E → X} (hj : ContinuousOn j C) (hji : InjOn j C)
    {n : X → ℝ × ℂ} (hn : ContinuousOn n (j '' C)) (h0 : ∀ q ∈ j '' C, n q ≠ 0) :
    ∃ s : X → ℂ × ℂ, ContinuousOn s (j '' C) ∧ ∀ q ∈ j '' C, IsSpinor (n q) (s q) ∧ s q ≠ 0 := by
  classical
  have : Nonempty E := ⟨p⟩
  obtain ⟨σ, -, hσ⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => n (j p)) continuousOn_const
    fun _ _ => h0 _ (mem_image_of_mem _ hpC)
  obtain ⟨hσp, hσ0⟩ := hσ 0 (mem_closedBall_self zero_le_one)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, p + (1 - t) • (x - p) ∈ C := fun t ht x hx =>
    hp.add_smul_sub_mem hx (by linarith [ht.2]) (by linarith [ht.1])
  obtain ⟨s, hs, hsp, -⟩ := exists_lift_rel hC (f := fun q : ℝ × E => n
      (j (p + (1 - q.1) • (q.2 - p))))
    ((hn.comp hj (mapsTo_image j C)).comp
      (f := fun q : ℝ × E => p + (1 - q.1) • (q.2 - p)) (Continuous.continuousOn (by fun_prop))
      fun q hq => hmem q.1 hq.1 q.2 hq.2)
    (fun q hq => h0 _ (mem_image_of_mem _ (hmem q.1 hq.1 q.2 hq.2)))
    (continuousOn_const (c := σ 0)) fun x _ => by simp [hσp, hσ0]
  have hinv : ∀ x ∈ C, invFunOn j C (j x) = x := fun x hx => hji.leftInvOn_invFunOn hx
  refine ⟨fun q => s (invFunOn j C q), continuousOn_image_of_comp hC hj
    (hs.congr fun x hx => by show s _ = s x; rw [hinv x hx]), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [hinv x hx] using hsp x hx

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Lifts of a map given on the handlebody only.** -/
theorem exists_lift_below_of_continuousOn (F : LowerFlow w g) {n : M → ℝ × ℂ}
    (hn : ContinuousOn n F.below) (h0 : ∀ q ∈ F.below, n q ≠ 0) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s F.below ∧ ∀ q ∈ F.below, IsSpinor (n q) (s q) ∧ s q ≠ 0 := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hK : IsCompact F.below := F.isClosed_below.isCompact
  obtain ⟨N, hN⟩ := ContinuousMap.exists_restrict_eq F.isClosed_below ⟨_, hn.domRestrict⟩
  have hNn : ∀ q ∈ F.below, N q = n q := fun q hq => DFunLike.congr_fun hN ⟨q, hq⟩
  obtain ⟨δ, hδ, hδn⟩ : ∃ δ > (0 : ℝ), ∀ q ∈ F.below, δ ≤ ‖n q‖ := by
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨F.a₀, F.a₀_lt.le⟩ hn.norm
    exact ⟨‖n q‖, norm_pos_iff.2 (h0 q hq), fun q' hq' => hmin hq'⟩
  obtain ⟨m, hm, -⟩ := N.continuous.exists_contMDiff_approx (𝓡 3) ⊤
    (continuous_const (y := δ)) fun _ => hδ
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ F.below, (1 - τ) • n q + τ • m q ≠ 0 := fun τ hτ q hq e =>
      by
    have h1 : ‖τ • (m q - n q)‖ = ‖n q‖ := by
      rw [show τ • (m q - n q) = -n q by
        rw [smul_sub, eq_neg_iff_add_eq_zero, ← e]
        module, norm_neg]
    have h2 : ‖m q - n q‖ < δ := by rw [← hNn q hq, ← dist_eq_norm]; exact hm q
    rw [norm_smul, Real.norm_of_nonneg hτ.1] at h1
    linarith [mul_le_of_le_one_left (norm_nonneg (m q - n q)) hτ.2, hδn q hq]
  have hm0 : ∀ q ∈ F.below, m q ≠ 0 := fun q hq e =>
    hseg 1 (right_mem_Icc.2 zero_le_one) q hq (by simp [e])
  choose R hR using fun i => F.exists_isRadius i
  -- a missed direction on the core
  let G : Fin g × ℕ → ℝ × ℝ → ℝ × ℂ := fun j p =>
    p.2 • m (F.Θ (-(j.2 : ℝ)) (F.point j.1 (p.1, 0)))
  have hGd : ∀ j, ContDiffOn ℝ 1 (G j) (Ioo (-(3 * R j.1)) (3 * R j.1) ×ˢ univ) := fun j p hp => by
    have hb : axes (p.1, (0 : ℂ)) ∈ (F.e j.1).target := ((hR j.1).2 _ (mem_ball_zero_iff.2
      ((norm_axes_le _).trans_lt (by simpa using abs_lt.2 hp.1)))).1
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ (G j) p :=
      (contDiffAt_snd (𝕜 := ℝ)).contMDiffAt.smul ((m.contMDiff.contMDiffAt).comp p
        ((F.contMDiff_flow_at _).contMDiffAt.comp p
          (((contMDiffOn_symm_of_mem_maximalAtlas (F.linear j.1).1).contMDiffAt
            ((F.e j.1).open_target.mem_nhds hb)).comp p
            (f := fun p : ℝ × ℝ => axes (p.1, (0 : ℂ)))
            (axes.toContinuousLinearMap.contDiff.comp
              (contDiff_fst.prodMk contDiff_const)).contMDiff.contMDiffAt)))
    exact ((h2.contDiffAt).of_le (by simp)).contDiffWithinAt
  set S : Set (ℝ × ℂ) := (⋃ a ∈ {q | w q = 0}, range fun r : ℝ => r • m a) ∪
    ⋃ j : Fin g × ℕ, G j '' (Ioo (-(3 * R j.1)) (3 * R j.1) ×ˢ univ)
  have hS : dimH S ≤ 2 := by
    rw [dimH_union, dimH_bUnion F.finite.countable, dimH_iUnion]
    refine max_le (iSup₂_le fun a _ => ?_) (iSup_le fun j => ?_)
    · exact ((contDiff_id.smul contDiff_const : ContDiff ℝ 1 fun r : ℝ => r • m
        a).dimH_range_le).trans
        (by simp)
    · refine ((hGd j).dimH_image_le ((convex_Ioo _ _).prod convex_univ) Subset.rfl).trans
        ((dimH_mono (subset_univ _)).trans ?_)
      rw [Real.dimH_univ_eq_finrank]
      simp
  obtain ⟨u, hu⟩ : ∃ u, u ∉ S := by
    refine (dense_compl_of_dimH_lt_finrank (hS.trans_lt ?_)).nonempty
    simp [Module.finrank_prod, Complex.finrank_real_complex]
    norm_num
  have hu0 : u ≠ 0 := fun e => hu (e ▸ Or.inl (mem_biUnion
    (show F.a₀ ∈ {q | w q = 0} from F.field_a₀) ⟨0, by simp⟩))
  obtain ⟨σ, -, hσ⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => -u) continuousOn_const
    fun _ _ => neg_ne_zero.2 hu0
  obtain ⟨ht, ht0⟩ := hσ 0 (mem_closedBall_self zero_le_one)
  have hpr : Continuous fun q => project (m q) (σ 0) := by
    have := continuous_len
    have hp : Continuous fun v : ℝ × ℂ => project v (σ 0) := by
      unfold project
      fun_prop
    exact hp.comp m.contMDiff.continuous
  have hcore : F.core ⊆ {q | project (m q) (σ 0) ≠ 0} := fun q hq e => hu ?_
  swap
  · obtain ⟨c, hc, e'⟩ := exists_pos_smul_of_project_eq_zero hu0 (hm0 q hq.1) ht ht0 e
    have hu' : u = c⁻¹ • m q := by rw [e', smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    by_cases hw : w q = 0
    · exact Or.inl (mem_biUnion (show q ∈ {q | w q = 0} from hw) ⟨_, hu'.symm⟩)
    · obtain ⟨i, k, x, hx, hqe⟩ := F.exists_axis_point hR hq hw
      exact Or.inr (mem_iUnion.2 ⟨(i, k), (x, c⁻¹), ⟨abs_lt.1 hx, mem_univ _⟩, by
        show _ • m (F.Θ _ _) = u
        rw [← hqe]
        exact hu'.symm⟩)
  obtain ⟨T, hT0, hT⟩ := F.exists_time_mapsTo (isOpen_ne_fun hpr continuous_const) hcore
  -- back along the flow and to the given map
  have hflow : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ F.below, F.Θ (-(p.1 * T)) p.2 ∈ F.below := fun p hp =>
    F.flow_mem_below hp.2 (neg_nonpos.2 (mul_nonneg hp.1.1 hT0))
  obtain ⟨s₂, hs₂, hs₂', -⟩ := exists_lift_rel hK (f := fun p : ℝ × M => m (F.Θ (-(p.1 * T)) p.2))
    (m.contMDiff.continuous.comp (F.continuous_flow.comp
      (((continuous_fst.mul continuous_const).neg).prodMk continuous_snd))).continuousOn
    (fun p hp => hm0 _ (hflow p hp))
    ((hpr.comp (F.continuous_flow_at (-T))).continuousOn (s := F.below))
    fun q hq => by simpa using ⟨isSpinor_project _ _, hT q hq⟩
  obtain ⟨s, hs, hs', -⟩ := exists_lift_rel hK
    (f := fun p : ℝ × M => (1 - p.1) • n p.2 + p.1 • m p.2)
    (((continuous_const.sub continuous_fst).continuousOn.smul
      (hn.comp continuous_snd.continuousOn fun p hp => hp.2)).add
        (continuous_fst.smul (m.contMDiff.continuous.comp continuous_snd)).continuousOn)
    (fun p hp => hseg p.1 hp.1 p.2 hp.2) hs₂ fun q hq => by simpa [F.flow_zero] using hs₂' q hq
  exact ⟨s, hs, fun q hq => by simpa using hs' q hq⟩

end FloerTheory.NegativeDefinite

end
