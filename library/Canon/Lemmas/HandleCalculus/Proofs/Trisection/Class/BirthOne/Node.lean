/-
The node after a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.MiddleBirth

/-!
# The node after a birth of indices one and two

The field after a birth of indices one and two in a chart off a guard has a node with the shrunk
old tubes and the tube of the oval, and after a further shrinking the latter is arbitrarily thin
in the chart.

## Main results

* `HandleCalculus.Cerf.IsGuard.exists_node_oneTwo`: the node.
* `HandleCalculus.Cerf.exists_shrink_radial_le`: thin tubes.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open HandleCalculus.BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {G G' h : M → ℝ}
  {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}
  {c : Fin N.count → ℂ × ℂ → M} {T r a b : ℝ} {ψ : OpenPartialHomeomorph M (Space 3)}

/-- The node after a birth of indices one and two, with the tube of the oval. -/
theorem IsGuard.exists_node_oneTwo (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N)
    (hX : IsPseudoGradient G X) (hb : IsBirth G G' 1 a b ψ)
    (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G') (hY : IsPseudoGradient G' Y)
    (hout : ∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
    (hoff : ∀ x ∈ ψ.source, x ∉ guardSet φ c T r)
    (hh : IsFlowCut Y h) (heq : ∀ x ∉ ψ.source, h x = N.cut x)
    (hcut : ∀ x ∈ ψ.source, h x = a * height (morseSign 1) 0 (ψ x)) :
    ∃ (φY : ℝ → M → M) (η : ℝ × ℂ → ℝ), IsFlowOf φY Y ∧ ContDiff ℝ ∞ η ∧ (∀ p, 0 < η p) ∧
      (∀ s w, η (s + 2 * Real.pi, w) = η (s, w)) ∧
      (∀ s w, 0 < rayDeriv (fun v => η (s, v)) w) ∧ (∀ p, ‖η p • p.2‖ ≤ 1 / 4) ∧
      IsFieldNode Y φY ((N.shrink (r / 4)).extend h fun _ : Fin 1 => hb.radialTube η) := by
  obtain ⟨φY, hφ⟩ := exists_isFlowOf hY.contMDiff_field
  obtain ⟨hbox, hc0, hsub⟩ := hb.isFlowBox_ovalBox hY.contMDiff_field hφ hread
  obtain ⟨η, hη, hpos, hper, hray, hle, hT⟩ :=
    hb.exists_scale_sideTube hY.contMDiff_field hφ hread hh hcut
  refine ⟨φY, η, hφ, hη, hpos, hper, hray, hle, ?_⟩
  have hax : ∀ u : ℝ, u ^ 2 = 1 → h (ψ.symm (axisPoint 3 u)) = a * (u ^ 3 / 3 - u) :=
    fun u hu => by
      rw [hcut _ (ψ.map_target (hb.axisPoint_mem_target hu)),
        ψ.right_inv (hb.axisPoint_mem_target hu), height_axisPoint _ hu]
  exact hg.isFieldNode_extend (k := 1) (c₂ := fun _ => hb.ovalBox) hN hX hb hG'
    hY hφ hout hread hoff hh heq
    (iff_of_true (by rw [hax 1 (one_pow 2)]; nlinarith [hb.scale_pos]) le_rfl)
    (iff_of_false (by rw [hax (-1) (by norm_num)]; nlinarith [hb.scale_pos]) (by norm_num))
    (fun _ => hbox) (fun _ => hsub) (fun i i' e => absurd (Subsingleton.elim i i') e)
    (fun p => by simp [hc0, eq_comm]) (fun _ s w => by rw [← hT]; exact ⟨_, rfl⟩)
    (hb.isTubeSystem_radialTube hread hcut hη hpos hper hray hle)
    fun _ p => (hb.ovalPoint_spec (p := (p.1, η p • p.2)) (hle p)).2.1

/-- A periodic radial scaling of shrunk discs is uniformly small. -/
theorem exists_shrink_radial_le {η : ℝ × ℂ → ℝ} (hη : Continuous η)
    (hper : ∀ s w, η (s + 2 * Real.pi, w) = η (s, w)) {e : ℝ} (he : 0 < e) :
    ∃ l₀ ∈ Ioc (0 : ℝ) 1, ∀ l ∈ Ioc 0 l₀, ∀ s w,
      ‖η (s, shrinkDisc l w) • shrinkDisc l w‖ ≤ e := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hη.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC (0, 0) ⟨⟨le_rfl, by positivity⟩, mem_closedBall_self zero_le_one⟩)
  refine ⟨min (1 / 2) (e / (2 * C + 1)), ⟨by positivity, by
    exact (min_le_left _ _).trans (by norm_num)⟩, fun l hl s w => ?_⟩
  have hl2 : l ≤ 1 / 2 := hl.2.trans (min_le_left _ _)
  have hv : ‖shrinkDisc l w‖ ≤ 2 * l := by
    have hd := shrink_denominator_pos (pow_le_one₀ hl.1.le (hl2.trans (by norm_num))) w
    rw [shrinkDisc, norm_smul, Real.norm_of_nonneg (div_nonneg hl.1.le (Real.sqrt_nonneg _)),
      div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 hd), mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ hl.1.le).trans_eq (mul_left_comm l 2 _)
    rw [← sq_le_sq₀ (norm_nonneg w) (by positivity), mul_pow, Real.sq_sqrt hd.le]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.1.le hl2 2) (sq_nonneg ‖w‖)]
  have hbound : |η (s, shrinkDisc l w)| ≤ C := by
    have hp : Periodic (fun t => η (t, shrinkDisc l w)) (2 * Real.pi) := fun t => hper t _
    obtain ⟨t, ht, hte⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos s
    rw [show η (s, shrinkDisc l w) = _ from hte]
    exact hC _ ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 (hv.trans (by linarith))⟩
  rw [norm_smul]
  calc |η (s, shrinkDisc l w)| * ‖shrinkDisc l w‖ ≤ C * (2 * l) :=
        mul_le_mul hbound hv (norm_nonneg _) hC0
    _ ≤ e := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * C + 1)).1 (hl.2.trans (min_le_right _ _))
        nlinarith [hl.1]

end HandleCalculus.Cerf

end
