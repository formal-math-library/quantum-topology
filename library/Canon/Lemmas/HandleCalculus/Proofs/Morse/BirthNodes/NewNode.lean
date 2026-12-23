/-
The node of the function with a birth.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.FieldBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.LinearZeros

/-!
# The node on the far side of a birth

When the chart of a birth is off the guard of a node, the narrowed boxes, boxes at the new point
of index two, if there is one, and a cut which is the old one outside the chart make a node of
the function with the birth.  The cut of the node is also allowed to be moved by a small constant.

## Main results

* `HandleCalculus.Cerf.IsGuard.isFieldNode_extend`: the node with the birth.
* `HandleCalculus.Cerf.eventually_isFlowCut_add_const_of_bound`: small shifts of a cut bounded
  away from zero near infinity;
* `HandleCalculus.Cerf.eventually_isFlowCut_add_const`: small shifts of a cut of a closed manifold.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {G G' h' : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin 4)}
  {φ φ' : ℝ → M → M} {N : Node M} {c : Fin N.count → ℂ × ℂ → M} {T r a b : ℝ} {j : ℕ}
  {ψ : OpenPartialHomeomorph M (Space 3)}

/-- A birth in a chart off the guard: the old boxes, narrowed, and boxes at the new zero of index
two make a node of the function with the birth. -/
theorem IsGuard.isFieldNode_extend (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N)
    (hX : IsPseudoGradient G X) (hb : IsBirth G G' j a b ψ)
    (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G') (hY : IsPseudoGradient G' Y) (hφ' : IsFlowOf φ' Y)
    (hout : ∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign j) (ψ x))
    (hoff : ∀ x ∈ ψ.source, x ∉ guardSet φ c T r)
    (hh : IsFlowCut Y h') (heq : ∀ x ∉ ψ.source, h' x = N.cut x)
    (hlow : h' (ψ.symm (axisPoint 3 1)) < 0 ↔ j ≤ 1)
    (hlow' : h' (ψ.symm (axisPoint 3 (-1))) < 0 ↔ j + 1 ≤ 1)
    {k : ℕ} {c₂ : Fin k → ℂ × ℂ → M} {T₂ : Fin k → ℝ × ℂ → M}
    (hc₂ : ∀ i, IsFlowBox φ' (c₂ i)) (hsub : ∀ i, c₂ i '' boxDomain ⊆ ψ.source)
    (hdis₂ : Pairwise fun i i' => Disjoint (c₂ i '' boxDomain) (c₂ i' '' boxDomain))
    (hcen₂ : ∀ p, ((p = ψ.symm (axisPoint 3 1) ∧ j = 2) ∨
      (p = ψ.symm (axisPoint 3 (-1)) ∧ j + 1 = 2)) ↔ ∃ i, c₂ i 0 = p)
    (hside₂ : ∀ i s w, ∃ t, φ' t (c₂ i ((Circle.exp s : ℂ), squash w)) = T₂ i (s, w))
    (hT₂ : IsTubeSystem {x | h' x = 0} T₂) (hT₂s : ∀ i p, T₂ i p ∈ ψ.source) :
    IsFieldNode Y φ' ((N.shrink (r / 4)).extend h' T₂) := by
  have hr := hg.radius_pos
  have hl : 0 < r / 4 := by positivity
  obtain ⟨hbox, hdis, hsub₁, hside⟩ := hg.persist hN hY.contMDiff_field hφ' hl (by linarith)
    fun x hx => hout x fun hxK => hoff x (hb.core_subset_source (by norm_num) hxK) hx
  obtain ⟨hlin, hiff⟩ := hb.isLinearZero_iff hG' hX hY hout hread hN.isLinearZero
  have hmem : ∀ i p, (N.shrink (r / 4)).tube i p ∈ guardSet φ c T r :=
    fun i p => hg.tube_mem hN hl (by linarith) i p
  have hcen : ∀ p, (p ∉ ψ.source ∧ IsLinearZero X p 2) ↔ ∃ i, c i 0 = p := fun p => by
    refine ⟨fun h => (hg.center p).1 h.2, fun ⟨i, hi⟩ =>
      ⟨fun hps => hoff p hps ?_, (hg.center p).2 ⟨i, hi⟩⟩⟩
    exact hi ▸ mem_iUnion.2 ⟨i, .inl ⟨0, ⟨by simp, by simp [hr.le]⟩, rfl⟩⟩
  have hA : ∀ i : Fin N.count, Fin.append (fun i => narrowBox (c i) (r / 4)) c₂ (i.castAdd k) 0 =
      c i 0 := fun i => by rw [Fin.append_left, narrowBox_zero]
  have hA₂ : ∀ i : Fin k, Fin.append (fun i => narrowBox (c i) (r / 4)) c₂ (i.natAdd N.count) 0 =
      c₂ i 0 := fun i => by rw [Fin.append_right]
  refine isFieldNode_of_boxes hY.contMDiff_field hφ' hlin hh (fun p i hp => ?_) ?_
    (c := Fin.append (fun i => narrowBox (c i) (r / 4)) c₂) ?_ ?_ (fun p => ?_) ?_
  · rcases (hiff p i).1 hp with ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show h' p < 0 ↔ _
      rw [heq p h1]
      exact hN.neg_iff p i h2
    exacts [hlow, hlow']
  · refine IsTubeSystem.append ?_ hT₂ fun i i' p q e => hoff _ (e ▸ hT₂s i' q) (hmem i p)
    have hshr := hN.isTubeSystem.comp_normal
      (contDiff_shrinkDisc hl.le (by linarith [hg.radius_le]))
      (shrinkDisc_injective hl (by linarith [hg.radius_le]))
      (fderiv_shrinkDisc_injective hl (by linarith [hg.radius_le]))
    exact ⟨hshr.contMDiff, hshr.periodic, hshr.mfderiv_injective, hshr.injective, fun i p =>
      (heq _ fun hps => hoff _ hps (hmem i p)).trans (hshr.mem i p)⟩
  · exact Fin.addCases (fun i => by rw [Fin.append_left]; exact hbox i)
      fun i => by rw [Fin.append_right]; exact hc₂ i
  · intro i i' hne
    induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        rw [Fin.append_left, Fin.append_left]
        exact hdis fun h => hne (h ▸ rfl)
      | right i' =>
        rw [Fin.append_left, Fin.append_right]
        exact disjoint_left.2 fun x hx hx' => hoff x (hsub i' hx') (hsub₁ i hx)
    | right i =>
      induction i' using Fin.addCases with
      | left i' =>
        rw [Fin.append_left, Fin.append_right]
        exact disjoint_left.2 fun x hx hx' => hoff x (hsub i hx) (hsub₁ i' hx')
      | right i' =>
        rw [Fin.append_right, Fin.append_right]
        exact hdis₂ fun h => hne (h ▸ rfl)
  · rw [hiff p 2, hcen p, eq_comm (a := 2), eq_comm (a := 2), hcen₂ p]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      exacts [⟨i.castAdd k, (hA i).trans hi⟩, ⟨i.natAdd N.count, (hA₂ i).trans hi⟩]
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, (hA i).symm.trans hi⟩
      | right i => exact .inr ⟨i, (hA₂ i).symm.trans hi⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      intro s w
      obtain ⟨t, ht⟩ := hside i s w
      refine ⟨t, ?_⟩
      simp only [Node.extend, Fin.append_left]
      exact ht
    | right i =>
      intro s w
      obtain ⟨t, ht⟩ := hside₂ i s w
      refine ⟨t, ?_⟩
      simp only [Node.extend, Fin.append_right]
      exact ht

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The derivative of a function moved by a constant. -/
theorem differential_add_const (hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G) (k : ℝ) (x : M)
    (v : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => G y + k) x v = differential (𝓡 4) 𝓘(ℝ, ℝ) G x v := by
  have h := ((hG.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
    (hasMFDerivAt_const k x)).mfderiv
  exact (DFunLike.congr_fun h v).trans (add_zero _)

omit [T2Space M] in
/-- A cut bounded away from zero near infinity, moved by a small constant, is a cut dividing the
zeros in the same way, and the segments of a guard still cross it. -/
theorem eventually_isFlowCut_add_const_of_bound (hN : IsFieldNode X φ N)
    (hg : IsGuard X φ N c T r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hbd : ∀ᶠ x in cocompact M, δ₀ ≤ |N.cut x|) :
    ∀ᶠ k in 𝓝 (0 : ℝ), IsFlowCut X (fun x => N.cut x + k) ∧
      (∀ p, X p = 0 → (N.cut p + k < 0 ↔ N.cut p < 0)) ∧
      (∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → N.cut (φ (-T) (c i (u, v))) + k < 0) ∧
      ∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → 0 < N.cut (φ T (c i (u, v))) + k := by
  have hh := hN.isFlowCut
  set D := fun x => differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut x (X x)
  obtain ⟨K, hK, hKb⟩ := mem_cocompact.1 hbd
  have hB : IsCompact (K ∩ {x | D x ≤ 0}) := hK.inter_right (isClosed_le
    (continuous_differential_apply hN.contMDiff_field hh.contMDiff) continuous_const)
  have h1 : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ x ∈ K ∩ {x | D x ≤ 0}, |k| < |N.cut x| :=
    hB.eventually_forall_of_forall_eventually fun x hx =>
      ((continuous_fst.abs.sub ((hh.contMDiff.continuous.comp continuous_snd).abs)).tendsto
        ((0 : ℝ), x)).eventually (eventually_lt_nhds (b := (0 : ℝ)) (by
          simpa using fun h0 => (hh.pos x h0).not_ge hx.2))
        |>.mono fun z (hz : |z.1| - |N.cut z.2| < 0) => sub_neg.1 hz
  obtain ⟨δ, hδ, hmar⟩ := hg.exists_margin hN.isFlow hh.contMDiff.continuous
  filter_upwards [h1, Metric.ball_mem_nhds (0 : ℝ) hδ, Metric.ball_mem_nhds (0 : ℝ) hδ₀]
    with k hk hkδ hkδ₀
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hkδ₀
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hkδ
  have hfar : ∀ x, D x ≤ 0 → |k| < |N.cut x| := fun x hD => by
    by_cases hx : x ∈ K
    exacts [hk x ⟨hx, hD⟩, hkδ₀.trans_le (hKb hx)]
  refine ⟨⟨hh.contMDiff.add contMDiff_const, fun x hx => ?_⟩, fun p hp => ?_,
    fun i u v hu hv => by linarith [(hmar i u v hu hv).1],
    fun i u v hu hv => by linarith [(hmar i u v hu hv).2]⟩
  · rw [differential_add_const hh.contMDiff]
    refine lt_of_not_ge fun hD => (hfar x hD).ne ?_
    rw [show N.cut x = -k by linarith, abs_neg]
  · have := hfar p (show D p ≤ 0 by simp [D, hp])
    rcases (hh.ne_zero_of_field_eq_zero hp).lt_or_gt with h0 | h0
    · rw [abs_of_neg h0] at this
      exact iff_of_true (by linarith [le_abs_self k]) h0
    · rw [abs_of_pos h0] at this
      exact iff_of_false (by linarith [neg_abs_le k]) h0.not_gt

omit [T2Space M] in
/-- On a closed manifold a cut moved by a small constant is a cut dividing the zeros in the same
way, and the segments of a guard still cross it. -/
theorem eventually_isFlowCut_add_const [CompactSpace M] (hN : IsFieldNode X φ N)
    (hg : IsGuard X φ N c T r) :
    ∀ᶠ k in 𝓝 (0 : ℝ), IsFlowCut X (fun x => N.cut x + k) ∧
      (∀ p, X p = 0 → (N.cut p + k < 0 ↔ N.cut p < 0)) ∧
      (∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → N.cut (φ (-T) (c i (u, v))) + k < 0) ∧
      ∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → 0 < N.cut (φ T (c i (u, v))) + k :=
  eventually_isFlowCut_add_const_of_bound hN hg one_pos (by simp [cocompact_eq_bot])

end HandleCalculus.Cerf

end
