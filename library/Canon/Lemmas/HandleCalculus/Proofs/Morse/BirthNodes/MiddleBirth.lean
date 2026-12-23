/-
The moves of nodes made by a birth at the cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.NewNode
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.OneTwo
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.TwoThree

/-!
# Births at a cut

A birth of a pair one, two or two, three in a chart off the guard of a node is placed if the cut
in the chart is the old function less a suitable constant.  Then some pseudo-gradient of the
function with the birth, equal to the old field off a ball of the chart, has a node which is joined
to the old one by moves: shrinking, the birth of a 1-handle with its cancelling tube or of a
split unknot, and isotopies of the tubes.

## Main results

* `HandleCalculus.Cerf.IsGuard.exists_move_oneTwo`: the pair of indices one and two.
* `HandleCalculus.Cerf.IsGuard.exists_move_twoThree`: the pair of indices two and three.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open HandleCalculus.BirthModel

/-- The heights at the two new points. -/
theorem height_axisPoint (s : Fin 3 → ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    height s 0 (axisPoint 3 u) = u ^ 3 / 3 - u := by
  have h : ‖axisPoint 3 u‖ ^ 2 ≤ 1024 := by
    rw [norm_sq_eq]
    simp [transSq, hu]
  simp [height, coeff, cutoff_eq_one h, transForm]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable [T2Space M] {G G' : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M} {N : Node M} {c : Fin N.count → ℂ × ℂ → M} {T r a b : ℝ}
  {ψ : OpenPartialHomeomorph M (Space 3)}

/-- A birth of a pair of indices one and two centred on the cut, off the guard. -/
theorem IsGuard.exists_move_oneTwo (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N)
    (hX : IsPseudoGradient G X) (hb : IsBirth G G' 1 a b ψ)
    (hG : IsMorseFunction (𝓡 4) G) (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G')
    (hoff : ∀ x ∈ ψ.source, x ∉ guardSet φ c T r)
    (hcut : ∀ x ∈ ψ.source, N.cut x = a * flat (morseSign 1) (ψ x))
    (hflow : ∀ Y : M → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) →
      (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) → ∃ φ', IsFlowOf φ' Y) :
    ∃ (Y : M → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → M → M) (N' : Node M),
      IsPseudoGradient G' Y ∧ (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) ∧
      (∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
        differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x)) ∧
      IsFieldNode Y φ' N' ∧
      (N'.cut = fun x => N.cut x + (G' x - G x)) ∧ ∃ A B, N.IsMove A ∧ N.IsTubeIsotopy A ∧ A.IsMove B ∧
        A.IsBirthOneTwo B ∧
        Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) B N' := by
  obtain ⟨Y, hY, hout, -, hread⟩ := hb.exists_flowField hG.1 hG' hX
  obtain ⟨φ', hφ'⟩ := hflow Y hY.contMDiff_field hout
  have hout' : ∀ x ∉ ψ.source, Y x = X x := fun x hx =>
    hout x fun h => hx (hb.core_subset_source (by norm_num) h)
  set h' : M → ℝ := fun x => N.cut x + (G' x - G x)
  have heq : ∀ x ∉ ψ.source, h' x = N.cut x := fun x hx => by
    simp [h', hb.eq_outside x hx]
  have hon : ∀ x ∈ ψ.source, h' x = G' x + -b := fun x hx => by
    simp only [h', hcut x hx, hb.eq_flat x hx]
    ring
  have hon' : ∀ x ∈ ψ.source, h' x = a * height (morseSign 1) 0 (ψ x) := fun x hx => by
    rw [hon x hx, hb.eq_height x hx]
    ring
  have hax : ∀ u : ℝ, u ^ 2 = 1 → h' (ψ.symm (axisPoint 3 u)) = a * (u ^ 3 / 3 - u) :=
    fun u hu => by
      rw [hon' _ (ψ.map_target (hb.axisPoint_mem_target hu)),
        ψ.right_inv (hb.axisPoint_mem_target hu), height_axisPoint _ hu]
  have hh : IsFlowCut Y h' := by
    refine ⟨hN.isFlowCut.contMDiff.add (hG'.sub hG.1), fun x hx => ?_⟩
    by_cases hxs : x ∈ ψ.source
    · rw [differential_congr (show h' =ᶠ[𝓝 x] fun y => G' y + -b from
        (ψ.open_source.eventually_mem hxs).mono hon), differential_add_const hG']
      refine hY.pos x fun hc => ?_
      rcases (hb.isCriticalPoint_iff hG' hxs).1 hc with e | e <;>
        · rw [hon' x hxs, e, height_axisPoint _ (by norm_num)] at hx
          nlinarith [hb.scale_pos]
    · rw [differential_congr (show h' =ᶠ[𝓝 x] N.cut from
        (hb.eventuallyEq_of_notMem hxs).mono fun y hy => by simp [h', hy]), hout' x hxs]
      exact hN.isFlowCut.pos x (heq x hxs ▸ hx)
  obtain ⟨c₂, T₂, hc₂, hcen, hsub, hside, hT₂s, hT₂, hmove⟩ :=
    exists_tube_oneTwo hb hY.contMDiff_field hφ' hread hh hon'
  have hl : 0 < r / 4 := by linarith [hg.radius_pos]
  have hl1 : r / 4 ≤ 1 := by linarith [hg.radius_le]
  have key := hg.isFieldNode_extend (k := 1) (c₂ := fun _ => c₂) (T₂ := fun _ => T₂) hN hX hb hG'
    hY hφ' hout hread hoff hh heq
    (iff_of_true (by rw [hax 1 (one_pow 2)]; nlinarith [hb.scale_pos]) le_rfl)
    (iff_of_false (by rw [hax (-1) (by norm_num)]; nlinarith [hb.scale_pos]) (by norm_num))
    (fun _ => hc₂) (fun _ => hsub) (fun i i' h => absurd (Subsingleton.elim i i') h)
    (fun p => by simp [hcen, eq_comm]) (fun _ => hside) hT₂ (fun _ => hT₂s)
  have hsh := Node.isMove_shrink hN.isRegular hl hl1
  obtain ⟨B, hB, hbirth, hiso⟩ := hmove _ hsh.2.1
    ⟨G, N, hG, ⟨X, φ, hX, hN⟩, rfl, rfl⟩ hcut heq fun i p hp =>
    hoff _ hp (hg.tube_mem hN hl (by linarith [hg.radius_pos]) i p)
  exact ⟨Y, φ', _, hY, hout, hread, key, rfl, _, B, hsh, Node.isTubeIsotopy_shrink hN.isRegular hl hl1,
    hB, hbirth, hiso⟩

/-- A birth of a pair of indices two and three just above the cut, off the guard. -/
theorem IsGuard.exists_move_twoThree (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N)
    (hX : IsPseudoGradient G X) (hb : IsBirth G G' 2 a b ψ)
    (hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G) (hG' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G')
    (hoff : ∀ x ∈ ψ.source, x ∉ guardSet φ c T r)
    (hcut : ∀ x ∈ ψ.source, N.cut x = a * (flat (morseSign 2) (ψ x) + 100000))
    (hflow : ∀ Y : M → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) →
      (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) → ∃ φ', IsFlowOf φ' Y) :
    ∃ (Y : M → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → M → M) (N' : Node M),
      IsPseudoGradient G' Y ∧ (∀ x ∉ ψ.symm '' closedBall 0 120, Y x = X x) ∧
      (∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
        differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 2) (ψ x)) ∧
      IsFieldNode Y φ' N' ∧
      N'.cut = N.cut ∧ ∃ A B, N.IsMove A ∧ N.IsTubeIsotopy A ∧ A.IsMove B ∧
        A.IsBirthTwoThree B ∧
        Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) B N' := by
  obtain ⟨Y, hY, hout, hYG, hread⟩ := hb.exists_flowField hG hG' hX
  obtain ⟨φ', hφ'⟩ := hflow Y hY.contMDiff_field hout
  have hout' : ∀ x ∉ ψ.source, Y x = X x := fun x hx =>
    hout x fun h => hx (hb.core_subset_source (by norm_num) h)
  have habove : ∀ y ∈ closedBall (0 : Space 3) 46, 0 < flat (morseSign 2) y + 100000 := by
    intro y hy
    have hn := mem_closedBall_zero_iff.1 hy
    have h2 := norm_sq_eq y
    have ht := abs_le.1 (abs_transForm_le (morseSign_sq 2) y)
    have hq := transSq_nonneg y
    have h0 := abs_le.1 (abs_le_of_sq_le_sq (show y 0 ^ 2 ≤ 46 ^ 2 by nlinarith [norm_nonneg y])
      (by norm_num))
    unfold BirthModel.flat
    nlinarith [norm_nonneg y, mul_nonneg (sq_nonneg (y 0)) (by linarith [h0.1] : 0 ≤ y 0 + 46)]
  have hh : IsFlowCut Y N.cut := by
    refine ⟨hN.isFlowCut.contMDiff, fun x hx => ?_⟩
    by_cases hxs : x ∈ ψ.source
    · rw [differential_congr (show N.cut =ᶠ[𝓝 x] fun y => G y + (a * 100000 - b) from
        (ψ.open_source.eventually_mem hxs).mono fun y hy => by
          simp only [hcut y hy, hb.eq_flat y hy]; ring), differential_add_const hG]
      refine hYG x hxs ?_
      rintro ⟨y, hy, rfl⟩
      have hyt := hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)
      rw [hcut _ hxs, ψ.right_inv hyt] at hx
      nlinarith [hb.scale_pos, habove y hy]
    · rw [hout' x hxs]
      exact hN.isFlowCut.pos x hx
  obtain ⟨c₂, T₂, hc₂, hcen, hsub, hside, hT₂s, hT₂, hmove⟩ :=
    exists_tube_twoThree hb hY.contMDiff_field hφ' hread hh hcut
  have hax : ∀ u : ℝ, u = 1 ∨ u = -1 → 0 < N.cut (ψ.symm (axisPoint 3 u)) := fun u hu => by
    have ht := hb.axisPoint_mem_target (show u ^ 2 = 1 from sq_eq_one_iff.2 hu)
    rw [hcut _ (ψ.map_target ht), ψ.right_inv ht]
    refine mul_pos hb.scale_pos ?_
    rcases hu with rfl | rfl <;> simp [BirthModel.flat, transForm] <;> norm_num
  have hl : 0 < r / 4 := by linarith [hg.radius_pos]
  have hl1 : r / 4 ≤ 1 := by linarith [hg.radius_le]
  have key := hg.isFieldNode_extend (k := 1) (c₂ := fun _ => c₂) (T₂ := fun _ => T₂) hN hX hb hG'
    hY hφ' hout hread hoff hh (fun _ _ => rfl)
    (iff_of_false (hax 1 (.inl rfl)).not_gt (by norm_num))
    (iff_of_false (hax (-1) (.inr rfl)).not_gt (by norm_num))
    (fun _ => hc₂) (fun _ => hsub) (fun i i' h => absurd (Subsingleton.elim i i') h)
    (fun p => by simp [hcen, eq_comm]) (fun _ => hside) hT₂ (fun _ => hT₂s)
  have hsh := Node.isMove_shrink hN.isRegular hl hl1
  obtain ⟨B, hB, hbirth, hiso⟩ := hmove _ hsh.2.1 rfl fun i p hp =>
    hoff _ hp (hg.tube_mem hN hl (by linarith [hg.radius_pos]) i p)
  exact ⟨Y, φ', _, hY, hout, hread, key, rfl, _, B, hsh, Node.isTubeIsotopy_shrink hN.isRegular hl hl1,
    hB, hbirth, hiso⟩

end HandleCalculus.Cerf

end
