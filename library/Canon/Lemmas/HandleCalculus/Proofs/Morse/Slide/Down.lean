/-
Tubes in a higher level followed down to the cut of a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.FieldBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing

/-!
# Tubes followed down

Let two cuts of one flow be given, a lower and a higher one.  Tubes in the higher level whose
orbits cross the lower one are followed down to tubes in the lower level, and an isotopy of them
is followed down to an isotopy.  Beside tubes whose cores never reach the higher level, narrowed
enough, such an isotopy is a move of nodes.

## Main results

* `HandleCalculus.Cerf.IsTubeSystem.crossPoint`: tubes followed down;
* `HandleCalculus.Cerf.IsTubeSystem.exists_shrink_notMem`: narrow tubes avoid a compact set;
* `HandleCalculus.Cerf.eqvGen_isKeptMove_extend_crossPoint`: an isotopy followed down.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h k : M → ℝ}
  {m : ℕ} {T : Fin m → ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A shrunk coordinate is small. -/
theorem norm_shrinkDisc_le {l : ℝ} (hl : 0 < l) (h : l ≤ 1 / 2) (w : ℂ) :
    ‖shrinkDisc l w‖ ≤ 2 * l := by
  have h2 := shrink_denominator_pos (pow_le_one₀ hl.le (h.trans (by norm_num)) : l ^ 2 ≤ 1) w
  have hs := Real.sqrt_pos.2 h2
  rw [shrinkDisc, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hl, abs_of_pos hs,
    div_mul_eq_mul_div, div_le_iff₀ hs, mul_assoc, mul_comm l, mul_comm 2 (l * _), mul_assoc]
  rw [mul_comm ‖w‖]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  rw [mul_comm]
  calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (4 * (1 + (1 - l ^ 2) * ‖w‖ ^ 2)) := Real.sqrt_le_sqrt (by
        nlinarith [mul_le_mul h h hl.le (by norm_num), sq_nonneg ‖w‖])
    _ = 2 * Real.sqrt (1 + (1 - l ^ 2) * ‖w‖ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq two_pos.le]

/-- A point of the higher level is the crossing there of its crossing of the lower one. -/
theorem crossPoint_crossPoint (hk : IsFlowCut X k) (hφ : IsFlowOf φ X) {x : M} (hx : k x = 0) :
    crossPoint φ h x ∈ IsFlowCut.crossed φ k ∧ crossPoint φ k (crossPoint φ h x) = x :=
  crossPoint_eq_of_flow_eq hk hφ (t := IsFlowCut.crossTime φ h x) (hφ.apply_neg _ x) hx

/-- Tubes of the higher level whose orbits cross the lower one are followed down to tubes. -/
theorem IsTubeSystem.crossPoint (hh : IsFlowCut X h) (hk : IsFlowCut X k) (hφ : IsFlowOf φ X)
    (hT : IsTubeSystem ({x | k x = 0} ∩ IsFlowCut.crossed φ h) T) :
    IsTubeSystem {x | h x = 0} fun i p => Cerf.crossPoint φ h (T i p) where
  contMDiff i p :=
    (contMDiffAt_crossPoint hh hφ (hT.mem i p).2).comp p (hT.contMDiff i p)
  periodic i t w := congrArg (Cerf.crossPoint φ h) (hT.periodic i t w)
  mfderiv_injective i p := by
    have e : T i = Cerf.crossPoint φ k ∘ fun q => Cerf.crossPoint φ h (T i q) :=
      funext fun q => ((crossPoint_crossPoint (h := h) hk hφ (hT.mem i q).1).2).symm
    have hd := hT.mfderiv_injective i p
    have hD : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
        (fun q => Cerf.crossPoint φ h (T i q)) p :=
      ((contMDiffAt_crossPoint hh hφ (hT.mem i p).2).comp p
        (hT.contMDiff i p)).mdifferentiableAt (by simp)
    have hU := (contMDiffAt_crossPoint hk hφ
      (crossPoint_crossPoint (h := h) hk hφ (hT.mem i p).1).1).mdifferentiableAt (n := ∞) (by simp)
    rw [e, mfderiv_comp p hU hD, ContinuousLinearMap.coe_comp] at hd
    exact hd.of_comp
  injective i j s t w w' e := by
    refine hT.injective i j s t w w' ?_
    rw [← (crossPoint_crossPoint (h := h) hk hφ (hT.mem i (s, w)).1).2,
      ← (crossPoint_crossPoint (h := h) hk hφ (hT.mem j (t, w')).1).2]
    exact congrArg (Cerf.crossPoint φ k) e
  mem i p := apply_crossPoint (hT.mem i p).2

omit [IsManifold (𝓡 4) ∞ M] in
/-- A parameter of a tube may be taken in one period. -/
theorem IsTubeSystem.exists_mem_Icc {S : Set M} (hT : IsTubeSystem S T) (i : Fin m) (s : ℝ)
    (w : ℂ) : ∃ s' ∈ Icc (0 : ℝ) (2 * Real.pi), T i (s, w) = T i (s', w) := by
  obtain ⟨k, hk, -⟩ := existsUnique_zsmul_near_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) s
  rw [zsmul_eq_mul, zsmul_eq_mul] at hk
  refine ⟨s - k * (2 * Real.pi), ⟨by linarith [hk.1], ?_⟩, ?_⟩
  · have := hk.2
    push_cast at this
    linarith
  · rw [← apply_add_int (hT.periodic i) k (s - k * (2 * Real.pi)) w, sub_add_cancel]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes whose cores avoid a closed set avoid it near the cores. -/
theorem IsTubeSystem.exists_radius_notMem {S : Set M} (hT : IsTubeSystem S T) {L : Set M}
    (hL : IsClosed L) (hcore : ∀ i s, T i (s, 0) ∉ L) :
    ∃ r > 0, ∀ (i : Fin m) (s : ℝ) (w : ℂ), ‖w‖ < r → T i (s, w) ∉ L := by
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ (univ : Set (Fin m)) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      T z.1 (z.2, w) ∉ L :=
    (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun w z => T z.1 (z.2, w) ∉ L) fun z _ => by
        have hc : Continuous fun q : ℂ × Fin m × ℝ => T q.2.1 (q.2.2, q.1) := by
          have : Continuous fun q : (Fin m) × ℝ × ℂ => T q.1 q.2 :=
            continuous_prod_of_discrete_left.2 fun i => (hT.contMDiff i).continuous
          exact this.comp (f := fun q : ℂ × Fin m × ℝ => (q.2.1, q.2.2, q.1)) (by fun_prop)
        exact (hc.tendsto (0, z)).eventually (hL.isOpen_compl.eventually_mem (hcore z.1 z.2))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hr, fun i s w hw => ?_⟩
  obtain ⟨s', hs', e⟩ := hT.exists_mem_Icc i s w
  rw [e]
  exact hball w (mem_ball_zero_iff.2 hw) (i, s') ⟨mem_univ _, hs'⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes whose cores avoid a closed set avoid it once they are narrow. -/
theorem IsTubeSystem.exists_shrink_notMem {S : Set M} (hT : IsTubeSystem S T) {L : Set M}
    (hL : IsClosed L) (hcore : ∀ i s, T i (s, 0) ∉ L) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ l, 0 < l → l ≤ δ → ∀ (i : Fin m) (p : ℝ × ℂ),
      T i (p.1, shrinkDisc l p.2) ∉ L := by
  obtain ⟨r, hr, hav⟩ := hT.exists_radius_notMem hL hcore
  refine ⟨min (r / 4) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun l hl hle i p => hav i _ _
      ((norm_shrinkDisc_le hl (hle.trans (min_le_right _ _)) p.2).trans_lt ?_)⟩
  linarith [hle.trans (min_le_left (r / 4) (1 / 2))]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Narrowing a node with further tubes narrows both. -/
theorem Node.shrink_extend (N : Node M) (h : M → ℝ) (l : ℝ) (T : Fin m → ℝ × ℂ → M) :
    (N.extend h T).shrink l =
      (N.shrink l).extend h fun i p => T i (p.1, shrinkDisc l p.2) := by
  refine congrArg (Node.mk h (N.count + m)) (funext fun i => funext fun p => ?_)
  induction i using Fin.addCases with
  | left i => simp [Node.extend, Node.shrink]
  | right i => simp [Node.extend, Node.shrink]

variable [T2Space M]

/-- An isotopy in the higher level of tubes which cross the lower one gives, followed down beside
tubes whose cores do not reach the higher level, joined nodes. -/
theorem eqvGen_isKeptMove_extend_crossPoint (hh : IsFlowCut X h) (hk : IsFlowCut X k)
    (hφ : IsFlowOf φ X) {N : Node M} (hNh : N.cut = h)
    (hcore : ∀ i s, N.tube i (s, 0) ∉ IsFlowCut.crossed φ k) {T' : Fin m → ℝ × ℂ → M}
    (hiso : AreIsotopicTubes ({x | k x = 0} ∩ IsFlowCut.crossed φ h) T T')
    (h₀ : (N.extend h fun i p => Cerf.crossPoint φ h (T i p)).IsRegular)
    (h₁ : (N.extend h fun i p => Cerf.crossPoint φ h (T' i p)).IsRegular) :
    Relation.EqvGen Node.IsKeptMove (N.extend h fun i p => Cerf.crossPoint φ h (T i p))
      (N.extend h fun i p => Cerf.crossPoint φ h (T' i p)) := by
  subst hNh
  obtain ⟨H, hH, hHt, rfl, rfl⟩ := hiso
  set D := Cerf.crossPoint φ N.cut
  set T₀ : Fin m → ℝ × ℂ → M := fun i p => D (H 0 i p)
  have hN : IsTubeSystem N.level N.tube := by
    have e : ∀ i, N.tube i = (N.extend N.cut T₀).tube (i.castAdd m) := fun i =>
      (Fin.append_left N.tube T₀ i).symm
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j s t w w' he => ?_, fun i p => ?_⟩
    · rw [e i]; exact h₀.isTubeSystem.contMDiff _
    · rw [e i]; exact h₀.isTubeSystem.periodic _
    · rw [e i]; exact h₀.isTubeSystem.mfderiv_injective _
    · rw [e i, e j] at he
      obtain ⟨hij, hw⟩ := h₀.isTubeSystem.injective _ _ s t w w' he
      exact ⟨Fin.castAdd_injective _ _ hij, hw⟩
    · rw [e i]; exact h₀.isTubeSystem.mem _ p
  have hDt : ∀ u, IsTubeSystem N.level fun i p => D (H u i p) := fun u =>
    (hHt u).crossPoint hh hk hφ
  -- the compact set swept below by the closed unit tubes
  set F : Fin m × ℝ × ℝ × ℂ → M := fun q => D (H q.2.1 q.1 q.2.2)
  have hFc : Continuous F := continuous_prod_of_discrete_left.2 fun i =>
    continuous_iff_continuousAt.2 fun q => by
      have hc := (contMDiffAt_crossPoint hh hφ ((hHt q.1).mem i q.2).2).continuousAt
      exact hc.comp (f := fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ((hH i).continuous.continuousAt)
  set L := F '' (univ ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)
  have hL : IsClosed L := ((isCompact_univ.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))).image hFc).isClosed
  obtain ⟨δ, hδ, hδ2, hav⟩ := hN.exists_shrink_notMem hL fun i s => by
    rintro ⟨⟨j, u, s', w⟩, -, e⟩
    refine hcore i s ?_
    rw [← e]
    exact (crossPoint_crossPoint hk hφ ((hHt u).mem j (s', w)).1).1
  have hδ1 : δ ≤ 1 := hδ2.trans (by norm_num)
  have hg := contDiff_shrinkDisc hδ.le hδ1
  have hi := shrinkDisc_injective hδ hδ1
  have hd := fderiv_shrinkDisc_injective hδ hδ1
  set G : ℝ → Fin m → ℝ × ℂ → M := fun u i p =>
    D (H (Real.smoothTransition u) i (p.1, shrinkDisc δ p.2))
  set J : ℝ → Fin (N.count + m) → ℝ × ℂ → M := fun u => Fin.append (N.shrink δ).tube (G u)
  have hJ : ∀ u, IsTubeSystem N.level (J u) := fun u =>
    IsTubeSystem.append (hN.comp_normal hg hi hd)
      ((hDt (Real.smoothTransition u)).comp_normal hg hi hd) fun i j p q e => by
        obtain ⟨s', hs', e'⟩ := (hDt (Real.smoothTransition u)).exists_mem_Icc j q.1
          (shrinkDisc δ q.2)
        exact hav δ hδ le_rfl i p ⟨(j, Real.smoothTransition u, s', shrinkDisc δ q.2),
          ⟨mem_univ _, ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, hs',
            mem_closedBall_zero_iff.2 ((norm_shrinkDisc_le hδ hδ2 _).trans (by linarith))⟩,
          e'.symm.trans e.symm⟩
  have hends : ∀ u, (u = 0 ∨ u = 1) →
      (N.extend N.cut fun i p => D (H u i p)).shrink δ = ⟨N.cut, N.count + m, J u⟩ := by
    intro u hu
    rw [Node.shrink_extend]
    refine congrArg (Node.mk N.cut (N.count + m)) ?_
    show Fin.append _ _ = Fin.append _ _
    rcases hu with rfl | rfl <;> simp [G, Node.shrink]
  have hreg : ∀ u, (⟨N.cut, N.count + m, J u⟩ : Node M).IsRegular := fun u =>
    ⟨h₀.contMDiff_cut, h₀.mfderiv_ne_zero, hJ u⟩
  have hmid : Node.IsKeptMove (⟨N.cut, N.count + m, J 0⟩ : Node M) ⟨N.cut, N.count + m, J 1⟩ := by
    refine ⟨hreg 0, hreg 1, .inr (.inl ⟨rfl, rfl, Equiv.refl _, J, fun i => ?_, hJ, rfl,
      fun i => rfl⟩)⟩
    induction i using Fin.addCases with
    | left i =>
      have e : (fun q : ℝ × ℝ × ℂ => J q.1 (i.castAdd m) q.2) =
          fun q : ℝ × ℝ × ℂ => N.tube i (q.2.1, shrinkDisc δ q.2.2) :=
        funext fun q => congrFun (Fin.append_left _ (G q.1) i) q.2
      show ContMDiff _ _ _ fun q : ℝ × ℝ × ℂ => J q.1 (i.castAdd m) q.2
      rw [e]
      exact ((hN.comp_normal hg hi hd).contMDiff i).comp contMDiff_snd
    | right i =>
      have e : (fun q : ℝ × ℝ × ℂ => J q.1 (i.natAdd N.count) q.2) =
          fun q : ℝ × ℝ × ℂ => G q.1 i q.2 :=
        funext fun q => congrFun (Fin.append_right _ (G q.1) i) q.2
      show ContMDiff _ _ _ fun q : ℝ × ℝ × ℂ => J q.1 (i.natAdd N.count) q.2
      rw [e]
      intro q
      have hin : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)))
          (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) ∞
          fun q : ℝ × ℝ × ℂ => (Real.smoothTransition q.1, q.2.1, shrinkDisc δ q.2.2) :=
        (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
          ((contMDiff_fst.comp contMDiff_snd).prodMk
            (hg.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
      exact ((contMDiffAt_crossPoint hh hφ ((hHt (Real.smoothTransition q.1)).mem i _).2).comp q
        ((hH i).comp hin q))
  refine .trans _ _ _ (.rel _ _ (Node.isKeptMove_shrink h₀ hδ hδ1))
    (.trans _ _ _ ?_ (Relation.EqvGen.rel _ _ (Node.isKeptMove_shrink h₁ hδ hδ1)).symm)
  rw [hends 0 (.inl rfl), hends 1 (.inr rfl)]
  exact .rel _ _ hmid

end HandleCalculus.Cerf

end
