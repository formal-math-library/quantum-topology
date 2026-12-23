/-
A product map continued through handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Adjust
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Shift
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.ThroughDefs

/-!
# Through the handles

If a product map of lower sides carries the crossings of the sides of boxes to those of the sides
of boxes over the other cut, point by point, it continues through the boxes: on crossed orbits by
the flows, with the difference of the crossing times slowly switched on, and near the second axes
by the boxes.

## Main results

* `HandleCalculus.exists_isThroughMap`.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M'] [T2Space M']
  {m : ℕ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {c : Fin m → ℂ × ℂ → M} {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {h' : M' → ℝ}
  {c' : Fin m → ℂ × ℂ → M'} {F : M → M'}

/-- **A product map continues through the boxes**, and the cores correspond. -/
theorem exists_isThroughMap (hF : IsProductMap φ h φ' h' F) (H : AreBoxesAbove X φ h c)
    (H' : AreBoxesAbove X' φ' h' c')
    (hmatch : ∀ i (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ < 1 →
      F (crossPoint φ h (c i q)) = crossPoint φ' h' (c' i q)) :
    ∃ G : M → M', IsThroughMap φ h (stageSet φ h c) φ' h' (stageSet φ' h' c') F G ∧
      ∀ x ∈ stageSet φ h c, 0 < h x → (IsOnCore φ' c' (G x) ↔ IsOnCore φ c x) := by
  classical
  obtain ⟨Λ, hΛs, hΛ⟩ := H.exists_sideShift H'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hΛs.continuous.continuousOn)
  obtain ⟨ε, hε, hflow⟩ := hF.exists_flow
  obtain ⟨β, hβs, hβ0, hβI, ⟨B, hB, hβ1⟩, hβd⟩ := exists_switch (ε / 2) C
  set ct := IsFlowCut.crossTime φ h
  set cp := crossPoint φ h
  set ct' := IsFlowCut.crossTime φ' h'
  -- the new time along an orbit through the level
  set lam : M → ℝ → ℝ := fun z s => s + Λ z * β s
  have hlamd : ∀ z s, ∃ d > 0, HasDerivAt (lam z) d s := fun z s => by
    obtain ⟨d, hd, hpos⟩ := hβd s
    exact ⟨1 + Λ z * d, hpos _ (hC z (mem_univ z)), (hasDerivAt_id s).add (hd.const_mul _)⟩
  have hlam_mono : ∀ z, StrictMono (lam z) := fun z => strictMono_of_deriv_pos fun s => by
    obtain ⟨d, hd, hder⟩ := hlamd z s
    rwa [hder.deriv]
  have hlam0 : ∀ z s, s ≤ ε / 2 → lam z s = s := fun z s hs => by simp [lam, hβ0 s hs]
  have hlev : ∀ {x}, x ∈ IsFlowCut.crossed φ h → h (cp x) = 0 := fun hx => apply_crossPoint hx
  have hlev' : ∀ {z}, h z = 0 → h' (F z) = 0 := fun hz =>
    hF.image_level.subset (mem_image_of_mem F hz)
  have hct : ∀ {x}, x ∈ IsFlowCut.crossed φ h → φ (ct x) (cp x) = x := fun {x} _ =>
    H.isFlow.apply_neg (ct x) x
  have hpos_iff : ∀ {x}, x ∈ IsFlowCut.crossed φ h → (0 < h x ↔ 0 < ct x) := fun {x} hx => by
    constructor
    · intro h0
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with hl | he
      · have := H.isFlowCut.pos_of_lt H.isFlow (x := x) (s := 0) (t := -ct x)
          (by rw [H.isFlow.map_zero]; exact h0.le) (by linarith)
        exact this.ne' (hlev hx)
      · have e := hlev hx
        rw [show cp x = φ (-ct x) x from rfl, he, neg_zero, H.isFlow.map_zero] at e
        exact h0.ne' e
    · intro h0
      have := H.isFlowCut.pos_of_lt H.isFlow (x := cp x) (s := 0) (t := ct x)
        (by rw [H.isFlow.map_zero]; exact (hlev hx).ge) h0
      rwa [hct hx] at this
  set G : M → M' := fun x =>
    if h x ≤ 0 then F x
    else if x ∈ IsFlowCut.crossed φ h then φ' (lam (cp x) (ct x)) (F (cp x))
    else if hb : ∃ i v, boxExtend φ (c i) ((0 : ℂ), v) = x then
      boxExtend φ' (c' hb.choose) ((0 : ℂ), hb.choose_spec.choose)
    else F x
  have hGcross : ∀ x ∈ IsFlowCut.crossed φ h, 0 < h x → G x = φ' (lam (cp x) (ct x)) (F (cp x)) :=
    fun x hx h0 => by simp only [G, if_neg (not_le.2 h0), if_pos hx]
  have hGaxis : ∀ i v, G (boxExtend φ (c i) ((0 : ℂ), v)) =
      boxExtend φ' (c' i) ((0 : ℂ), v) := fun i v => by
    obtain ⟨h0, hn⟩ := H.axis_pos_notMem i v
    have hb : ∃ j w, boxExtend φ (c j) ((0 : ℂ), w) = boxExtend φ (c i) ((0 : ℂ), v) := ⟨i, v, rfl⟩
    simp only [G, if_neg (not_le.2 h0), if_neg hn, dif_pos hb]
    obtain ⟨e1, e2⟩ := H.eq_of_boxExtend_eq (by simp [boxOrbits]) (by simp [boxOrbits])
      hb.choose_spec.choose_spec
    have e3 : hb.choose_spec.choose = v := congrArg Prod.snd e2
    rw [e3, e1]
  have hGflow : ∀ z t, h z = 0 → |t| < ε / 2 → G (φ t z) = φ' t (F z) := fun z t hz ht => by
    by_cases ht0 : 0 < t
    · obtain ⟨hx, e⟩ := crossPoint_eq_of_flow_eq H.isFlowCut H.isFlow (t := -t)
        (H.isFlow.neg_apply t z) hz
      have e2 : ct (φ t z) = t :=
        H.isFlowCut.crossTime_eq H.isFlow (by rwa [H.isFlow.neg_apply])
      have hp : 0 < h (φ t z) := (hpos_iff hx).2 (by rw [e2]; exact ht0)
      rw [hGcross _ hx hp, show cp (φ t z) = z from e, e2, hlam0 _ _ (abs_lt.1 ht).2.le]
    · have : h (φ t z) ≤ 0 := not_lt.1 fun hp => by
        rcases (not_lt.1 ht0).lt_or_eq with hl | he
        · have := H.isFlowCut.pos_of_lt H.isFlow hp.le hl
          rw [H.isFlow.map_zero, hz] at this
          exact lt_irrefl _ this
        · rw [he, H.isFlow.map_zero, hz] at hp
          exact lt_irrefl _ hp
      simp only [G, if_pos this]
      exact hflow z t hz (ht.trans (by linarith))
  -- the crossings of side points
  have hside : ∀ i (q : ℂ × ℂ) (hq : q ∈ boxOrbits) (h1 : q.1 ≠ 0),
      F (cp (boxExtend φ (c i) q)) = crossPoint φ' h' (c' i (sidePoint q).1) ∧
        crossPoint φ' h' (boxExtend φ' (c' i) q) = crossPoint φ' h' (c' i (sidePoint q).1) := by
    intro i q hq h1
    obtain ⟨e1, e2, -⟩ := sidePoint_spec hq h1
    rw [show cp (boxExtend φ (c i) q) = cp (c i (sidePoint q).1) from
      (H.crossTime_boxExtend hq h1).2.2]
    exact ⟨hmatch i _ e1 e2, (H'.crossTime_boxExtend hq h1).2.2⟩
  have hGbox : ∀ i, ∃ ρ > 0, ∀ q : ℂ × ℂ, ‖q.1‖ * ‖q.2‖ < 1 / 2 → ‖q.1‖ < ρ →
      G (boxExtend φ (c i) q) = boxExtend φ' (c' i) q := fun i => by
    have hcont : ContinuousOn (fun q => ct (c i q))
        (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (1 / 2)) := by
      rintro q ⟨h1, h2⟩
      rw [mem_sphere_zero_iff_norm] at h1
      rw [mem_closedBall_zero_iff] at h2
      exact ((H.isFlowCut.contMDiffAt_crossTime H.isFlow
        (H.isCrossedSide i q h1 (by linarith))).2.continuousAt.comp
        ((H.isFlowBox i).isLocalDiffeomorphAt q ⟨by rw [h1]; exact one_lt_two,
          by linarith⟩).contMDiffAt.continuousAt).continuousWithinAt
    obtain ⟨T, hT⟩ := ((isCompact_sphere _ _).prod
      (isCompact_closedBall _ _)).exists_bound_of_continuousOn hcont
    refine ⟨Real.exp (-(max B 0 + T + 1)), Real.exp_pos _, fun q hq hρ => ?_⟩
    have hqo : q ∈ boxOrbits := show _ < (1 : ℝ) by linarith
    by_cases h1 : q.1 = 0
    · obtain ⟨a, v⟩ := q
      obtain rfl : a = 0 := h1
      exact hGaxis i v
    obtain ⟨e1, e2, e3⟩ := sidePoint_spec hqo h1
    obtain ⟨hx, hxt, hxp⟩ := H.crossTime_boxExtend (i := i) hqo h1
    have hn : (0 : ℝ) < ‖q.1‖ := norm_pos_iff.2 h1
    have ht : max B 0 + T + 1 ≤ (sidePoint q).2 := by
      have h2 := Real.log_lt_log hn hρ
      rw [Real.log_exp] at h2
      simp only [sidePoint]
      linarith
    have e2' : ‖(sidePoint q).1.2‖ ≤ 1 / 2 := by
      simp only [sidePoint, norm_smul, norm_norm]
      linarith
    have hbound := abs_le.1 (hT (sidePoint q).1
      ⟨by rw [mem_sphere_zero_iff_norm, e1], by rwa [mem_closedBall_zero_iff]⟩)
    have hbig : B ≤ ct (boxExtend φ (c i) q) ∧ 0 < ct (boxExtend φ (c i) q) := by
      have h3 : ct (boxExtend φ (c i) q) = ct (c i (sidePoint q).1) + (sidePoint q).2 := hxt
      constructor <;> linarith [le_max_left B 0, le_max_right B 0]
    rw [hGcross _ hx ((hpos_iff hx).2 hbig.2)]
    simp only [lam, hβ1 _ hbig.1, mul_one]
    rw [show cp (boxExtend φ (c i) q) = cp (c i (sidePoint q).1) from hxp, hΛ i _ e1 e2',
      hmatch i _ e1 e2, show ct (boxExtend φ (c i) q) =
        ct (c i (sidePoint q).1) + (sidePoint q).2 from hxt, H'.boxExtend_eq_flow_side hqo h1]
    show φ' _ (φ' (-ct' (c' i (sidePoint q).1)) _) = _
    rw [← H'.isFlow.map_add]
    congr 1
    ring
  have hGc : ∀ x ∈ IsFlowCut.crossed φ h, 0 < h x → G x ∈ IsFlowCut.crossed φ' h' ∧
      crossPoint φ' h' (G x) = F (cp x) ∧ ct' (G x) = lam (cp x) (ct x) ∧ 0 < h' (G x) := by
    intro x hx h0
    rw [hGcross x hx h0]
    have hz := hlev' (hlev hx)
    obtain ⟨a1, a2⟩ := crossPoint_eq_of_flow_eq H'.isFlowCut H'.isFlow (t := -lam (cp x) (ct x))
      (H'.isFlow.neg_apply _ _) hz
    refine ⟨a1, a2, H'.isFlowCut.crossTime_eq H'.isFlow (by rwa [H'.isFlow.neg_apply]), ?_⟩
    refine H'.isFlowCut.pos_of_lt H'.isFlow (s := 0) (by rw [H'.isFlow.map_zero, hz]) ?_
    have := hlam_mono (cp x) ((hpos_iff hx).1 h0)
    rwa [hlam0 _ 0 (by linarith)] at this
  have hnear : ∀ x, h x ≤ 0 → G =ᶠ[𝓝 x] F := fun x hxle => by
    rcases hxle.lt_or_eq with hlt | he
    · filter_upwards [(H.isFlowCut.contMDiff.continuous.tendsto x).eventually
        (eventually_lt_nhds hlt)] with z hz
      simp only [G, if_pos hz.le]
    · obtain ⟨hx, hcx⟩ := crossPoint_eq_of_flow_eq H.isFlowCut H.isFlow (t := 0)
        (H.isFlow.map_zero x) he
      have ht : ct x = 0 :=
        H.isFlowCut.crossTime_eq H.isFlow (by rw [neg_zero, H.isFlow.map_zero, he])
      obtain ⟨hnhds, hcts⟩ := H.isFlowCut.contMDiffAt_crossTime H.isFlow hx
      filter_upwards [hnhds, hcts.continuousAt.eventually
        (isOpen_Ioo.mem_nhds (show ct x ∈ Ioo (-(ε / 2)) (ε / 2) by
          rw [ht]; constructor <;> linarith))] with z hz hzt
      have hz' : |ct z| < ε / 2 := abs_lt.2 hzt
      rw [← hct hz, hGflow _ _ (hlev hz) hz', hflow _ _ (hlev hz) (hz'.trans (by linarith))]
  refine ⟨G, ⟨?_, hnear, ?_, ?_, ?_, ?_, ?_,
    fun x hx h0 => ⟨(hGc x hx h0).1, (hGc x hx h0).2.1⟩⟩, ?_⟩
  · -- a local diffeomorphism
    intro x hxD
    rcases le_or_gt (h x) 0 with hle | hgt
    · exact (hF.isLocalDiffeomorphAt x hle).congr_of_eventuallyEq (hnear x hle)
    rcases hxD with hle | hx | ⟨i, v, rfl⟩
    · exact absurd hle (not_le.2 hgt)
    · -- on a crossed orbit the flows, adjusted
      set G₀ : M → M' := fun z => φ' (ct z) (F (cp z))
      have hG₀ : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G₀ x := by
        refine ((((H.isFlow.isLocalDiffeomorph_time (-ct x)) x).comp (K := 𝓡 4) (P := M')
          (hF.isLocalDiffeomorphAt (cp x) (hlev hx).le)).comp (K := 𝓡 4) (P := M')
          (H'.isFlow.isLocalDiffeomorph_time (ct x) _)).congr_of_eventuallyEq ?_
        obtain ⟨hnhds, hcts⟩ := H.isFlowCut.contMDiffAt_crossTime H.isFlow hx
        filter_upwards [hnhds, hcts.continuousAt.eventually (isOpen_Ioo.mem_nhds
          (show ct x ∈ Ioo (ct x - ε) (ct x + ε) by constructor <;> linarith))] with z hz hzt
        have e : φ (-ct x) z = φ (-ct x + ct z) (cp z) := by rw [H.isFlow.map_add, hct hz]
        show φ' (ct z) (F (cp z)) = φ' (ct x) (F (φ (-ct x) z))
        rw [e, hflow _ _ (hlev hz) (abs_lt.2 ⟨by linarith [hzt.1], by linarith [hzt.2]⟩),
          ← H'.isFlow.map_add]
        ring_nf
      set Δ : M → ℝ := fun z => Λ (cp z) * β (ct z)
      have hΔ : ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ Δ z := by
        filter_upwards [(isOpen_crossed H.isFlowCut H.isFlow).mem_nhds hx] with z hz
        exact (hΛs.contMDiffAt.comp z (contMDiffAt_crossPoint H.isFlowCut H.isFlow hz)).mul
          (hβs.contMDiff.contMDiffAt.comp z (H.isFlowCut.contMDiffAt_crossTime H.isFlow hz).2)
      have hadj : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (fun z => φ' (Δ z) (G₀ z)) x := by
        have hX : X x ≠ 0 := fun h0 => by
          have e := H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field h0 (-ct x)
          exact hgt.ne' (by rw [← e]; exact hlev hx)
        obtain ⟨d, hd0, hd⟩ := hlamd (cp x) (ct x)
        refine isLocalDiffeomorphAt_flow_adjust H.isFlow H'.isFlow hG₀ hΔ hX (θ := id) rfl
          (hasDerivAt_id 0) (Eventually.of_forall fun s => ?_) (e := d) ?_ hd0.ne'
        · show φ' (ct (φ s x)) (F (cp (φ s x))) = φ' s (φ' (ct x) (F (cp x)))
          rw [show cp (φ s x) = cp x from crossPoint_flow H.isFlowCut H.isFlow hx s,
            show ct (φ s x) = ct x + s from (H.isFlowCut.crossTime_flow H.isFlow hx s).2,
            ← H'.isFlow.map_add, add_comm]
        · have h1 : HasDerivAt (fun s => lam (cp x) (ct x + s) - ct x) d 0 :=
            (HasDerivAt.comp_const_add (ct x) 0 (by rwa [add_zero])).sub_const _
          refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          show s + Λ (cp (φ s x)) * β (ct (φ s x)) = _
          rw [show cp (φ s x) = cp x from crossPoint_flow H.isFlowCut H.isFlow hx s,
            show ct (φ s x) = ct x + s from (H.isFlowCut.crossTime_flow H.isFlow hx s).2]
          simp only [lam]
          ring
      refine hadj.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_crossed H.isFlowCut H.isFlow).mem_nhds hx,
        (H.isFlowCut.contMDiff.continuous.tendsto x).eventually (eventually_gt_nhds hgt)]
        with z hz hz0
      rw [hGcross z hz hz0, ← H'.isFlow.map_add]
      show φ' (ct z + Λ (cp z) * β (ct z)) _ = _
      rw [add_comm]
    · -- near the second axes the boxes
      obtain ⟨ρ, hρ, hGρ⟩ := hGbox i
      have hq : (((0 : ℂ), v) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
      refine _root_.Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        ((H.isFlowBox i).isLocalDiffeomorphAt_boxExtend H.isFlow hq)
        ((H'.isFlowBox i).isLocalDiffeomorphAt_boxExtend H'.isFlow hq) ?_
      filter_upwards [(isOpen_lt (continuous_fst.norm.mul continuous_snd.norm)
          continuous_const).mem_nhds (show ‖((0 : ℂ), v).1‖ * ‖((0 : ℂ), v).2‖ < 1 / 2 by simp),
        (isOpen_lt continuous_fst.norm continuous_const).mem_nhds
          (show ‖((0 : ℂ), v).1‖ < ρ by simpa)] with q h1 h2 using hGρ q h1 h2
  · -- above the cut
    rintro x (hle | hx | ⟨i, v, rfl⟩) h0
    · exact absurd hle (not_le.2 h0)
    · exact ⟨(hGc x hx h0).2.2.2, .inr (.inl (hGc x hx h0).1)⟩
    · rw [hGaxis]
      exact ⟨(H'.axis_pos_notMem i v).1, .inr (.inr ⟨i, v, rfl⟩)⟩
  · rintro x' (hle | hx' | ⟨i, v, rfl⟩) h0'
    · exact absurd hle (not_le.2 h0')
    · obtain ⟨z, hz, hFz⟩ := hF.image_level.symm.subset (apply_crossPoint hx')
      have hcont : Continuous (lam z) :=
        continuous_id.add (continuous_const.mul hβs.continuous)
      obtain ⟨s, hs⟩ : ct' x' ∈ range (lam z) := by
        have hb : ∀ s, |lam z s - s| ≤ C := fun s => by
          simp only [lam, add_sub_cancel_left, abs_mul]
          calc |Λ z| * |β s| ≤ |Λ z| * 1 :=
                mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(hβI s).1], (hβI s).2⟩)
                  (abs_nonneg _)
            _ ≤ C := by rw [mul_one]; exact hC z (mem_univ z)
        exact mem_range_of_exists_le_of_exists_ge hcont
          ⟨ct' x' - C, by linarith [(abs_le.1 (hb (ct' x' - C))).2]⟩
          ⟨ct' x' + C, by linarith [(abs_le.1 (hb (ct' x' + C))).1]⟩
      have hs0 : 0 < s := by
        by_contra hle
        have h2 := hlam_mono z |>.monotone (not_lt.1 hle)
        rw [hs, hlam0 z 0 (by linarith)] at h2
        rcases h2.lt_or_eq with hl | he'
        · have := H'.isFlowCut.pos_of_lt H'.isFlow (x := x') (s := 0) (t := -ct' x')
            (by rw [H'.isFlow.map_zero]; exact h0'.le) (by linarith)
          exact this.ne' (IsFlowCut.apply_crossTime hx')
        · have e := apply_crossPoint hx'
          rw [crossPoint, show IsFlowCut.crossTime φ' h' x' = 0 from he', neg_zero,
            H'.isFlow.map_zero] at e
          exact h0'.ne' e
      obtain ⟨hx, hcx⟩ := crossPoint_eq_of_flow_eq H.isFlowCut H.isFlow (t := -s)
        (H.isFlow.neg_apply s z) hz
      have hts : ct (φ s z) = s := H.isFlowCut.crossTime_eq H.isFlow (by rwa [H.isFlow.neg_apply])
      have hpos : 0 < h (φ s z) := (hpos_iff hx).2 (by rw [hts]; exact hs0)
      refine ⟨φ s z, .inr (.inl hx), hpos, ?_⟩
      rw [hGcross _ hx hpos, hts, show cp (φ s z) = z from hcx, hs, hFz]
      exact H'.isFlow.apply_neg (ct' x') x'
    · exact ⟨_, .inr (.inr ⟨i, v, rfl⟩), (H.axis_pos_notMem i v).1, hGaxis i v⟩
  · rintro x (hle | hx | ⟨i, v, rfl⟩) h0
    · exact absurd hle (not_le.2 h0)
    · refine ⟨fun s => lam (cp x) (ct x + s) - lam (cp x) (ct x), by simp, fun s hs => ?_⟩
      obtain ⟨hxs, hts⟩ := H.isFlowCut.crossTime_flow H.isFlow hx s
      refine ⟨.inr (.inl hxs), ?_, ?_⟩
      · rw [hGcross _ hxs hs, hGcross x hx h0, ← H'.isFlow.map_add,
          show cp (φ s x) = cp x from crossPoint_flow H.isFlowCut H.isFlow hx s,
          show ct (φ s x) = ct x + s from hts, sub_add_cancel]
      · obtain ⟨d, hd, hder⟩ := hlamd (cp x) (ct x + s)
        exact ⟨d, hd, (HasDerivAt.comp_const_add (ct x) s hder).sub_const _⟩
    · have hq : (((0 : ℂ), v) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
      have hflowv : ∀ s, boxFlow s (((0 : ℂ), v) : ℂ × ℂ) = ((0 : ℂ), Real.exp s • v) :=
        fun s => by simp [boxFlow_apply]
      refine ⟨id, rfl, fun s _ => ⟨?_, ?_, 1, one_pos, hasDerivAt_id s⟩⟩
      · rw [(H.isFlowBox i).flow_boxExtend H.isFlow hq, hflowv]
        exact .inr (.inr ⟨i, _, rfl⟩)
      · rw [(H.isFlowBox i).flow_boxExtend H.isFlow hq, hflowv, hGaxis, hGaxis, ← hflowv]
        exact ((H'.isFlowBox i).flow_boxExtend H'.isFlow hq s).symm
  · -- above the cut it is injective
    rintro x ⟨hxD, h0⟩ y ⟨hyD, h0'⟩ e
    rcases hxD with hle | hx | ⟨i, v, rfl⟩
    · exact absurd hle (not_le.2 h0)
    · obtain ⟨a1, a2, a3, -⟩ := hGc x hx h0
      rcases hyD with hle | hy | ⟨j, w, rfl⟩
      · exact absurd hle (not_le.2 h0')
      · obtain ⟨-, b2, b3, -⟩ := hGc y hy h0'
        have hz : cp x = cp y := hF.injOn (hlev hx).le (hlev hy).le (by rw [← a2, ← b2, e])
        have ht : ct x = ct y := (hlam_mono (cp x)).injective (by rw [← a3, e, b3, hz])
        rw [← hct hx, ← hct hy, hz, ht]
      · exact absurd (e ▸ a1) (hGaxis j w ▸ (H'.axis_pos_notMem j w).2)
    · rcases hyD with hle | hy | ⟨j, w, rfl⟩
      · exact absurd hle (not_le.2 h0')
      · exact absurd (e.symm ▸ (hGc y hy h0').1) (hGaxis i v ▸ (H'.axis_pos_notMem i v).2)
      · rw [hGaxis, hGaxis] at e
        obtain ⟨rfl, e2⟩ := H'.eq_of_boxExtend_eq (by simp [boxOrbits]) (by simp [boxOrbits]) e
        rw [e2]
  · -- different orbits
    rintro x hxD y hyD h0 h0' r e
    rcases hxD with hle | hx | ⟨i, v, rfl⟩
    · exact absurd hle (not_le.2 h0)
    · obtain ⟨a1, a2, -, -⟩ := hGc x hx h0
      rcases hyD with hle | hy | ⟨j, w, rfl⟩
      · exact absurd hle (not_le.2 h0')
      · obtain ⟨-, b2, -, -⟩ := hGc y hy h0'
        rw [← e, crossPoint_flow H'.isFlowCut H'.isFlow a1, a2] at b2
        exact (crossPoint_eq_iff H.isFlowCut H.isFlow hx).1
          ⟨hy, hF.injOn (hlev hx).le (hlev hy).le b2⟩
      · rw [hGaxis] at e
        exact absurd (e ▸ (H'.isFlowCut.crossTime_flow H'.isFlow a1 r).1)
          (H'.axis_pos_notMem j w).2
    · have hq : (((0 : ℂ), v) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
      rcases hyD with hle | hy | ⟨j, w, rfl⟩
      · exact absurd hle (not_le.2 h0')
      · have := (H'.isFlowCut.crossTime_flow H'.isFlow (hGc y hy h0').1 (-r)).1
        rw [← e, H'.isFlow.neg_apply, hGaxis] at this
        exact absurd this (H'.axis_pos_notMem i v).2
      · rw [hGaxis, hGaxis, (H'.isFlowBox i).flow_boxExtend H'.isFlow hq] at e
        obtain ⟨rfl, e2⟩ := H'.eq_of_boxExtend_eq (boxFlow_mem_boxOrbits hq r)
          (by simp [boxOrbits]) e
        exact ⟨r, by rw [(H.isFlowBox i).flow_boxExtend H.isFlow hq, e2]⟩
  · -- the cores
    rintro x hxD h0
    rcases hxD with hle | hx | ⟨i, v, rfl⟩
    · exact absurd hle (not_le.2 h0)
    · obtain ⟨a1, a2, -, -⟩ := hGc x hx h0
      constructor
      · rintro ⟨i, q, hq, h2, e⟩
        have h1 : q.1 ≠ 0 := (H'.crossed_iff hq).1 (e ▸ a1)
        obtain ⟨e1, e2', -⟩ := sidePoint_spec hq h1
        obtain ⟨hc1, hc2⟩ := hside i q hq h1
        have hz : cp (boxExtend φ (c i) q) = cp x := hF.injOn
          (hlev (H.crossTime_boxExtend hq h1).1).le (hlev hx).le (by rw [hc1, ← hc2, e, a2])
        obtain ⟨t, ht⟩ := (crossPoint_eq_iff H.isFlowCut H.isFlow
          (H.crossTime_boxExtend hq h1).1).1 ⟨hx, hz⟩
        rw [(H.isFlowBox i).flow_boxExtend H.isFlow hq] at ht
        exact ⟨i, _, boxFlow_mem_boxOrbits hq t, by simp [boxFlow_apply, h2], ht⟩
      · rintro ⟨i, q, hq, h2, rfl⟩
        have h1 : q.1 ≠ 0 := (H.crossed_iff hq).1 hx
        obtain ⟨hc1, hc2⟩ := hside i q hq h1
        obtain ⟨t, ht⟩ := (crossPoint_eq_iff H'.isFlowCut H'.isFlow
          (H'.crossTime_boxExtend hq h1).1).1 ⟨a1, by rw [hc2, a2, hc1]⟩
        rw [(H'.isFlowBox i).flow_boxExtend H'.isFlow hq] at ht
        exact ⟨i, _, boxFlow_mem_boxOrbits hq t, by simp [boxFlow_apply, h2], ht⟩
    · have hq : (((0 : ℂ), v) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
      rw [hGaxis]
      constructor
      · rintro ⟨j, q, hqo, h2, e⟩
        obtain ⟨-, rfl⟩ := H'.eq_of_boxExtend_eq hqo hq e
        exact ⟨i, _, hq, h2, rfl⟩
      · rintro ⟨j, q, hqo, h2, e⟩
        obtain ⟨-, rfl⟩ := H.eq_of_boxExtend_eq hqo hq e
        exact ⟨i, _, hq, h2, rfl⟩

end HandleCalculus

end
