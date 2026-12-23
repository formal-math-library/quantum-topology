/-
Moving a node to another cut of its field by a flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Recut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField

/-!
# A node and the node carried to another cut differ by an ambient move

Two cuts of a field which divide the zeros in the same way meet the same orbits.  The flow of the
field multiplied by the difference of the crossing times, cut off, carries each point of the first
level along its orbit to the second level, hence the lower side to the lower side and a node to
the node carried to the second cut.

## Main results

* `HandleCalculus.Cerf.exists_flow_crossPoint_of_crossed`: the flow between two compact levels
  with the same crossed orbits.
* `HandleCalculus.Cerf.exists_flow_crossPoint`: the flow between the levels on a closed manifold.
* `HandleCalculus.Cerf.Node.isMove_recut`: carrying a node to another cut is a move.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h h' : M → ℝ}

/-- Two cuts of a field with compact levels and the same crossed orbits differ by a flow of
compact support which carries each point of the first level to the crossing of its orbit with the
second, if outside every compact set of crossed points each half orbit on one side of the first
cut has a point on the same side of the second.  The flow moves no point outside a given open set
which contains the segments of orbits between the two levels. -/
theorem exists_flow_crossPoint_of_crossed_within [SigmaCompactSpace M]
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hL : IsCompact {x | h x = 0})
    (hD : ∀ x, x ∈ IsFlowCut.crossed φ h ↔ x ∈ IsFlowCut.crossed φ h')
    (hneg : ∀ K, IsCompact K → K ⊆ IsFlowCut.crossed φ h → ∀ x, h x < 0 →
      ∃ t ≤ 0, φ t x ∉ K ∧ h' (φ t x) < 0)
    (hpos : ∀ K, IsCompact K → K ⊆ IsFlowCut.crossed φ h → ∀ x, 0 < h x →
      ∃ t, 0 ≤ t ∧ φ t x ∉ K ∧ 0 < h' (φ t x))
    {O : Set M} (hO : IsOpen O) (hin : ∀ x, h x = 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      φ (u * (IsFlowCut.crossTime φ h x - IsFlowCut.crossTime φ h' x)) x ∈ O) :
    ∃ (ψ : ℝ → M → M) (Y : M → EuclideanSpace ℝ (Fin 4)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) ∧
      IsFlowOf ψ Y ∧ IsFlowMap (ψ 1) ∧ (∀ x, h' (ψ 1 x) = 0 ↔ h x = 0) ∧
      (∀ x, h' (ψ 1 x) < 0 ↔ h x < 0) ∧ (∀ x, h x = 0 → ψ 1 x = crossPoint φ h' x) ∧
      ∀ x ∉ O, ψ 1 x = x := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 4) (M := M)
  set D := IsFlowCut.crossed φ h
  have hDo : IsOpen D := isOpen_crossed hh hφ
  set T : M → ℝ := fun x => IsFlowCut.crossTime φ h x - IsFlowCut.crossTime φ h' x
  have hTs : ∀ x ∈ D, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ T x := fun x hx =>
    (hh.contMDiffAt_crossTime hφ hx).2.sub (hh'.contMDiffAt_crossTime hφ ((hD x).1 hx)).2
  have hTinv : ∀ x ∈ D, ∀ s, T (φ s x) = T x := fun x hx s => by
    simp only [T, (hh.crossTime_flow hφ hx s).2, (hh'.crossTime_flow hφ ((hD x).1 hx) s).2]
    ring
  have hTlevel : ∀ x, h x = 0 → φ (T x) x = crossPoint φ h' x := fun x hx => by
    simp only [T, crossPoint, hh.crossTime_eq hφ (x := x) (t := 0)
      (by simpa [hφ.map_zero] using hx), zero_sub]
  have hZD : ∀ x, h x = 0 → x ∈ D := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  -- the segments between the levels form a compact set of crossed points
  set S : Set M := (fun q : ℝ × M => φ (q.1 * T q.2) q.2) '' (Icc 0 1 ×ˢ {x | h x = 0})
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod hL).image_of_continuousOn ?_
    refine hφ.continuous.comp_continuousOn (f := fun q : ℝ × M => (q.1 * T q.2, q.2)) ?_
    exact (continuousOn_fst.mul (ContinuousOn.comp
      (fun x hx => (hTs x (hZD x hx)).continuousAt.continuousWithinAt) continuousOn_snd
        fun q hq => hq.2)).prodMk continuousOn_snd
  have hSD : S ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hh.crossTime_flow hφ (hZD q.2 hq.2) _).1
  obtain ⟨K, hK, hSK, hKDO⟩ := exists_compact_between hS (hDo.inter hO)
    (subset_inter hSD (by rintro _ ⟨q, hq, rfl⟩; exact hin q.2 hq.2 q.1 hq.1))
  have hKD : K ⊆ D := hKDO.trans inter_subset_left
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4)
    (isOpen_interior (s := K)).isClosed_compl hS.isClosed
    (disjoint_left.2 fun y hy hyS => hy (hSK hyS)) (n := (⊤ : ℕ∞))
  have hρsupp : tsupport (ρ : M → ℝ) ⊆ D :=
    (closure_minimal (fun y (hy : ρ y ≠ 0) => by_contra fun hyK =>
      hy (hρ0 fun hyi => hyK (interior_subset hyi))) hK.isClosed).trans hKD
  have hρK : ∀ x ∉ K, ρ x = 0 := fun x hx => hρ0 fun hxi => hx (interior_subset hxi)
  let k : M → ℝ := fun x => ρ x * T x
  have hk : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun y hy =>
    ρ.contMDiff.contMDiffAt.mul (hTs y (hρsupp (tsupport_mul_subset_left hy)))
  let Y : M → EuclideanSpace ℝ (Fin 4) := fun x => k x • X x
  have hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M) :=
    hk.smul_section hX
  have hY0 : ∀ x ∉ K, Y x = 0 := fun x hx => by simp [Y, k, hρK x hx]
  obtain ⟨ψ, h0, hadd, hcurve, -⟩ := exists_flow_of_eq_zero hY hK hY0
  have hψ : IsFlowOf ψ Y := ⟨contMDiff_flow_of_eq_zero hY h0 hcurve hK hY0, h0, hadd, hcurve⟩
  -- a point of the first level moves as in the flow of a multiple of the field
  have hmove : ∀ x, h x = 0 → ψ 1 x = crossPoint φ h' x := by
    intro x hx
    have hscaled : IsFlowOf (fun u => φ (u * T x)) fun y => T x • X y :=
      { contMDiff := hφ.contMDiff.comp (((contDiff_id.mul contDiff_const).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd)
        map_zero := fun y => by simp [hφ.map_zero]
        map_add := fun a b y => by rw [add_mul, hφ.map_add]
        isIntegralCurve := fun y => (hφ.isIntegralCurve y).comp_mul (T x) }
    have heq := hscaled.eqOn_of_forall_eq hψ hY (x := φ (1 / 2 * T x) x) (a := -(1 / 2))
      (b := 1 / 2) ⟨by norm_num, by norm_num⟩ fun u hu => by
        have e : φ (u * T x) (φ (1 / 2 * T x) x) = φ ((u + 1 / 2) * T x) x := by
          rw [← hφ.map_add, add_mul]
        show k (φ (u * T x) _) • X _ = T x • X _
        simp only [e, k, hTinv x (hZD x hx)]
        rw [show ρ (φ ((u + 1 / 2) * T x) x) = 1 from hρ1 ⟨(u + 1 / 2, x),
          ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hx⟩, rfl⟩, one_mul]
    have c1 : Continuous fun u => ψ u (φ (1 / 2 * T x) x) :=
      hψ.continuous.comp (continuous_id.prodMk continuous_const)
    have c2 : Continuous fun u => φ (u * T x) (φ (1 / 2 * T x) x) :=
      hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have hcl := heq.closure c1 c2
    rw [closure_Ioo (by norm_num)] at hcl
    have h0 := hcl (left_mem_Icc.2 (by norm_num))
    have h1 := hcl (right_mem_Icc.2 (by norm_num))
    simp only [← hφ.map_add] at h0 h1
    rw [show -(1 / 2) * T x + 1 / 2 * T x = 0 by ring, hφ.map_zero] at h0
    rw [show 1 / 2 * T x + 1 / 2 * T x = T x by ring] at h1
    rw [← hTlevel x hx, ← h1]
    conv_lhs => rw [← h0]
    rw [← hψ.map_add]
    norm_num
  have hiff : ∀ x, h' (ψ 1 x) = 0 ↔ h x = 0 := by
    refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have hy : ψ 1 x ∈ D := (hD _).2 ⟨0, by rwa [hφ.map_zero]⟩
      have hy0 := apply_crossPoint hy
      have hm : ψ 1 (crossPoint φ h (ψ 1 x)) = ψ 1 x := by
        rw [hmove _ hy0, show crossPoint φ h' (crossPoint φ h (ψ 1 x)) = crossPoint φ h' (ψ 1 x)
          from crossPoint_flow hh' hφ ((hD _).1 hy) _, crossPoint,
          hh'.crossTime_eq hφ (t := 0) (by simpa [hφ.map_zero] using hx), neg_zero, hφ.map_zero]
      have e := congrArg (ψ (-1)) hm
      rw [hψ.neg_apply, hψ.neg_apply] at e
      exact e ▸ hy0
    · rw [hmove x hx]
      exact apply_crossPoint ((hD x).1 (hZD x hx))
  refine ⟨ψ, Y, hY, hψ, IsFlowMap.of_eq_zero hY hψ hK hY0, hiff, fun x => ?_, hmove,
    fun x hx => hψ.eq_self_of_field_eq_zero hY (hY0 x fun h => hx (hKDO h).2) 1⟩
  have hG : Continuous fun t => h' (ψ 1 (φ t x)) := hh'.contMDiff.continuous.comp
    (hψ.continuous.comp (continuous_const.prodMk
      (hφ.continuous.comp (continuous_id.prodMk continuous_const))))
  have hfix : ∀ y ∉ K, ψ 1 y = y := fun y hy => hψ.eq_self_of_field_eq_zero hY (hY0 y hy) 1
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · refine iff_of_true (not_le.1 fun hge => ?_) hlt
    obtain ⟨t, ht, htK, ht'⟩ := hneg K hK hKD x hlt
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht hG.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by rw [hfix _ htK]; exact ht'.le, by rw [hφ.map_zero]; exact hge⟩)
    rcases hu.2.eq_or_lt with rfl | hu'
    · exact hlt.ne ((hiff x).1 (by simpa only [hφ.map_zero] using hu0))
    · have := hh.pos_of_lt hφ ((hiff _).1 hu0).ge hu'
      rw [hφ.map_zero] at this
      exact this.not_gt hlt
  · simp [(hiff x).2 heq, heq]
  · refine iff_of_false (fun hle => ?_) hgt.asymm
    obtain ⟨t, ht, htK, ht'⟩ := hpos K hK hKD x hgt
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht hG.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by rw [hφ.map_zero]; exact hle.le, by rw [hfix _ htK]; exact ht'.le⟩)
    rcases hu.1.eq_or_lt with rfl | hu'
    · exact hgt.ne' ((hiff x).1 (by simpa only [hφ.map_zero] using hu0))
    · have := hh.pos_of_lt hφ (s := 0) (by rw [hφ.map_zero]; exact hgt.le) hu'
      rw [(hiff _).1 hu0] at this
      exact this.false

/-- Two cuts of a field with compact levels and the same crossed orbits differ by a flow of
compact support which carries each point of the first level to the crossing of its orbit with the
second, if outside every compact set of crossed points each half orbit on one side of the first
cut has a point on the same side of the second. -/
theorem exists_flow_crossPoint_of_crossed [SigmaCompactSpace M]
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hL : IsCompact {x | h x = 0})
    (hD : ∀ x, x ∈ IsFlowCut.crossed φ h ↔ x ∈ IsFlowCut.crossed φ h')
    (hneg : ∀ K, IsCompact K → K ⊆ IsFlowCut.crossed φ h → ∀ x, h x < 0 →
      ∃ t ≤ 0, φ t x ∉ K ∧ h' (φ t x) < 0)
    (hpos : ∀ K, IsCompact K → K ⊆ IsFlowCut.crossed φ h → ∀ x, 0 < h x →
      ∃ t, 0 ≤ t ∧ φ t x ∉ K ∧ 0 < h' (φ t x)) :
    ∃ (ψ : ℝ → M → M) (Y : M → EuclideanSpace ℝ (Fin 4)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) ∧
      IsFlowOf ψ Y ∧ IsFlowMap (ψ 1) ∧ (∀ x, h' (ψ 1 x) = 0 ↔ h x = 0) ∧
      (∀ x, h' (ψ 1 x) < 0 ↔ h x < 0) ∧ ∀ x, h x = 0 → ψ 1 x = crossPoint φ h' x :=
  let ⟨ψ, Y, hY, hψ, hm, h₁, h₂, h₃, _⟩ := exists_flow_crossPoint_of_crossed_within hX hφ hh hh'
    hL hD hneg hpos isOpen_univ fun _ _ _ _ => mem_univ _
  ⟨ψ, Y, hY, hψ, hm, h₁, h₂, h₃⟩

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- A flow map carrying a level to a second one along the orbits, and the lower side to the lower
side, is an ambient move of a node to the node carried to the second cut. -/
theorem Node.isAmbient_recut_of_map {N : Node M} {ψ : M → M} (hψ : IsFlowMap ψ)
    (hs : Surjective ψ) (hlevel : ∀ x, h (ψ x) = 0 ↔ N.cut x = 0)
    (hlow : ∀ x, h (ψ x) < 0 ↔ N.cut x < 0) (htube : ∀ x, N.cut x = 0 → ψ x = crossPoint φ h x)
    (hT : IsTubeSystem N.level N.tube) : N.IsAmbient (N.recut φ h) := by
  refine ⟨ψ, Equiv.refl _, hψ, ?_, ?_, fun i p => (htube _ (hT.mem i p)).symm⟩ <;>
    ext y <;> refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hlow x).2 hx
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, (hlow x).1 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hlevel x).2 hx
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, (hlevel x).1 hy, rfl⟩

variable [CompactSpace M]

/-- Two cuts of a pseudo-gradient which divide the zeros in the same way differ by a flow which
carries each point of the first level to the crossing of its orbit with the second. -/
theorem exists_flow_crossPoint (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hz : ∀ p, X p = 0 → (h' p < 0 ↔ h p < 0)) :
    ∃ (ψ : ℝ → M → M) (Y : M → EuclideanSpace ℝ (Fin 4)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) ∧
      IsFlowOf ψ Y ∧ (∀ x, h' (ψ 1 x) = 0 ↔ h x = 0) ∧ (∀ x, h' (ψ 1 x) < 0 ↔ h x < 0) ∧
      ∀ x, h x = 0 → ψ 1 x = crossPoint φ h' x := by
  have hlim := fun x => exists_limits hf hX hφ x
  have hsign : ∀ {g : M → ℝ}, IsFlowCut X g → ∀ {p}, X p = 0 → ¬g p < 0 → 0 < g p :=
    fun hg p hp h0 => (hg.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left h0
  have hout : ∀ K : Set M, K ⊆ IsFlowCut.crossed φ h → ∀ p, X p = 0 → p ∉ K :=
    fun K hKD p hp hpK => by
      obtain ⟨t, ht⟩ := hKD hpK
      rw [hφ.eq_self_of_field_eq_zero hX.contMDiff_field hp] at ht
      exact hh.ne_zero_of_field_eq_zero hp ht
  suffices H : _ ∧ _ ∧ _ by
    obtain ⟨ψ, Y, hY, hψ, -, hψ'⟩ := exists_flow_crossPoint_of_crossed hX.contMDiff_field hφ hh hh'
      (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact H.1 H.2.1 H.2.2
    exact ⟨ψ, Y, hY, hψ, hψ'⟩
  refine ⟨fun x => ?_, fun K hK hKD x hx => ?_, fun K hK hKD x hx => ?_⟩
  · obtain ⟨⟨a, ha, hta⟩, b, hb, htb⟩ := hlim x
    rw [hh.mem_crossed_iff hφ ha hb hta htb, hh'.mem_crossed_iff hφ ha hb hta htb, hz a ha]
    exact and_congr_right fun _ =>
      ⟨fun h0 => hsign hh' hb fun h1 => h0.not_gt ((hz b hb).1 h1),
        fun h0 => hsign hh hb fun h1 => h0.not_gt ((hz b hb).2 h1)⟩
  · obtain ⟨a, ha, hta⟩ := (hlim x).1
    have hneg : h a < 0 := not_le.1 fun hge => by
      obtain ⟨s, hs, hs0⟩ := ((((hh.contMDiff.continuous.tendsto a).comp hta).eventually
        (eventually_gt_nhds (hge.lt_of_ne' (hh.ne_zero_of_field_eq_zero ha)))).and
          (eventually_lt_atBot 0)).exists
      have := hh.pos_of_lt hφ (le_of_lt hs) hs0
      rw [hφ.map_zero] at this
      exact this.not_gt hx
    exact (((eventually_le_atBot 0).and ((hta.eventually (hK.isClosed.isOpen_compl.mem_nhds
      (hout K hKD a ha))).and (((hh'.contMDiff.continuous.tendsto a).comp hta).eventually
        (eventually_lt_nhds ((hz a ha).2 hneg)))))).exists
  · obtain ⟨b, hb, htb⟩ := (hlim x).2
    have hpos : 0 < h b := not_le.1 fun hle => by
      obtain ⟨s, hs, hs0⟩ := ((((hh.contMDiff.continuous.tendsto b).comp htb).eventually
        (eventually_lt_nhds (hle.lt_of_ne (hh.ne_zero_of_field_eq_zero hb)))).and
          (eventually_gt_atTop 0)).exists
      have := hh.pos_of_lt hφ (s := 0) (by rw [hφ.map_zero]; exact hx.le) hs0
      simp only [comp_apply] at hs
      exact this.not_gt hs
    exact (((eventually_ge_atTop 0).and ((htb.eventually (hK.isClosed.isOpen_compl.mem_nhds
      (hout K hKD b hb))).and (((hh'.contMDiff.continuous.tendsto b).comp htb).eventually
        (eventually_gt_nhds (hsign hh' hb fun h1 => hpos.not_gt ((hz b hb).1 h1))))))).exists

variable {N : Node M}

/-- Carrying a node to another cut which divides the zeros in the same way is done by a flow. -/
theorem Node.isAmbient_recut (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hN : IsFieldNode X φ N) (hh : IsFlowCut X h)
    (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0)) : N.IsAmbient (N.recut φ h) := by
  obtain ⟨ψ, Y, hY, hψ, hlevel, hlow, htube⟩ :=
    exists_flow_crossPoint hX hf hN.isFlow hN.isFlowCut hh hz
  exact Node.isAmbient_recut_of_map (IsFlowMap.step .id hψ)
    (fun y => ⟨ψ (-1) y, hψ.apply_neg _ _⟩) hlevel hlow htube hN.isTubeSystem

/-- Carrying a node to another cut which divides the zeros in the same way is a move. -/
theorem Node.isMove_recut (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hN : IsFieldNode X φ N) (hh : IsFlowCut X h)
    (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0)) : N.IsMove (N.recut φ h) :=
  ⟨hN.isRegular, (hN.recut hf hX hh hz).isRegular, .inl (Node.isAmbient_recut hX hf hN hh hz)⟩

end HandleCalculus.Cerf

end
