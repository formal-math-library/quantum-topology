/-
Two cuts of one field moved into each other off a set between which they agree.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff

/-!
# Moving a cut off a set on both sides of it

Two cuts of a field which divide its zeros in the same way, have the same signs on a closed set and
agree near its points on their levels are moved into each other by flows of fields which vanish
near that set: only the orbit segments between the two levels are moved.

## Main results

* `FurtherTheory.FloerNaturality.isFlowMovableOff_of_forall`: the two cuts.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A continuous function without zero on a preconnected set has at `0` the sign of its limit
along a filter containing the set. -/
private theorem neg_iff_of_tendsto {g : ℝ → ℝ} (hg : Continuous g) {J : Set ℝ}
    (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∈ J) (hne : ∀ t ∈ J, g t ≠ 0) {l : Filter ℝ} [l.NeBot]
    (hJl : J ∈ l) {v : ℝ} (hv : v ≠ 0) (hlim : Tendsto g l (𝓝 v)) : g 0 < 0 ↔ v < 0 := by
  refine ⟨fun hg0 => hv.lt_or_gt.resolve_right fun hpos => ?_, fun hneg => ?_⟩
  · obtain ⟨t, htJ, ht⟩ := (Eventually.and (show ∀ᶠ t in l, t ∈ J from hJl)
      (hlim.eventually (eventually_gt_nhds hpos))).exists
    obtain ⟨u, hu, hgu⟩ := hJ.intermediate_value h0 htJ hg.continuousOn ⟨hg0.le, ht.le⟩
    exact hne u hu hgu
  · obtain ⟨t, htJ, ht⟩ := (Eventually.and (show ∀ᶠ t in l, t ∈ J from hJl)
      (hlim.eventually (eventually_lt_nhds hneg))).exists
    by_contra! hg0
    obtain ⟨u, hu, hgu⟩ := hJ.intermediate_value htJ h0 hg.continuousOn ⟨ht.le, hg0⟩
    exact hne u hu hgu

variable [T2Space M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
  {h h' : M → ℝ} {C : Set M}

/-- Two cuts of a field with converging orbits which divide its zeros in the same way are moved
into each other off a closed set on which they have the same signs and near whose points on the
levels they agree. -/
theorem isFlowMovableOff_of_forall
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X)
    (hbot : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a))
    (htop : ∀ x, ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b))
    (hh : IsFlowCut X h) (hh' : IsFlowCut X h') (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0))
    (hC : IsClosed C) (hCh : ∀ x ∈ C, h x < 0 ∧ h' x < 0 ∨ 0 < h x ∧ 0 < h' x ∨
      h x = 0 ∧ h' =ᶠ[𝓝 x] h) :
    IsFlowMovableOff n C {x | h x < 0} {x | h' x < 0} := by
  set D := IsFlowCut.crossed φ h
  have hD : IsFlowCut.crossed φ h' = D := by
    ext x
    obtain ⟨a, ha, hta⟩ := hbot x
    obtain ⟨b, hb, htb⟩ := htop x
    have hpos : ∀ {k : M → ℝ}, IsFlowCut X k → (0 < k b ↔ ¬k b < 0) := fun hk =>
      ⟨fun h0 => h0.asymm,
        fun h0 => lt_of_le_of_ne (not_lt.1 h0) (hk.ne_zero_of_field_eq_zero hb).symm⟩
    rw [hh'.mem_crossed_iff hφ ha hb hta htb, hh.mem_crossed_iff hφ ha hb hta htb, hz a ha,
      hpos hh, hpos hh', hz b hb]
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  set T : M → ℝ := fun x => IsFlowCut.crossTime φ h x - IsFlowCut.crossTime φ h' x
  have hTs : ∀ x ∈ D, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ T x := fun x hx =>
    (hh.contMDiffAt_crossTime hφ hx).2.sub (hh'.contMDiffAt_crossTime hφ (hD.symm ▸ hx)).2
  have hTinv : ∀ x ∈ D, ∀ s, T (φ s x) = T x := fun x hx s => by
    simp only [T, (hh.crossTime_flow hφ hx s).2, (hh'.crossTime_flow hφ (hD.symm ▸ hx) s).2]
    ring
  have hZD : ∀ x, h x = 0 → x ∈ D := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  have hreach : ∀ x, h x = 0 → h' (φ (T x) x) = 0 := fun x hx => by
    have h0 : IsFlowCut.crossTime φ h x = 0 :=
      hh.crossTime_eq hφ (by simpa [hφ.map_zero] using hx)
    simpa [T, h0] using
      IsFlowCut.apply_crossTime (φ := φ) (h := h') (x := x) (hD.symm ▸ hZD x hx)
  -- the segments between the levels miss the set where these differ
  set G : Set M := {x | ∀ᶠ y in 𝓝 x, T y = 0}
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds
  set S : Set M := (fun q : ℝ × M => φ (q.1 * T q.2) q.2) '' (Icc 0 1 ×ˢ {x | h x = 0}) \ G
  have hS : IsCompact S := ((isCompact_Icc.prod (isClosed_eq hh.contMDiff.continuous
    continuous_const).isCompact).image_of_continuousOn <| hφ.continuous.comp_continuousOn
      ((continuousOn_fst.mul (ContinuousOn.comp
        (fun x hx => (hTs x (hZD x hx)).continuousAt.continuousWithinAt)
        continuousOn_snd fun q hq => hq.2)).prodMk continuousOn_snd)).diff hG
  have hSO : S ⊆ D ∩ Cᶜ := by
    rintro _ ⟨⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩, hSG⟩
    have hxD := hh.crossTime_flow hφ (hZD x hx) (u * T x)
    refine ⟨hxD.1, fun hmem => ?_⟩
    have hx0 : h x = 0 := hx
    -- the sign of a cut at a point after or before another one of its level
    have key : ∀ {k : M → ℝ}, IsFlowCut X k → ∀ {r s : ℝ}, k (φ r x) = 0 →
        (r ≤ s → 0 ≤ k (φ s x)) ∧ (s ≤ r → k (φ s x) ≤ 0) := fun {k} hk {r s} hr => by
      refine ⟨fun hrs => ?_, fun hsr => ?_⟩
      · rcases hrs.eq_or_lt with rfl | hlt
        · exact hr.ge
        · exact (hk.pos_of_lt hφ hr.ge hlt).le
      · rcases hsr.eq_or_lt with rfl | hlt
        · exact hr.le
        · by_contra! hpos
          exact (hk.pos_of_lt hφ hpos.le hlt).ne' hr
    have k₁ := key hh (r := 0) (s := u * T x) (by rw [hφ.map_zero]; exact hx0)
    have k₂ := key hh' (r := T x) (s := u * T x) (hreach x hx0)
    rcases hCh _ hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases le_total 0 (T x) with h0 | h0
      · exact h1.not_ge (k₁.1 (mul_nonneg hu.1 h0))
      · exact h2.not_ge (k₂.1 (by nlinarith [hu.2]))
    · rcases le_total 0 (T x) with h0 | h0
      · exact h2.not_ge (k₂.2 (by nlinarith [hu.2]))
      · exact h1.not_ge (k₁.2 (mul_nonpos_of_nonneg_of_nonpos hu.1 h0))
    · change h (φ (u * T x) x) = 0 at h1
      change h' =ᶠ[𝓝 (φ (u * T x) x)] h at h2
      set z := φ (u * T x) x
      have hc : ContinuousAt (fun y => φ (-IsFlowCut.crossTime φ h y) y) z :=
        hφ.continuous.continuousAt.comp
          ((hh.contMDiffAt_crossTime hφ hxD.1).2.continuousAt.neg.prodMk continuousAt_id)
      have hz0 : φ (-IsFlowCut.crossTime φ h z) z = z := by
        rw [hh.crossTime_eq hφ (x := z) (t := 0) (by simpa [hφ.map_zero] using h1), neg_zero,
          hφ.map_zero]
      refine hSG ?_
      show ∀ᶠ y in 𝓝 z, T y = 0
      rw [← hz0] at h2
      filter_upwards [hDo.mem_nhds hxD.1, hc.eventually h2] with y hy hy'
      rw [IsFlowCut.apply_crossTime hy] at hy'
      exact sub_eq_zero.2 (hh'.crossTime_eq hφ hy').symm
  obtain ⟨K, hK, hSK, hKO⟩ := exists_compact_between hS (hDo.inter hC.isOpen_compl) hSO
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (isOpen_interior (s := K)).isClosed_compl hS.isClosed
      (disjoint_left.2 fun y hy hyS => hy (hSK hyS)) (n := (⊤ : ℕ∞))
  let k : M → ℝ := fun x => ρ x * T x
  have hρK : tsupport (ρ : M → ℝ) ⊆ K := closure_minimal (fun y (hy : ρ y ≠ 0) => by_contra
    fun hyK => hy (eventually_nhdsSet_iff_forall.1 hρ0 y
      fun hyi => hyK (interior_subset hyi)).self_of_nhds) hK.isClosed
  have hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun y hy =>
    ρ.contMDiff.contMDiffAt.mul (hTs y (hKO (hρK (tsupport_mul_subset_left hy))).1)
  let Y : M → EuclideanSpace ℝ (Fin n) := fun x => k x • X x
  have hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M) :=
    hk.smul_section hX
  have hYC : ∀ x ∈ C, Y =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hxK => (hKO hxK).2 hx] with y hy
    simp [Y, k, image_eq_zero_of_notMem_tsupport fun h' => hy (hρK h')]
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY
  have hmove : ∀ x, h x = 0 → ψ 1 x = φ (T x) x := by
    intro x hx
    by_cases hT0 : T x = 0
    · rw [hT0, hφ.map_zero, hψ.eq_self_of_field_eq_zero hY (by simp [Y, k, hT0])]
    have hφT : IsFlowOf (fun u => φ (u * T x)) fun y => T x • X y :=
      ⟨hφ.contMDiff.comp (((contDiff_id.mul contDiff_const).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd),
        fun y => by simp [hφ.map_zero], fun s t y => by simp [add_mul, hφ.map_add],
        fun y => ((hφ.isIntegralCurve y).comp_mul (T x))⟩
    have hc : Continuous fun u => φ (u * T x) x :=
      hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have hO : IsOpen ((fun u => φ (u * T x) x) ⁻¹' interior {y | ρ y = 1}) :=
      isOpen_interior.preimage hc
    have hI : ∀ u ∈ Icc (0 : ℝ) 1,
        u ∈ (fun u => φ (u * T x) x) ⁻¹' interior {y | ρ y = 1} := fun u hu =>
      mem_interior_iff_mem_nhds.2
        (eventually_nhdsSet_iff_forall.1 hρ1 _ ⟨⟨(u, x), ⟨hu, hx⟩, rfl⟩, fun hm => hT0 (by
          have := hm.self_of_nhds
          rwa [hTinv x (hZD x hx)] at this)⟩)
    obtain ⟨a, ha, hao⟩ := Metric.isOpen_iff.1 hO 0 (hI 0 (left_mem_Icc.2 zero_le_one))
    obtain ⟨b, hb, hbo⟩ := Metric.isOpen_iff.1 hO 1 (hI 1 (right_mem_Icc.2 zero_le_one))
    refine (hφT.eqOn_of_forall_eq hψ hY (x := x) (a := -a) (b := 1 + b)
      ⟨by linarith, by linarith⟩ (fun u hu => ?_) (show (1 : ℝ) ∈ _ from
        ⟨by linarith, by linarith⟩)).trans (by simp)
    have hmem : u ∈ (fun u => φ (u * T x) x) ⁻¹' interior {y | ρ y = 1} := by
      rcases lt_or_ge u 0 with h0 | h0
      · exact hao (by simp [abs_lt]; constructor <;> linarith [hu.1])
      rcases le_or_gt u 1 with h1 | h1
      · exact hI u ⟨h0, h1⟩
      · exact hbo (by simp [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
    have h1 : φ (u * T x) x ∈ {y | ρ y = 1} := interior_subset hmem
    simp [Y, k, show ρ (φ (u * T x) x) = 1 from h1, hTinv x (hZD x hx)]
  have hiff : ∀ x, h' (ψ 1 x) = 0 ↔ h x = 0 := by
    intro x
    refine ⟨fun h'x => ?_, fun hx => by rw [hmove x hx]; exact hreach x hx⟩
    have hy : ψ 1 x ∈ D := hD ▸ ⟨0, by rwa [hφ.map_zero]⟩
    set y := φ (-IsFlowCut.crossTime φ h (ψ 1 x)) (ψ 1 x)
    have hy0 : h y = 0 := IsFlowCut.apply_crossTime hy
    have e : ψ 1 y = ψ 1 x := by
      rw [hmove y hy0, hTinv _ hy]
      simp only [y, T, hh'.crossTime_eq hφ (x := ψ 1 x) (t := 0)
        (by simpa [hφ.map_zero] using h'x), sub_zero, hφ.apply_neg]
    have e' := congrArg (ψ (-1)) e
    rw [hψ.neg_apply, hψ.neg_apply] at e'
    exact e' ▸ hy0
  have hsign : ∀ x, h' (ψ 1 x) < 0 ↔ h x < 0 := by
    intro x
    have hco : ∀ {u : M → ℝ}, Continuous u → Continuous fun t => u (φ t x) := fun hu =>
      hu.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
    have hcψ : Continuous fun y => h' (ψ 1 y) := hh'.contMDiff.continuous.comp
      (hψ.continuous.comp (continuous_const.prodMk continuous_id))
    have main : ∀ (J : Set ℝ), IsPreconnected J → (0 : ℝ) ∈ J → (∀ t ∈ J, h (φ t x) ≠ 0) →
        ∀ (l : Filter ℝ) [l.NeBot], J ∈ l → ∀ p, X p = 0 →
          Tendsto (fun t => φ t x) l (𝓝 p) → (h' (ψ 1 x) < 0 ↔ h x < 0) := by
      intro J hJ h0 hne l _ hJl p hp htp
      have hl : Tendsto (fun t => h' (ψ 1 (φ t x))) l (𝓝 (h' p)) := by
        have := (hcψ.tendsto p).comp htp
        rwa [hψ.eq_self_of_field_eq_zero hY (show Y p = 0 by simp [Y, hp]) 1] at this
      have k1 := neg_iff_of_tendsto (hco hcψ) hJ h0 (fun t ht h1 => hne t ht ((hiff _).1 h1))
        hJl (hh'.ne_zero_of_field_eq_zero hp) hl
      have k2 := neg_iff_of_tendsto (hco hh.contMDiff.continuous) hJ h0 hne hJl
        (hh.ne_zero_of_field_eq_zero hp) ((hh.contMDiff.continuous.tendsto p).comp htp)
      simp only [hφ.map_zero] at k1 k2
      rw [k1, k2, hz p hp]
    rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
    · obtain ⟨a, ha, hta⟩ := hbot x
      refine main (Iic 0) isPreconnected_Iic self_mem_Iic (fun t ht h0 => ?_) atBot
        (Iic_mem_atBot 0) a ha hta
      rcases (mem_Iic.1 ht).eq_or_lt with rfl | ht'
      · rw [hφ.map_zero] at h0; linarith
      · have := hh.pos_of_lt hφ h0.ge ht'
        rw [hφ.map_zero] at this; linarith
    · simp [(hiff x).2 heq, heq]
    · obtain ⟨b, hb, htb⟩ := htop x
      refine main (Ici 0) isPreconnected_Ici self_mem_Ici (fun t ht h0 => ?_) atTop
        (Ici_mem_atTop 0) b hb htb
      rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht'
      · rw [hφ.map_zero] at h0; linarith
      · linarith [hh.pos_of_lt hφ (s := 0) (t := t) (x := x)
          (by rw [hφ.map_zero]; exact hgt.le) ht']
  refine .single ⟨ψ, Y, hY, hψ, hYC, ?_⟩
  ext y
  refine ⟨?_, fun hy => ⟨ψ (-1) y, ?_, hψ.apply_neg _ _⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hsign x).2 hx
  · refine (hsign _).1 ?_
    rw [hψ.apply_neg]
    exact hy

end FurtherTheory.FloerNaturality

end
