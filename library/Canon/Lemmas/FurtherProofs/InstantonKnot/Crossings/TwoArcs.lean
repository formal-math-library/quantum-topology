/-
An embedded closed curve through two arcs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.KeptArc

/-!
# Embedded closed curves through two arcs

Two embedded arcs in a three-manifold whose points off the middle lie in a path-connected open set
are parts of one embedded closed curve, which otherwise lies in that set.

## Main results

* `FurtherProofs.InstantonKnot.exists_isCoreSystem_of_arcs`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem exp_half_turn : Circle.exp (2 * Real.pi * (1 / 2)) = -1 := by
  rw [mul_one_div, mul_div_cancel_left₀ _ two_ne_zero]
  exact Circle.ext (by simp)

/-- Two curves are joined by a path to one curve. -/
private theorem exists_join {X : Type*} [TopologicalSpace X] {V : Set X} (hV : IsPathConnected V)
    {f g : ℝ → X} (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (hab : a < b) (ha : f a ∈ V)
    (hb : g b ∈ V) :
    ∃ k : ℝ → X, Continuous k ∧ (∀ s ≤ a, k s = f s) ∧ (∀ s, b ≤ s → k s = g s) ∧
      ∀ s ∈ Icc a b, k s ∈ V := by
  let ζ := (hV.joinedIn _ ha _ hb).somePath
  have h0 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hζ (s : ℝ) : ζ.extend s ∈ V := by
    obtain ⟨t, ht⟩ := ζ.extend_range ▸ mem_range_self s
    exact ht ▸ (hV.joinedIn _ ha _ hb).somePath_mem t
  refine ⟨fun s => if s ≤ a then f s else if s ≤ b then ζ.extend ((s - a) / (b - a)) else g s,
    hf.if_le ((ζ.continuous_extend.comp (by fun_prop)).if_le hg continuous_id continuous_const
      fun s hs => ?_) continuous_id continuous_const fun s hs => ?_, fun s hs => if_pos hs,
    fun s hs => ?_, fun s hs => ?_⟩
  · rw [hs, comp_apply, div_self h0, ζ.extend_one]
  · rw [hs, if_pos hab.le, sub_self, zero_div, ζ.extend_zero]
  · rcases hs.eq_or_lt with rfl | h
    · simp [hab.not_ge, h0]
    · simp [(hab.trans h).not_ge, h.not_ge]
  · rcases hs.1.eq_or_lt with rfl | h
    · simpa using ha
    · simpa [h.not_ge, hs.2] using hζ _

/-- Two arcs whose points off the middle lie in a path-connected set are parts of a loop that
otherwise lies there. -/
private theorem exists_loop_of_arcs {X : Type*} [TopologicalSpace X] {V : Set X}
    (hV : IsPathConnected V) {α β : ℝ → X} (hα : ∀ᶠ s in 𝓝 0, ContinuousAt α s)
    (hβ : ∀ᶠ s in 𝓝 0, ContinuousAt β s) (hαV : ∀ᶠ s in 𝓝[≠] 0, α s ∈ V)
    (hβV : ∀ᶠ s in 𝓝[≠] 0, β s ∈ V) :
    ∃ d : C(Circle, X), (∀ᶠ s in 𝓝 0, d (Circle.exp (2 * Real.pi * s)) = α s) ∧
      (∀ᶠ s in 𝓝 0, d (Circle.exp (2 * Real.pi * (s + 1 / 2))) = β s) ∧
      ∀ z, z ≠ 1 → z ≠ -1 → d z ∈ V := by
  rw [eventually_nhdsWithin_iff] at hαV hβV
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ((hα.and hβ).and (hαV.and hβV))
  obtain ⟨ρ, hρ, hρε⟩ := exists_between (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨hρε, hρ4⟩ := lt_min_iff.1 hρε
  have h' (s : ℝ) (hs : s ∈ Icc (-ρ) ρ) := @h s (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hs).trans_lt hρε)
  have hρ0 : -ρ ≤ ρ := by linarith
  let a : ℝ → X := IccExtend hρ0 (domRestrict (Icc (-ρ) ρ) α)
  let b : ℝ → X := IccExtend hρ0 (domRestrict (Icc (-ρ) ρ) β)
  have ha : Continuous a := Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.1
    fun s hs => (h' s hs).1.1.continuousWithinAt)
  have hb : Continuous b := Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.1
    fun s hs => (h' s hs).1.2.continuousWithinAt)
  have haα {s : ℝ} (hs : s ∈ Icc (-ρ) ρ) : a s = α s := IccExtend_of_mem hρ0 _ hs
  have hbβ {s : ℝ} (hs : s ∈ Icc (-ρ) ρ) : b s = β s := IccExtend_of_mem hρ0 _ hs
  have haV {s : ℝ} (hs : s ∈ Icc (-ρ) ρ) (h0 : s ≠ 0) : a s ∈ V := haα hs ▸ (h' s hs).2.1 h0
  have hbV {s : ℝ} (hs : s ∈ Icc (-ρ) ρ) (h0 : s ≠ 0) : b s ∈ V := hbβ hs ▸ (h' s hs).2.2 h0
  have hm : ρ ∈ Icc (-ρ) ρ := ⟨hρ0, le_rfl⟩
  have hm' : -ρ ∈ Icc (-ρ) ρ := ⟨le_rfl, hρ0⟩
  obtain ⟨f, hf, hfa, hfb, hfV⟩ := exists_join hV ha (hb.comp (continuous_sub_right (1 / 2)))
    (a := ρ) (b := 1 / 2 - ρ) (by linarith) (haV hm hρ.ne') (by
      simpa using hbV hm' (neg_ne_zero.2 hρ.ne'))
  obtain ⟨k, hk, hkf, hka, hkV⟩ := exists_join hV hf (ha.comp (continuous_sub_right 1))
    (a := 1 / 2 + ρ) (b := 1 - ρ) (by linarith) (by
      rw [hfb _ (by linarith)]
      simpa using hbV hm hρ.ne') (by simpa using haV hm' (neg_ne_zero.2 hρ.ne'))
  have hk0 (s : ℝ) (hs : s ≤ ρ) : k s = a s := (hkf s (by linarith)).trans (hfa s hs)
  obtain ⟨d, hd⟩ := Skein.Homotopy.exists_loop_of_periodic (k := fun s => k (Int.fract s))
    (hk.continuousOn.comp_fract'' (by
      rw [hk0 0 hρ.le, hka 1 (by linarith), comp_apply, sub_self])) fun t => by
    rw [Int.fract_add_one]
  have hI : Ioo (-ρ) ρ ∈ 𝓝 0 := Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ
  refine ⟨d, eventually_of_mem hI fun s hs => ?_, eventually_of_mem hI fun s hs => ?_,
    fun z h1 h2 => ?_⟩
  · rw [hd, ← haα ⟨hs.1.le, hs.2.le⟩]
    rcases le_or_gt 0 s with h | h
    · rw [Int.fract_eq_self.2 ⟨h, by linarith [hs.2]⟩, hk0 s hs.2.le]
    · rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [hs.1], by linarith⟩,
        hka _ (by linarith [hs.1]), comp_apply, add_sub_cancel_right]
  · rw [hd, ← hbβ ⟨hs.1.le, hs.2.le⟩, Int.fract_eq_self.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      hkf _ (by linarith [hs.2]), hfb _ (by linarith [hs.1]), comp_apply, add_sub_cancel_right]
  · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) 1, Circle.exp (2 * Real.pi * s) = z := by
      obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
      exact ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
        simpa using (Skein.Homotopy.exp_two_pi_mul_add_intCast (Int.fract t) ⌊t⌋).symm⟩
    have h0 : s ≠ 0 := fun h => h1 (by simp [h])
    have h0' : s - 1 / 2 ≠ 0 := fun h => h2 (sub_eq_zero.1 h ▸ exp_half_turn)
    rw [hd, Int.fract_eq_self.2 hs]
    rcases le_total s ρ with h | h
    · exact hk0 s h ▸ haV ⟨by linarith [hs.1], h⟩ h0
    rcases le_total s (1 / 2 + ρ) with h' | h'
    · rw [hkf s h']
      rcases le_total s (1 / 2 - ρ) with h3 | h3
      · exact hfV s ⟨h, h3⟩
      · exact hfb s h3 ▸ hbV ⟨by linarith, by linarith⟩ h0'
    rcases le_total s (1 - ρ) with h3 | h3
    · exact hkV s ⟨h', h3⟩
    · exact hka s h3 ▸ haV ⟨by linarith, by linarith [hs.2]⟩ (by linarith [hs.2])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An immersed curve is injective near each of its points. -/
private theorem exists_mem_nhds_injOn {c : ℝ → M} {s : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c s) (hc' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s ≠ 0) :
    ∃ T ∈ 𝓝 s, InjOn c T := by
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := extChartAt (𝓡 3) (c s) ∘ c
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s
  have hu : ContDiffAt ℝ ∞ u s := contMDiffAt_iff_contDiffAt.1 (contMDiffAt_extChartAt.comp s hc)
  have hL : HasFDerivAt u L s := hasFDerivWithinAt_univ.1 <| by
    rw [← range_id]
    exact (hc.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hv : innerSL ℝ (L 1) (L 1) ≠ 0 := by
    rw [innerSL_apply_apply]
    exact inner_self_ne_zero.2 fun h => hc' (ContinuousLinearMap.ext_ring h)
  refine ⟨_, (((innerSL ℝ (L 1)).hasStrictFDerivAt.comp s
    (hu.hasStrictFDerivAt' hL (by simp))).hasStrictDerivAt.hasStrictFDerivAt_equiv
      hv).eventually_left_inverse, fun x hx y hy h => ?_⟩
  have h2 : u x = u y := congrArg (extChartAt (𝓡 3) (c s)) h
  simp only [mem_ofPred_eq, h2] at hx
  exact hx.symm.trans hy

/-- A loop is an embedded arc near a parameter where it is smooth and immersed. -/
private theorem exists_isOpen_injOn (d : C(Circle, M)) {a : ℝ}
    (hd : ∀ᶠ s in 𝓝 a, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => d (Circle.exp (2 * Real.pi * t))) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => d (Circle.exp (2 * Real.pi * t))) s ≠ 0) {A : Set M}
    (hA : A ∈ 𝓝 (d (Circle.exp (2 * Real.pi * a)))) :
    ∃ U : Set Circle, IsOpen U ∧ Circle.exp (2 * Real.pi * a) ∈ U ∧ InjOn d U ∧ MapsTo d U A ∧
      ∀ z ∈ U, ∃ t, Circle.exp (2 * Real.pi * t) = z ∧
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => d (Circle.exp (2 * Real.pi * s))) t ∧
        Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => d (Circle.exp (2 * Real.pi * s))) t) := by
  obtain ⟨T, hT, hTi⟩ := exists_mem_nhds_injOn hd.self_of_nhds.1 hd.self_of_nhds.2
  have hc : ContinuousAt (fun t => d (Circle.exp (2 * Real.pi * t))) a := by fun_prop
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hT (hc hA)) hd)
  refine ⟨(fun s : ℝ => Circle.exp (2 * Real.pi * s)) '' W,
    isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap _ hWo, ⟨a, haW, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
    rw [hTi (hW hs).1.1 (hW ht).1.1 h]
  · rintro _ ⟨s, hs, rfl⟩
    exact (hW hs).1.2
  · rintro _ ⟨s, hs, rfl⟩
    have h1 (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hL : L ≠ 0) : Injective L :=
      (injective_iff_map_eq_zero L).2 fun x hx => (smul_eq_zero.1 (by
        rw [← L.map_smul, smul_eq_mul, mul_one, hx] : x • L 1 = 0)).resolve_right fun h =>
          hL (ContinuousLinearMap.ext_ring h)
    exact ⟨s, rfl, (hW hs).2.1, h1 _ (hW hs).2.2⟩

/-- A curve that is moved along the line stays smooth and immersed. -/
private theorem contMDiffAt_comp_sub {β : ℝ → M} {a s : ℝ}
    (h : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ β (s - a) ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β (s - a) ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => β (t - a)) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => β (t - a)) s ≠ 0 := by
  have h1 : HasFDerivAt (fun t : ℝ => t - a) (.id ℝ ℝ) s := (hasFDerivAt_id _).sub_const _
  have h2 := mfderiv_comp s (h.1.mdifferentiableAt (by simp)) h1.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h1.fderiv] at h2
  exact ⟨h.1.comp s (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt, fun h3 =>
    h.2 (h2.symm.trans h3)⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- **Two arcs are parts of an embedded closed curve.** Two immersed arcs whose points off the
middle lie in a path-connected open set `V` are run through by one embedded closed curve, at `1` and
at `-1`, that otherwise lies in `V`. -/
theorem exists_isCoreSystem_of_arcs {V : Set M} (hV : IsOpen V) (hVc : IsPathConnected V)
    {α β : ℝ → M}
    (hα : ∀ᶠ s in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ α s ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α s ≠ 0)
    (hβ : ∀ᶠ s in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ β s ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β s ≠ 0)
    (hαV : ∀ᶠ s in 𝓝[≠] 0, α s ∈ V) (hβV : ∀ᶠ s in 𝓝[≠] 0, β s ∈ V) (hne : α 0 ≠ β 0) :
    ∃ κ : C(Circle, M),
      Skein.Fibred.IsCoreSystem (𝓡 3)
        (fun (_ : Fin 1) t => κ (Circle.exp (2 * Real.pi * t))) ∧
      (∀ᶠ s in 𝓝 0, κ (Circle.exp (2 * Real.pi * s)) = α s) ∧
      (∀ᶠ s in 𝓝 0, κ (Circle.exp (2 * Real.pi * (s + 1 / 2))) = β s) ∧
      ∀ z, z ≠ 1 → z ≠ -1 → κ z ∈ V := by
  obtain ⟨d, hdα, hdβ, hdV⟩ := exists_loop_of_arcs hVc (hα.mono fun s h => h.1.continuousAt)
    (hβ.mono fun s h => h.1.continuousAt) hαV hβV
  have h2 : Tendsto (fun s : ℝ => s - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) := by
    simpa using (continuous_sub_right (1 / 2 : ℝ)).tendsto (1 / 2)
  obtain ⟨A, B, hA, hB, hαA, hβB, hAB⟩ := t2_separation hne
  obtain ⟨U₁, hU₁, h1U, hi₁, hm₁, hs₁⟩ := exists_isOpen_injOn d (a := 0) (A := A) (by
    filter_upwards [hα, hdα.eventually_nhds] with s h1 h2
    rw [EventuallyEq.mfderiv_eq h2]
    exact ⟨h1.1.congr_of_eventuallyEq h2, h1.2⟩)
    (hA.mem_nhds (hdα.self_of_nhds ▸ hαA))
  obtain ⟨U₂, hU₂, h2U, hi₂, hm₂, hs₂⟩ := exists_isOpen_injOn d (a := 1 / 2) (A := B) (by
    filter_upwards [h2.eventually hβ, (h2.eventually hdβ).eventually_nhds] with s h1 h2
    simp only [sub_add_cancel] at h2
    rw [EventuallyEq.mfderiv_eq h2]
    exact ⟨(contMDiffAt_comp_sub h1).1.congr_of_eventuallyEq h2, (contMDiffAt_comp_sub h1).2⟩)
    (hB.mem_nhds (by
      have h3 := hdβ.self_of_nhds
      rw [zero_add] at h3
      rwa [h3]))
  have e1 : Circle.exp (2 * Real.pi * 0) = 1 := by simp
  rw [e1] at h1U
  rw [exp_half_turn] at h2U
  obtain ⟨u, hu, hu1, huU⟩ := normal_exists_closure_subset (toFinite {(1 : Circle), -1}).isClosed
    (hU₁.union hU₂) (by
      rintro _ (rfl | rfl)
      exacts [Or.inl h1U, Or.inr h2U])
  obtain ⟨κ, hκN, hκ, hκd, -⟩ := exists_isCoreSystem_eqOn d
    (ContinuousMap.isOpen_setOfPred_mapsTo hu.isClosed_compl.isCompact hV)
    (fun z hz => hdV z (fun h => hz (h ▸ hu1 (Or.inl rfl))) fun h => hz (h ▸ hu1 (Or.inr rfl)))
    (hU₁.union hU₂) isClosed_closure huU (n := 0) (fun j => j.elim0) (fun j => j.elim0)
    (fun z hz => hz.elim (hs₁ z) (hs₂ z)) (by
      rintro z (hz | hz) w (hw | hw) h
      · exact hi₁ hz hw h
      · exact (disjoint_left.1 hAB (hm₁ hz) (h ▸ hm₂ hw)).elim
      · exact (disjoint_left.1 hAB (hm₁ hw) (h ▸ hm₂ hz)).elim
      · exact hi₂ hz hw h) fun _ _ j => j.elim0
  refine ⟨κ, hκ, ?_, ?_, fun z h1 h2 => ?_⟩
  · have h3 : ∀ᶠ s : ℝ in 𝓝 0, Circle.exp (2 * Real.pi * s) ∈ u :=
      (Continuous.continuousAt (by fun_prop)).eventually (hu.mem_nhds (by
        rw [e1]
        exact hu1 (Or.inl rfl)))
    filter_upwards [hdα, h3] with s h4 h5
    rw [hκd (subset_closure h5), h4]
  · have h3 : ∀ᶠ s : ℝ in 𝓝 0, Circle.exp (2 * Real.pi * (s + 1 / 2)) ∈ u :=
      (Continuous.continuousAt (by fun_prop)).eventually (hu.mem_nhds (by
        rw [zero_add, exp_half_turn]
        exact hu1 (Or.inr rfl)))
    filter_upwards [hdβ, h3] with s h4 h5
    rw [hκd (subset_closure h5), h4]
  · by_cases h : z ∈ u
    · exact hκd (subset_closure h) ▸ hdV z h1 h2
    · exact hκN h

end FurtherProofs.InstantonKnot

end
