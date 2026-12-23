/-
Flows of a four-manifold following finitely many moving points for a short time.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.FamilyFlow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence

/-!
# Following moving points by flows

Finitely many points of a four-manifold that move smoothly near a time `t₀` are followed
for nearby times by a smooth family of diffeomorphisms, each a composite of time-one maps of
flows, which is the identity at `t₀`: near each point it is the composite of the flows of four
fields which are constant in a chart.

## Main results

* `HandleCalculus.Cerf.exists_translations`: small translations in a chart by flows;
* `HandleCalculus.Cerf.exists_family_follow_points`: finitely many moving points followed.
-/

noncomputable section

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The flow at a multiple of the time is the flow of the multiple of the field. -/
theorem isFlowOf_mul {φ : ℝ → M → M} {Y : M → EuclideanSpace ℝ (Fin 4)} (hφ : IsFlowOf φ Y)
    (s : ℝ) : IsFlowOf (fun t => φ (s * t)) fun x => s • Y x :=
  { contMDiff := hφ.contMDiff.comp (((contDiff_const.mul contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
    map_zero := fun x => by simp [hφ.map_zero]
    map_add := fun a b x => by rw [mul_add, hφ.map_add]
    isIntegralCurve := fun x => by
      have h := (hφ.isIntegralCurve x).comp_mul s
      simp only [comp_def, mul_comm _ s] at h
      exact h }

/-- A flow of a field with compact support is at any time a flow map. -/
theorem isFlowMap_time_of_eq_zero [T2Space M] {φ : ℝ → M → M} {Y : M → EuclideanSpace ℝ (Fin 4)}
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ Y) {K : Set M} (hK : IsCompact K) (hY0 : ∀ x ∉ K, Y x = 0) (s : ℝ) :
    IsFlowMap (φ s) := by
  have hf := isFlowOf_mul hφ s
  simpa using IsFlowMap.of_eq_zero hY.const_smul_section hf hK fun x hx => by
    show s • Y x = 0
    rw [hY0 x hx, smul_zero]

/-- A flow on a closed manifold is at any time a flow map. -/
theorem isFlowMap_time [CompactSpace M] {φ : ℝ → M → M} {Y : M → EuclideanSpace ℝ (Fin 4)}
    (hφ : IsFlowOf φ Y) (s : ℝ) : IsFlowMap (φ s) := by
  have hf := isFlowOf_mul hφ s
  simpa using IsFlowMap.step (M := M) .id hf

variable [T2Space M]

/-- About a point small translations in a chart are flows of fields vanishing off a given
neighbourhood, depending smoothly on the vector. -/
theorem exists_translations (a : M) {W : Set M} (hW : W ∈ 𝓝 a) :
    ∃ Φ : EuclideanSpace ℝ (Fin 4) → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod (𝓡 4)) (𝓡 4) ∞
        (fun p : EuclideanSpace ℝ (Fin 4) × M => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ v, ∀ x, x ∉ W → Φ v x = x) ∧ (∀ v, IsFlowMap (Φ v)) ∧
      ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), ∀ (χ : OpenPartialHomeomorph M
          (EuclideanSpace ℝ (Fin 4))), χ = chartAt (EuclideanSpace ℝ (Fin 4)) a →
        Φ v a = χ.symm (χ a + v) := by
  classical
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) a
  have he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M := IsManifold.chart_mem_maximalAtlas a
  have has : a ∈ e.source := mem_chart_source _ a
  have hnhds : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e a) :=
    inter_mem (e.open_target.mem_nhds (e.map_source has))
      ((e.symm.continuousAt (e.map_source has)).preimage_mem_nhds (by rwa [e.left_inv has]))
  obtain ⟨R₀, hR₀, hR₀t⟩ := Metric.mem_nhds_iff.1 hnhds
  set R : ℝ := R₀ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hsub : closedBall (e a) R ⊆ e.target ∩ e.symm ⁻¹' W :=
    (closedBall_subset_ball (by rw [hRdef]; linarith)).trans hR₀t
  let β : ContDiffBump (e a) := ⟨R / 2, R, by positivity, by linarith⟩
  let w : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun l y =>
    β y • EuclideanSpace.single l (1 : ℝ)
  have hw0 : ∀ l, ∀ y ∉ closedBall (e a) R, w l y = 0 := fun l y hy => by
    have h0 : β y = 0 := β.zero_of_le_dist (le_of_lt (not_le.1 hy))
    simp [w, h0]
  set Y := fun l => MorseDynamics.chartPush e (w l)
  have hY : ∀ l, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, Y l x⟩ : TangentBundle (𝓡 4) M) := fun l =>
    MorseDynamics.contMDiff_chartPush he (β.contDiff.smul contDiff_const)
      (hsub.trans inter_subset_left) (isCompact_closedBall _ _) (hw0 l)
  have hYK : IsCompact (e.symm '' closedBall (e a) R) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (hsub.trans inter_subset_left))
  have hY0 : ∀ l, ∀ x ∉ e.symm '' closedBall (e a) R, Y l x = 0 := fun l x hx =>
    MorseDynamics.chartPush_eq_zero (hw0 l) hx
  choose φ hφ using fun l => show ∃ φ, IsFlowOf φ (Y l) from by
    obtain ⟨ψ, g0, gadd, gcurve, -⟩ := exists_flow_of_eq_zero (hY l) hYK (hY0 l)
    exact ⟨ψ, contMDiff_flow_of_eq_zero (hY l) g0 gcurve hYK (hY0 l), g0, gadd, gcurve⟩
  have hfix : ∀ l s, ∀ x, x ∉ W → φ l s x = x := fun l s x hx =>
    (hφ l).eq_self_of_field_eq_zero (hY l)
      (MorseDynamics.chartPush_eq_zero (hw0 l) (by
        rintro ⟨y, hy, rfl⟩
        exact hx (hsub hy).2)) s
  -- inside the smaller ball each flow is a translation
  have htrans : ∀ l s y, ‖y - e a‖ + |s| < R / 2 →
      φ l s (e.symm y) = e.symm (y + s • EuclideanSpace.single l (1 : ℝ)) := by
    intro l s y hy
    obtain ⟨δ, hsδ, hδ⟩ : ∃ δ, |s| < δ ∧ ‖y - e a‖ + δ ≤ R / 2 :=
      ⟨(R / 2 - ‖y - e a‖ + |s|) / 2, by linarith, by linarith⟩
    set c : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => y + t • EuclideanSpace.single l (1 : ℝ)
    have hmem : ∀ t ∈ Ioo (-δ) δ, c t ∈ closedBall (e a) (R / 2) := fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖c t - e a‖ = ‖(y - e a) + t • EuclideanSpace.single l (1 : ℝ)‖ := by
            simp only [c]; congr 1; abel
        _ ≤ ‖y - e a‖ + ‖t • EuclideanSpace.single l (1 : ℝ)‖ := norm_add_le _ _
        _ ≤ R / 2 := by
            rw [norm_smul, Real.norm_eq_abs]
            simp only [PiLp.norm_single, norm_one, mul_one]
            linarith [abs_lt.2 ht]
    have htarget : ∀ t ∈ Ioo (-δ) δ, c t ∈ e.target := fun t ht =>
      (hsub (closedBall_subset_closedBall (by linarith) (hmem t ht))).1
    have hcurve : IsMIntegralCurveOn (I := 𝓡 4) (fun t => e.symm (c t)) (fun x => Y l x)
        (Ioo (-δ) δ) := by
      refine MorseDynamics.isMIntegralCurveOn_symm_comp he
        (W := fun _ => EuclideanSpace.single l (1 : ℝ)) htarget (fun t ht => ?_) fun t _ => ?_
      · rw [MorseDynamics.differential_chartPush he _ (e.map_target (htarget t ht)),
          e.right_inv (htarget t ht)]
        simp [w, β.one_of_mem_closedBall (hmem t ht)]
      · simpa [c] using (((hasDerivAt_id t).smul_const
          (EuclideanSpace.single l (1 : ℝ))).const_add y).hasDerivWithinAt
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 4) h0
      ((hY l).of_le (by simp)) (((hφ l).isIntegralCurve _).isMIntegralCurveOn _) hcurve
      (by simp [(hφ l).map_zero, c]) (abs_lt.1 hsδ)
  -- composites over lists of axes
  suffices key : ∀ L : List (Fin 4), ∃ Φ : EuclideanSpace ℝ (Fin 4) → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod (𝓡 4)) (𝓡 4) ∞
        (fun p : EuclideanSpace ℝ (Fin 4) × M => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ v, ∀ x, x ∉ W → Φ v x = x) ∧ (∀ v, IsFlowMap (Φ v)) ∧
      ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
        Φ v a = e.symm (e a + (L.map fun l => v l • EuclideanSpace.single l (1 : ℝ)).sum) by
    obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := key (List.finRange 4)
    refine ⟨Φ, h1, h2, h3, h4, h5.mono fun v hv χ hχ => ?_⟩
    subst hχ
    rw [hv]
    congr 2
    ext l
    fin_cases l <;> simp [List.finRange_succ]
  intro L
  induction L with
  | nil =>
    exact ⟨fun _ => Diffeomorph.refl (𝓡 4) M ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun _ => .id, .of_forall fun v => by simp [e.left_inv has]⟩
  | cons l L ih =>
    obtain ⟨Φ, hs, h0, hW', hfm, htr⟩ := ih
    let F : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M := fun s =>
      { toFun := φ l s
        invFun := φ l (-s)
        left_inv := fun x => by rw [← (hφ l).map_add, neg_add_cancel, (hφ l).map_zero]
        right_inv := fun x => by rw [← (hφ l).map_add, add_neg_cancel, (hφ l).map_zero]
        contMDiff_toFun := (hφ l).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := (hφ l).contMDiff.comp (contMDiff_const.prodMk contMDiff_id) }
    refine ⟨fun v => (Φ v).trans (F (v l)), ?_, fun x => ?_, fun v x hx => ?_,
      fun v => (isFlowMap_time_of_eq_zero (hY l) (hφ l) hYK (hY0 l) (v l)).comp (hfm v), ?_⟩
    · exact (hφ l).contMDiff.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contMDiff.comp contMDiff_fst).prodMk hs)
    · show φ l ((0 : EuclideanSpace ℝ (Fin 4)) l) (Φ 0 x) = x
      simp [h0, (hφ l).map_zero]
    · show φ l (v l) (Φ v x) = x
      rw [hW' v x hx, hfix l _ x hx]
    · set σ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v =>
        (L.map fun l => v l • EuclideanSpace.single l (1 : ℝ)).sum
      have hσ : Continuous σ := continuous_list_sum L fun i _ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).smul continuous_const
      have hsmall : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), ‖σ v‖ + |v l| < R / 2 := by
        refine ((hσ.norm.add (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.abs).tendsto
          0).eventually (eventually_lt_nhds ?_)
        simp [σ, hR]
      filter_upwards [htr, hsmall] with v hv hv'
      show φ l (v l) (Φ v a) = _
      rw [hv, htrans l (v l) _ (by simpa [σ] using hv'), List.map_cons, List.sum_cons]
      congr 1
      abel

/-- Finitely many points moving smoothly near the time `t₀` are followed for nearby times by a
family of flow maps supported in given disjoint neighbourhoods. -/
theorem exists_family_follow_points {ι : Type*} [Finite ι] {t₀ : ℝ} {c : ι → ℝ → M}
    (hc : ∀ j, ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ (c j) t) {W : ι → Set M}
    (hW : ∀ j, W j ∈ 𝓝 (c j t₀)) (hdis : Pairwise fun j k => Disjoint (W j) (W k)) :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧
      (∀ x, Ψ t₀ x = x) ∧ (∀ t, IsFlowMap (Ψ t)) ∧
      (∀ t, ∀ x, (∀ j, x ∉ W j) → Ψ t x = x) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ j, Ψ t (c j t₀) = c j t := by
  classical
  cases nonempty_fintype ι
  -- one point: the displacement in the chart, cut off to be smooth at all times
  have hone : ∀ j, ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧
      (∀ x, Ψ t₀ x = x) ∧ (∀ t, ∀ x, x ∉ W j → Ψ t x = x) ∧ (∀ t, IsFlowMap (Ψ t)) ∧
      ∀ᶠ t in 𝓝 t₀, Ψ t (c j t₀) = c j t := by
    intro j
    set a := c j t₀
    obtain ⟨Φ, hs, h0, hfix, hfm, htr⟩ := exists_translations a (hW j)
    set χ := chartAt (EuclideanSpace ℝ (Fin 4)) a
    have hev : ∀ᶠ t in 𝓝 t₀, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ (c j) t ∧ c j t ∈ χ.source :=
      (hc j).and ((hc j).self_of_nhds.continuousAt.eventually_mem
        (χ.open_source.mem_nhds (mem_chart_source _ a)))
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 hev
    let β : ContDiffBump t₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    set v : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => β t • (χ (c j t) - χ a)
    have hvs : ContDiff ℝ ∞ v := by
      refine contDiff_iff_contDiffAt.2 fun t => ?_
      by_cases ht : dist t t₀ < δ
      · obtain ⟨h1, h2⟩ := hδb ht
        have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ (fun t => χ (c j t)) t :=
          (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) h2).comp t h1
        exact β.contDiff.contDiffAt.smul (h3.contDiffAt.sub contDiffAt_const)
      · have hzero : ∀ᶠ s in 𝓝 t, β s = 0 := by
          filter_upwards [(isOpen_lt continuous_const
            (continuous_id.dist continuous_const)).mem_nhds
            (show δ / 2 < dist t t₀ by linarith)] with s hs
          exact β.zero_of_le_dist (le_of_lt hs)
        exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 4)))).congr_of_eventuallyEq
          (hzero.mono fun s hs => by simp [v, hs])
    have hv0 : v t₀ = 0 := by simp [v, a]
    refine ⟨fun t => Φ (v t), hs.comp ((hvs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      fun x => by simp [hv0, h0], fun t x hx => hfix _ x hx, fun t => hfm _, ?_⟩
    have hlim : Tendsto v (𝓝 t₀) (𝓝 0) := by simpa [hv0] using hvs.continuous.tendsto t₀
    filter_upwards [hlim.eventually htr, hev,
      closedBall_mem_nhds t₀ (show (0 : ℝ) < δ / 4 by positivity)] with t h1 h2 h3
    have hβ : β t = 1 := β.one_of_mem_closedBall h3
    rw [h1 χ rfl]
    simpa [v, hβ] using χ.left_inv h2.2
  choose Φ hΦ hΦ0 hΦW hΦf hΦc using hone
  suffices key : ∀ s : Finset ι, ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧
      (∀ x, Ψ t₀ x = x) ∧ (∀ t, ∀ x, x ∉ ⋃ j ∈ s, W j → Ψ t x = x) ∧ (∀ t, IsFlowMap (Ψ t)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ j ∈ s, Ψ t (c j t₀) = c j t by
    obtain ⟨Ψ, h1, h2, h2', h3, h4⟩ := key Finset.univ
    exact ⟨Ψ, h1, h2, h3, fun t x hx => h2' t x fun h => by
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h
      exact hx j hj, h4.mono fun t ht j => ht j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl (𝓡 4) M ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun _ => .id, .of_forall fun _ j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert k s hk ih =>
    obtain ⟨Ψ, hΨ, hΨ0, hΨW, hΨf, hΨc⟩ := ih
    refine ⟨fun t => (Φ k t).trans (Ψ t), hΨ.comp (contMDiff_fst.prodMk (hΦ k)),
      fun x => (congrArg (Ψ t₀) (hΦ0 k x)).trans (hΨ0 x), fun t x hx => ?_,
      fun t => (hΨf t).comp (hΦf k t), ?_⟩
    · simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union, not_or] at hx
      exact (congrArg (Ψ t) (hΦW k t x hx.1)).trans (hΨW t x hx.2)
    · have hnear : ∀ᶠ t in 𝓝 t₀, c k t ∈ W k :=
        (hc k).self_of_nhds.continuousAt.eventually_mem (hW k)
      filter_upwards [hΨc, hΦc k, hnear] with t h1 h2 h3 j hj
      show Ψ t (Φ k t (c j t₀)) = c j t
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · rw [h2, hΨW t _ fun h => ?_]
        obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 h
        exact (hdis fun e : j = i => hk (e ▸ hi)).notMem_of_mem_left h3 hm
      · rw [hΦW k t _ fun h => ?_, h1 j hjs]
        exact (hdis fun e : j = k => hk (e ▸ hjs)).notMem_of_mem_left
          (mem_of_mem_nhds (hW j)) h

end HandleCalculus.Cerf
