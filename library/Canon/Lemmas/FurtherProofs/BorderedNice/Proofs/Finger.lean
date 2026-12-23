/-
Fingers of the free circles on the capped surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Finger
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Stage
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Fingers of the free circles

An isotopy supported on the side of the diagram moves free circles to free circles as soon as
they still cross the lower circles.  So a finger of a free circle across a region of that side,
supported in an open set that holds the curves of the side, gives a stage.

## Main results

* `FurtherProofs.BorderedNice.IsFreeSystem.of_isFinger`: the free circles after a finger.
* `FurtherProofs.BorderedNice.IsFreeSystem.exists_fingerChart`,
  `FurtherProofs.BorderedNice.IsFreeSystem.of_push`: its chart and its push.
* `FurtherProofs.BorderedNice.IsFreeSystem.exists_finger`: the finger.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedNice.IsFreeSystem

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H}
  {b₀ b : Fin H.genus → Circle → Capped C H} (hb : IsFreeSystem γ b₀ b)
include hb

variable {K : Set (Capped C H)} (Φ : ℝ → Capped C H ≃ₘ⟮𝓡 2, 𝓡 2⟯ Capped C H)

omit hb in
/-- A bijection that fixes the points off a set inside `U` keeps `U`. -/
theorem apply_mem {U : Set (Capped C H)} (hKU : K ⊆ U) (hout : ∀ t z, z ∉ K → Φ t z = z) (t : ℝ)
    {z : Capped C H} (hz : z ∈ U) : Φ t z ∈ U := by
  by_contra h
  have he : Φ t z = z := (Φ t).injective (hout t _ fun hk => h (hKU hk))
  exact h (he.symm ▸ hz)

omit hb in
/-- The upper family moves with the free circles, the circles of the cap being fixed. -/
theorem upperFamily_comp (hγ : IsCapSystem C H γ) (hKo : K ⊆ outer C H)
    (hout : ∀ t z, z ∉ K → Φ t z = z) (t : ℝ) (i : Fin (curveCount C H)) :
    upperFamily γ (fun j => Φ t ∘ b j) i = Φ t ∘ upperFamily γ b i := by
  unfold upperFamily
  rcases upperIndex C H i with j | j
  · exact funext fun u => (hout t _ fun hk => hγ.notMem_outer j u (hKo hk)).symm
  · rfl

/-- **A finger on the side of the diagram moves free circles to free circles**, if they still
cross the lower circles. -/
theorem of_isFinger {b' : Fin H.genus → Circle → Capped C H} (hf : IsFinger b b')
    (hcr : ∀ i j s t, lowerCircle C H i s = b' j t →
      ((starRingEnd ℂ) (velocity (lowerCircle C H i) s) * velocity (b' j) t).im ≠ 0) :
    IsFreeSystem γ b₀ b' := by
  obtain ⟨c, Φ, K, -, -, hco, -, -, hKc, -, -, hout, hΦb⟩ := id hf
  obtain rfl : b' = fun j => Φ 1 ∘ b j := funext hΦb
  have hKo := hKc.trans hco
  refine ⟨hb.isCapSystem, fun j => ?_, fun j j' h => (Set.disjoint_image_iff (Φ 1).injective).2
      (hb.disjoint h) |>.mono (range_comp _ _).le (range_comp _ _).le,
    fun j s => apply_mem Φ hKo hout 1 (hb.mem_outer j s), hcr, ?_, hb.reached.tail hf⟩
  · have := SmoothEmbedding.isManifold_real (GluedSurface C H)
    exact (hb.isSmoothEmbedding j).diffeomorph_comp ((cappedFrame C H).toComplexDiffeomorph (Φ 1))
  · have e : outer C H \ ⋃ j, range (Φ 1 ∘ b j) = Φ 1 '' (outer C H \ ⋃ j, range (b j)) := by
      rw [show ⇑(Φ 1) '' (outer C H \ ⋃ j, range (b j)) = _ from
        Set.image_sdiff (Φ 1).injective _ _, image_iUnion]
      simp only [range_comp]
      congr 1
      refine subset_antisymm (fun z hz => ⟨(Φ 1).symm z, ?_, (Φ 1).apply_symm_apply z⟩)
        (image_subset_iff.2 fun z hz => apply_mem Φ hKo hout 1 hz)
      by_contra h
      have hz' := hout 1 _ fun hk => h (hKo hk)
      rw [(Φ 1).apply_symm_apply] at hz'
      exact h (hz' ▸ hz)
    rw [e]
    exact hb.isPreconnected.image _ (Φ 1).continuous.continuousOn

variable {n : ℕ} {w : Fin n → Capped C H}

/-- **The chart for a finger of a free circle.**  Across a region inside the open set `U`, which
holds the curves on the side of the diagram, the chart can be chosen in `U`. -/
theorem exists_fingerChart (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (hw : ∀ l, w l ∈ (stageSystem γ b w).complement) {U : Set (Capped C H)} (hU : IsOpen U)
    (hUo : U ⊆ outer C H) (hcurve : outer C H \ U ⊆ (stageSystem γ b w).complement)
    {i j : Fin (curveCount C H)} {j₀ : Fin H.genus} (hi : upperIndex C H i = .inr j₀) {u u' : ℝ}
    {v v' : Bool} {R : (stageSystem γ b w).Region} (hu : u ∉ G.times false i)
    (hu' : u' ∉ G.times true j) (hv : G.SideMem false i u v R) (hv' : G.SideMem true j u' v' R)
    (hR : (stageSystem γ b w).regionSet R ⊆ U) :
    ∃ (c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation) (u₁ u₂ : ℝ),
      c.chart.source ⊆ U ∧ c.stripRegion = R ∧ (∀ x ∈ uIcc u u₁, x ∉ G.times false i) ∧
      (∀ x ∈ uIcc u' u₂, x ∉ G.times true j) ∧ c.chart.symm !₂[0, 0] = G.core false i u₁ ∧
      c.chart.symm !₂[0, 1] = G.core true j u₂ ∧
      (∀ᶠ z in 𝓝[>] 0, G.band false i (u₁, sgn v * z) ∈ c.chart.source ∧
        0 < c.chart (G.band false i (u₁, sgn v * z)) 1) ∧
      ∀ᶠ z in 𝓝[>] 0, G.band true j (u₂, sgn v' * z) ∈ c.chart.source ∧
        c.chart (G.band true j (u₂, sgn v' * z)) 1 < 1 := by
  obtain ⟨c₀, u₁, u₂, hstrip₀, hu₁, hu₂, h0, h1, hv0, hv1⟩ :=
    G.exists_fingerChart hu hu' hv hv' hw
  have hclos : closure ((stageSystem γ b w).regionSet R) ⊆ outer C H ∪ range (collar C H) :=
    (closure_mono (hR.trans hUo)).trans (closure_outer_subset C H)
  have hseg : ∀ y ∈ Icc (0 : ℝ) 1, c₀.chart.symm !₂[0, y] ∈ U := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [h0]
      have hmem : G.core false i u₁ ∈ range (upperFamily γ b i) := G.core_mem_circle false i u₁
      rw [upperFamily, hi] at hmem
      obtain ⟨t, ht⟩ := hmem
      by_contra h
      exact ((CurveSystem.mem_complement_iff false).1
        (hcurve ⟨ht ▸ hb.mem_outer j₀ t, h⟩)).1 (G.core_mem_circleUnion false i u₁)
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hcl : c₀.chart.symm !₂[0, 1] ∈ closure ((stageSystem γ b w).regionSet R) := by
        refine map_mem_closure (f := fun z : ℝ => c₀.chart.symm !₂[0, z]) (s := Ioo (0 : ℝ) 1)
          (c₀.continuous_symm.comp (by fun_prop)) ?_
          fun z hz => hstrip₀ ▸ c₀.symm_mem_stripRegion (by simpa using hz)
        rw [closure_Ioo zero_ne_one]
        exact ⟨zero_le_one, le_rfl⟩
      rw [h1] at hcl ⊢
      rcases hclos hcl with ho | ho
      · by_contra h
        exact ((CurveSystem.mem_complement_iff true).1
          (hcurve ⟨ho, h⟩)).1 (G.core_mem_circleUnion true j u₂)
      · refine absurd ((CurveSystem.mem_crossings_iff true).2
          ⟨G.core_mem_circleUnion true j u₂, ?_⟩) (hu₂ u₂ right_mem_uIcc)
        show G.core true j u₂ ∈ (stageSystem γ b w).betaUnion
        rw [betaUnion_stageSystem]
        exact .inl (hb.isCapSystem.range_collar_subset ho)
    · exact hR (hstrip₀ ▸ c₀.symm_mem_stripRegion (by simpa using ⟨hy0, hy1⟩))
  obtain ⟨ch, hchU, hends, hstrip, hP0, hP1⟩ := Sutured.Nice.exists_shrink c₀ hU hseg
  have htend : ∀ (a : Bool) (l : Fin (curveCount C H)) (x : ℝ) (e : Bool),
      Tendsto (fun z : ℝ => G.band a l (x, sgn e * z)) (𝓝[>] 0) (𝓝 (G.core a l x)) :=
    fun a l x e => tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band a l).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  exact ⟨ch, u₁, u₂, hchU, hstrip.trans hstrip₀, hu₁, hu₂, (hends 0 (Or.inl rfl)).trans h0,
    (hends 1 (Or.inr rfl)).trans h1, hP0 _ _ (h0 ▸ htend false i u₁ v) hv0,
    hP1 _ _ (h1 ▸ htend true j u₂ v') hv1⟩

/-- **The push of the free circles in the chart of a finger** gives a stage. -/
theorem of_push (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    {c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation}
    (hco : c.chart.source ⊆ outer C H) (hK : IsCompact K) (hKc : K ⊆ c.chart.source)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Capped C H => Φ p.1 p.2)
    (hΦ0 : ∀ z, Φ 0 z = z) (hout : ∀ t z, z ∉ K → Φ t z = z)
    (himg : ∀ z ∈ c.chart.source, z ∈ Φ 1 '' (stageSystem γ b w).betaUnion ↔
      c.chart z 1 = fingerProfile (c.chart z 0)) :
    IsFreeSystem γ b₀ (fun l => Φ 1 ∘ b l) ∧
      c.IsFingered (stageSystem γ (fun l => Φ 1 ∘ b l) w) := by
  have hKo : K ⊆ outer C H := hKc.trans hco
  set φ := Φ 1
  set b' : Fin H.genus → Circle → Capped C H := fun l => φ ∘ b l with hb'
  have hcirc : ∀ l, (stageSystem γ b' w).beta l = φ '' (stageSystem γ b w).beta l := fun l => by
    show range (upperFamily _ _ l) = φ '' range (upperFamily γ b l)
    rw [upperFamily_comp Φ hb.isCapSystem hKo hout 1 l, range_comp]
  have hbu : (stageSystem γ b' w).betaUnion = φ '' (stageSystem γ b w).betaUnion := by
    simp only [CurveSystem.betaUnion, hcirc, image_iUnion]
  have hf : c.IsFingered (stageSystem γ b' w) :=
    { alpha_eq := rfl
      base_eq := rfl
      beta_iff := fun z hz => hbu ▸ himg z hz
      eventually_beta_iff := fun z hz => by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKc h)] with y hy l
        rw [hcirc]
        conv_lhs => rw [← hout 1 y hy]
        exact φ.injective.mem_set_image }
  have hT := hf.isTransverse G.isTransverse
  have hcr : ∀ l l' s t, lowerCircle C H l s = φ (b l' t) →
      ((starRingEnd ℂ) (velocity (lowerCircle C H l) s) * velocity (φ ∘ b l') t).im ≠ 0 := by
    intro l l' x y hxy
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    obtain ⟨η, rfl⟩ := Circle.exp_surjective y
    obtain ⟨i', -, hi'⟩ := exists_beta_eq (b := b) w l'
    have hA : ∀ v : ℝ, lowerCircle C H l (Circle.exp v) ∈ (stageSystem γ b' w).alphaUnion := by
      intro v
      rw [alphaUnion_stageSystem]
      exact mem_iUnion.2 ⟨l, mem_range_self _⟩
    have hB : ∀ v : ℝ, φ (b l' (Circle.exp v)) ∈ (stageSystem γ b' w).betaUnion := fun v => by
      rw [hbu]
      exact ⟨_, mem_iUnion.2 ⟨i', hi'.symm ▸ mem_range_self _⟩, rfl⟩
    have hp : φ (b l' (Circle.exp η)) ∈ (stageSystem γ b' w).crossings :=
      ⟨hxy ▸ hA θ, hB η⟩
    obtain ⟨⟨cc, hpos, hsrc, -, -, hax, hbx⟩⟩ := hT _ hp
    have hca : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => lowerCircle C H l (Circle.exp v) :=
      (((lowerCircle_spec C H).1 l).comp_circleExp (by simp)).1.of_le (by simp)
    have hcb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => b l' (Circle.exp v) :=
      ((hb.isSmoothEmbedding l').comp_circleExp (by simp)).1.of_le (by simp)
    let ψ := (cappedFrame C H).toComplexDiffeomorph φ
    have hcb' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => (ψ ∘ b l') (Circle.exp v) :=
      (ψ.contMDiff.of_le (by simp)).comp hcb
    have hsrc' : lowerCircle C H l (Circle.exp θ) ∈ cc.source := hxy ▸ hsrc
    have hne := Sutured.Nice.velocity_independent_of_axes (F := cappedFrame C H) hca hcb' hxy
      (DomainFiniteness.velocity_ne_zero ((lowerCircle_spec C H).1 l) _)
      (Sutured.Nice.velocity_comp_ne_zero (F := cappedFrame C H) hcb
        (DomainFiniteness.velocity_ne_zero (hb.isSmoothEmbedding l') _) ψ)
      hpos.1 hsrc'
      ((hca.continuous.continuousAt.eventually_mem (cc.open_source.mem_nhds hsrc')).mono
        fun v hv => (hax _ hv).1 (hA v))
      ((hcb'.continuous.continuousAt.eventually_mem (cc.open_source.mem_nhds hsrc)).mono
        fun v hv => (hbx _ hv).1 (hB v))
    intro him
    refine hne ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
    linarith!
  have hfinger : IsFinger b b' := by
    refine ⟨c.chart, Φ, K, c.isPositive, c.target_eq, hco, fun z hz => ?_, hK, hKc,
      hΦ, hΦ0, hout, fun _ => rfl⟩
    have hγ : z ∉ ⋃ l, range (γ l) := fun hc =>
      Set.disjoint_left.1 hb.isCapSystem.disjoint_outer hc (hco hz)
    have hfree : ∀ x : Fin H.genus → Circle → Capped C H,
        z ∈ ⋃ j, range (x j) ↔ z ∈ (stageSystem γ x w).betaUnion := fun x => by
      rw [betaUnion_stageSystem]
      exact (or_iff_right hγ).symm
    exact ⟨(alphaUnion_stageSystem (γ := γ) (b := b) w ▸ c.alpha_iff z hz),
      (hfree b).trans (c.beta_iff z hz), (hfree b').trans (hf.beta_iff z hz)⟩
  exact ⟨hb.of_isFinger hfinger hcr, hf⟩

/-- **A finger of a free circle.**  Across a region inside the open set `U`, which holds the
curves on the side of the diagram, the finger is supported in `U` and gives a stage. -/
theorem exists_finger (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)
    (hw : ∀ l, w l ∈ (stageSystem γ b w).complement) {U : Set (Capped C H)} (hU : IsOpen U)
    (hUo : U ⊆ outer C H) (hcurve : outer C H \ U ⊆ (stageSystem γ b w).complement)
    {i j : Fin (curveCount C H)} {j₀ : Fin H.genus} (hi : upperIndex C H i = .inr j₀) {u u' : ℝ}
    {v v' : Bool} {R : (stageSystem γ b w).Region} (hu : u ∉ G.times false i)
    (hu' : u' ∉ G.times true j) (hv : G.SideMem false i u v R) (hv' : G.SideMem true j u' v' R)
    (hR : (stageSystem γ b w).regionSet R ⊆ U) :
    ∃ (b' : Fin H.genus → Circle → Capped C H)
      (c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation) (u₁ u₂ : ℝ),
      IsFreeSystem γ b₀ b' ∧ c.IsFingered (stageSystem γ b' w) ∧ c.chart.source ⊆ U ∧
      c.stripRegion = R ∧ (∀ x ∈ uIcc u u₁, x ∉ G.times false i) ∧
      (∀ x ∈ uIcc u' u₂, x ∉ G.times true j) ∧
      outer C H \ U ⊆ (stageSystem γ b' w).complement ∧
      Nonempty (c.FingerFrame G (stageSystem γ b' w) i j u₁ u₂ v v') := by
  obtain ⟨c, u₁, u₂, hcU, hstrip, hu₁, hu₂, h0, h1, hv₁, hv₂⟩ :=
    hb.exists_fingerChart G hw hU hUo hcurve hi hu hu' hv hv' hR
  obtain ⟨Φ, K, hK, hKc, hΦ, hΦ0, hout, himg⟩ := c.exists_push
  obtain ⟨hfree, hf⟩ := hb.of_push Φ G (hcU.trans hUo) hK hKc hΦ hΦ0 hout himg
  obtain ⟨F₀⟩ := hfree.exists_frame w
  exact ⟨_, c, u₁, u₂, hfree, hf, hcU, hstrip, hu₁, hu₂, fun z hz =>
    (hf.mem_complement_iff_of_notMem fun h => hz.2 (hcU h)).2 (hcurve hz),
    hf.nonempty_fingerFrame G F₀ h0 h1 hv₁ hv₂⟩

end FurtherProofs.BorderedNice.IsFreeSystem
