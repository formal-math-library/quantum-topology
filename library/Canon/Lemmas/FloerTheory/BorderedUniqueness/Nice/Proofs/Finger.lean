/-
Fingers of the free circles on the capped surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Finger
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Stage
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Fingers of the free circles

An isotopy supported on the side of the diagram moves free circles to free circles as soon as
they still cross the lower circles.  So a finger of a free circle across a region of that side,
supported in an open set that holds the curves of the side, gives a stage.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem.comp_isotopy`: isotopic free circles.
* `FloerTheory.BorderedUniqueness.Nice.IsFreeSystem.exists_finger`: the finger.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice.IsFreeSystem

variable {H : AnalyticBorderedDiagram torusCircle} {T : Type*} [TopologicalSpace T]
  {Θ : C(outer H, T)} {b : Fin H.genus → Circle → Capped H} (hb : IsFreeSystem b Θ)
include hb

variable {K : Set (Capped H)} (Φ : ℝ → Capped H ≃ₘ⟮𝓡 2, 𝓡 2⟯ Capped H)

omit hb in
/-- A bijection that fixes the points off a set inside `U` keeps `U`. -/
theorem apply_mem {U : Set (Capped H)} (hKU : K ⊆ U) (hout : ∀ t z, z ∉ K → Φ t z = z) (t : ℝ)
    {z : Capped H} (hz : z ∈ U) : Φ t z ∈ U := by
  by_contra h
  have he : Φ t z = z := (Φ t).injective (hout t _ fun hk => h (hKU hk))
  exact h (he.symm ▸ hz)

omit hb in
/-- The upper family moves with the free circles, the collar being fixed. -/
theorem upperFamily_comp (hKo : K ⊆ outer H) (hout : ∀ t z, z ∉ K → Φ t z = z) (t : ℝ)
    (i : Fin (curveCount H)) :
    upperFamily (fun j => Φ t ∘ b j) i = Φ t ∘ upperFamily b i := by
  unfold upperFamily
  rcases upperIndex cap H i with j | j
  · exact funext fun u => (hout t _ fun hk => collar_notMem_outer H u (hKo hk)).symm
  · rfl

/-- **An isotopy on the side of the diagram moves free circles to free circles**, if they still
cross the lower circles. -/
theorem comp_isotopy (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × Capped H => Φ p.1 p.2)
    (h0 : ∀ z, Φ 0 z = z) (hKo : K ⊆ outer H) (hout : ∀ t z, z ∉ K → Φ t z = z)
    (hcr : ∀ i j s t, lowerCircle cap H i s = Φ 1 (b j t) →
      ((starRingEnd ℂ) (velocity (lowerCircle cap H i) s) * velocity (Φ 1 ∘ b j) t).im ≠ 0) :
    IsFreeSystem (fun j => Φ 1 ∘ b j) Θ := by
  have hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Φ 1 ∘ b j) := fun j => by
    have := SmoothEmbedding.isManifold_real (GluedSurface cap H)
    exact (hb.isSmoothEmbedding j).diffeomorph_comp ((cappedFrame H).toComplexDiffeomorph (Φ 1))
  have hmem : ∀ t j s, Φ t (b j s) ∈ outer H := fun t j s =>
    apply_mem Φ hKo hout t (hb.mem_outer j s)
  refine ⟨hemb, fun j j' h => (Set.disjoint_image_iff (Φ 1).injective).2 (hb.disjoint h) |>.mono
      (range_comp _ _).le (range_comp _ _).le, hmem 1, hcr, ?_, fun j => ?_⟩
  · have e : outer H \ ⋃ j, range (Φ 1 ∘ b j) = Φ 1 '' (outer H \ ⋃ j, range (b j)) := by
      rw [show ⇑(Φ 1) '' (outer H \ ⋃ j, range (b j)) = _ from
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
  · obtain ⟨y, hy⟩ := hb.nullhomotopic j
    refine ⟨y, ?_⟩
    let F : ContinuousMap.Homotopy
        (Θ.comp ⟨fun s => ⟨b j s, hb.mem_outer j s⟩,
          (hb.isSmoothEmbedding j).isEmbedding.continuous.subtype_mk _⟩)
        (Θ.comp ⟨fun s => ⟨Φ 1 (b j s), hmem 1 j s⟩,
          (hemb j).isEmbedding.continuous.subtype_mk _⟩) :=
      { toContinuousMap := Θ.comp ⟨fun p : unitInterval × Circle =>
            ⟨Φ (p.1 : ℝ) (b j p.2), hmem _ j p.2⟩,
          (hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            ((hb.isSmoothEmbedding j).isEmbedding.continuous.comp continuous_snd))).subtype_mk _⟩
        map_zero_left := fun s => congrArg Θ (Subtype.ext (h0 _))
        map_one_left := fun s => rfl }
    exact (ContinuousMap.Homotopic.symm ⟨F⟩).trans hy

variable {k : ℕ} {w : Fin k → Capped H}

/-- **A finger of a free circle.**  Across a region inside the open set `U`, which holds the
curves on the side of the diagram, the finger is supported in `U` and gives a stage. -/
theorem exists_finger (G : (stageSystem b w).CurveFrame (cappedFrame H).orientation)
    (hw : ∀ l, w l ∈ (stageSystem b w).complement) {U : Set (Capped H)} (hU : IsOpen U)
    (hUo : U ⊆ outer H) (hcurve : outer H \ U ⊆ (stageSystem b w).complement)
    {i j : Fin (curveCount H)} {j₀ : Fin H.genus} (hi : upperIndex cap H i = .inr j₀) {u u' : ℝ}
    {v v' : Bool} {R : (stageSystem b w).Region} (hu : u ∉ G.times false i)
    (hu' : u' ∉ G.times true j) (hv : G.SideMem false i u v R) (hv' : G.SideMem true j u' v' R)
    (hR : (stageSystem b w).regionSet R ⊆ U) :
    ∃ (b' : Fin H.genus → Circle → Capped H)
      (c : (stageSystem b w).FingerChart (cappedFrame H).orientation) (u₁ u₂ : ℝ),
      IsFreeSystem b' Θ ∧ c.IsFingered (stageSystem b' w) ∧ c.chart.source ⊆ U ∧
      c.stripRegion = R ∧ (∀ x ∈ uIcc u u₁, x ∉ G.times false i) ∧
      (∀ x ∈ uIcc u' u₂, x ∉ G.times true j) ∧
      outer H \ U ⊆ (stageSystem b' w).complement ∧
      Nonempty (c.FingerFrame G (stageSystem b' w) i j u₁ u₂ v v') := by
  obtain ⟨c₀, u₁, u₂, hstrip₀, hu₁, hu₂, h0, h1, hv0, hv1⟩ :=
    G.exists_fingerChart hu hu' hv hv' hw
  have hclos : closure ((stageSystem b w).regionSet R) ⊆ outer H ∪ range (collar H) :=
    (closure_mono (hR.trans hUo)).trans (closure_outer_subset H)
  have hseg : ∀ y ∈ Icc (0 : ℝ) 1, c₀.chart.symm !₂[0, y] ∈ U := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rw [h0]
      have hmem : G.core false i u₁ ∈ range (upperFamily b i) := G.core_mem_circle false i u₁
      rw [upperFamily, hi] at hmem
      obtain ⟨t, ht⟩ := hmem
      by_contra h
      exact ((CurveSystem.mem_complement_iff false).1
        (hcurve ⟨ht ▸ hb.mem_outer j₀ t, h⟩)).1 (G.core_mem_circleUnion false i u₁)
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hcl : c₀.chart.symm !₂[0, 1] ∈ closure ((stageSystem b w).regionSet R) := by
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
        show G.core true j u₂ ∈ (stageSystem b w).betaUnion
        rw [betaUnion_stageSystem]
        exact .inl ho
    · exact hR (hstrip₀ ▸ c₀.symm_mem_stripRegion (by simpa using ⟨hy0, hy1⟩))
  obtain ⟨ch, hchU, hends, hstrip, hP0, hP1⟩ := Sutured.Nice.exists_shrink c₀ hU hseg
  have htend : ∀ (a : Bool) (l : Fin (curveCount H)) (x : ℝ) (e : Bool),
      Tendsto (fun z : ℝ => G.band a l (x, sgn e * z)) (𝓝[>] 0) (𝓝 (G.core a l x)) :=
    fun a l x e => tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band a l).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  have hv₁ := hP0 _ _ (h0 ▸ htend false i u₁ v) hv0
  have hv₂ := hP1 _ _ (h1 ▸ htend true j u₂ v') hv1
  obtain ⟨Φ, K, hK, hKc, hΦ, hΦ0, hout, himg⟩ := ch.exists_push
  have hKo : K ⊆ outer H := hKc.trans (hchU.trans hUo)
  set φ := Φ 1
  set b' : Fin H.genus → Circle → Capped H := fun l => φ ∘ b l with hb'
  have hcirc : ∀ l, (stageSystem b' w).beta l = φ '' (stageSystem b w).beta l := fun l => by
    show range (upperFamily _ l) = φ '' range (upperFamily b l)
    rw [upperFamily_comp Φ hKo hout 1 l, range_comp]
  have hbu : (stageSystem b' w).betaUnion = φ '' (stageSystem b w).betaUnion := by
    simp only [CurveSystem.betaUnion, hcirc, image_iUnion]
  have hf : ch.IsFingered (stageSystem b' w) :=
    { alpha_eq := rfl
      base_eq := rfl
      beta_iff := fun z hz => hbu ▸ himg z hz
      eventually_beta_iff := fun z hz => by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKc h)] with y hy l
        rw [hcirc]
        conv_lhs => rw [← hout 1 y hy]
        exact φ.injective.mem_set_image }
  have hT := hf.isTransverse G.isTransverse
  have hcr : ∀ l l' s t, lowerCircle cap H l s = φ (b l' t) →
      ((starRingEnd ℂ) (velocity (lowerCircle cap H l) s) * velocity (φ ∘ b l') t).im ≠ 0 := by
    intro l l' x y hxy
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    obtain ⟨η, rfl⟩ := Circle.exp_surjective y
    obtain ⟨i', -, hi'⟩ := exists_beta_eq (b := b) w l'
    have hA : ∀ v : ℝ, lowerCircle cap H l (Circle.exp v) ∈ (stageSystem b' w).alphaUnion := by
      intro v
      rw [alphaUnion_stageSystem]
      exact mem_iUnion.2 ⟨l, mem_range_self _⟩
    have hB : ∀ v : ℝ, φ (b l' (Circle.exp v)) ∈ (stageSystem b' w).betaUnion := fun v => by
      rw [hbu]
      exact ⟨_, mem_iUnion.2 ⟨i', hi'.symm ▸ mem_range_self _⟩, rfl⟩
    have hp : φ (b l' (Circle.exp η)) ∈ (stageSystem b' w).crossings :=
      ⟨hxy ▸ hA θ, hB η⟩
    obtain ⟨⟨cc, hpos, hsrc, -, -, hax, hbx⟩⟩ := hT _ hp
    have hca : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => lowerCircle cap H l (Circle.exp v) :=
      (((lowerCircle_spec cap H).1 l).comp_circleExp (by simp)).1.of_le (by simp)
    have hcb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => b l' (Circle.exp v) :=
      ((hb.isSmoothEmbedding l').comp_circleExp (by simp)).1.of_le (by simp)
    let ψ := (cappedFrame H).toComplexDiffeomorph φ
    have hcb' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun v : ℝ => (ψ ∘ b l') (Circle.exp v) :=
      (ψ.contMDiff.of_le (by simp)).comp hcb
    have hsrc' : lowerCircle cap H l (Circle.exp θ) ∈ cc.source := hxy ▸ hsrc
    have hne := Sutured.Nice.velocity_independent_of_axes (F := cappedFrame H) hca hcb' hxy
      (DomainFiniteness.velocity_ne_zero ((lowerCircle_spec cap H).1 l) _)
      (Sutured.Nice.velocity_comp_ne_zero (F := cappedFrame H) hcb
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
  have hfree : IsFreeSystem b' Θ := hb.comp_isotopy Φ hΦ hΦ0 hKo hout hcr
  obtain ⟨F₀⟩ := hfree.exists_frame w
  have hcurve' : outer H \ U ⊆ (stageSystem b' w).complement := fun z hz =>
    (hf.mem_complement_iff_of_notMem fun h => hz.2 (hchU h)).2 (hcurve hz)
  exact ⟨b', ch, u₁, u₂, hfree, hf, hchU, hstrip.trans hstrip₀, hu₁, hu₂, hcurve',
    hf.nonempty_fingerFrame G F₀ ((hends 0 (Or.inl rfl)).trans h0)
      ((hends 1 (Or.inr rfl)).trans h1) hv₁ hv₂⟩

end FloerTheory.BorderedUniqueness.Nice.IsFreeSystem
