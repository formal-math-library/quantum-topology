import Canon.Lemmas.Analysis.IntervalFamily
import Canon.Lemmas.Analysis.IntervalSigns
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Field
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FoldCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LocalSections
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Link maps that are fibre bundles over the walls are folds

In charts in which a link map keeps the first two coordinates, the points over a point of a wall lie
on a line, and they form an interval: where the third coordinate of the map had an extremum off the
wall, its derivative would not be onto.  If the map is a fibre bundle over the wall, the ends of
these intervals lie on sections, and so the side of the wall on which the image of a point lies
depends only on the side of a section on which the point lies.

## Main results

* `HigherFusion.WalledFamily.IsLinkMap.exists_fold_chart`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledFamily

variable {Q : ParameterSpace} {C : Set Q.Point} {m m' : Set ℝ × Set ℝ} {W W' : WalledFamily Q}
  {w : Q.Points W.dim} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ} {φ' : (Fin W'.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ' : (Fin 3 → ℝ) × Q.Vec → Fin W'.dim → ℝ} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {g : (Fin W.dim → ℝ) × Q.Vec → Fin W'.dim → ℝ}

/-- The point of a chart depends continuously on its coordinates. -/
theorem tendsto_chart (h : (W.withFrame 0).IsChartAt C w m φ κ) (hw : w ∈ W.space) :
    Tendsto (fun y => (κ y, Q.retract y.2)) (𝓝 (φ (Q.toVec w), Q.vec w.2)) (𝓝 w) := by
  have h1 := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto
  rw [(h.mem_space.self_of_nhds.1 hw).2.2] at h1
  have h2 := (Q.continuous_retract.comp' continuous_snd).tendsto (φ (Q.toVec w), Q.vec w.2)
  rw [Q.retract_vec] at h2
  exact h1.prodMk_nhds h2

/-- A link map that keeps the first two coordinates, in terms of the charts. -/
theorem eventually_inCharts (h : (W.withFrame 0).IsChartAt C w m φ κ) (hw : w ∈ W.space)
    (hfg : ∀ᶠ y in 𝓝[W.space] w, f y = g (Q.toVec y))
    (hφ : ∀ᶠ z in 𝓝[W.space] w, φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧
      φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1) :
    ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), φ (κ y, y.2) = y.1 ∧ ∀ c ∈ C, Q.vec c = y.2 →
      ((κ y, c) ∈ W.space ↔ y.1 2 ∈ m.1) ∧ (y.1 2 ∈ m.1 →
        inCharts κ φ' g y = φ' (Q.toVec (f (κ y, c), c)) ∧ inCharts κ φ' g y 0 = y.1 0 ∧
          inCharts κ φ' g y 1 = y.1 1) := by
  have hK := tendsto_chart h hw
  filter_upwards [h.left_inv, hK.eventually h.mem_space,
    hK.eventually (eventually_nhdsWithin_iff.1 hfg),
    hK.eventually (eventually_nhdsWithin_iff.1 hφ)] with y h1 h2 h3 h4
  refine ⟨h1, fun c hc hcy => ?_⟩
  rw [← hcy, Q.retract_vec] at h2 h3 h4
  have h5 : φ (Q.toVec (κ y, c)) = y.1 := (congrArg (fun q => φ (κ y, q)) hcy).trans h1
  have h6 : (κ y, c) ∈ W.space ↔ y.1 2 ∈ m.1 := by
    refine h2.trans ((and_iff_right hc).trans ?_)
    rw [h5, and_iff_left]
    exact congrArg (fun q => κ (y.1, q)) hcy
  refine ⟨h6, fun hm => ?_⟩
  have h7 := h4 (h6.2 hm)
  have h8 : inCharts κ φ' g y = φ' (Q.toVec (f (κ y, c), c)) := by
    rw [h3 (h6.2 hm), inCharts, ← hcy]
    rfl
  rw [h5] at h7
  exact ⟨h8, (congrFun h8 0).trans h7.1.symm, (congrFun h8 1).trans h7.2.symm⟩

/-- Off the walls the third coordinate of a link map has a derivative along the lines on which the
first two are constant, and it does not vanish. -/
theorem IsLinkMap.eventually_hasDerivAt (hf : W.IsLinkMap W' id C f) (hW : W.wall ⊆ W.space)
    (hW' : W'.wall ⊆ W'.space) (h : (W.withFrame 0).IsChartAt C w m φ κ)
    (h' : (W'.withFrame 0).IsChartAt C (f w, w.2) m' φ' κ') (hw : w ∈ W.space)
    (hg : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ g v)
    (hfg : ∀ᶠ y in 𝓝[W.space] w, f y = g (Q.toVec y))
    (hφ : ∀ᶠ z in 𝓝[W.space] w, φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧
      φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1) :
    ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ∀ c ∈ C, Q.vec c = y.2 → y.1 2 ∈ m.1 →
      inCharts κ φ' g y 2 ≠ 0 → ∃ d ≠ 0,
        HasDerivAt (fun s => inCharts κ φ' g (Function.update y.1 2 s, y.2) 2) d (y.1 2) := by
  have hK := tendsto_chart h hw
  have hfw : Tendsto (fun z => (f z, z.2)) (𝓝[W.space] w) (𝓝 (f w, w.2)) := by
    have h1 := (hg.self_of_nhds.continuousAt.tendsto.comp (Q.continuous_toVec.tendsto w)).mono_left
      (nhdsWithin_le_nhds (s := W.space))
    rw [← hfg.self_of_nhdsWithin hw] at h1
    exact (h1.congr' (hfg.mono fun _ => Eq.symm)).prodMk_nhds continuous_snd.continuousWithinAt
  have hF := eventually_contDiffAt_inCharts h h' hw hg (hfg.self_of_nhdsWithin hw)
  filter_upwards [eventually_eventually_nhds.2 (eventually_inCharts h hw hfg hφ),
    hK.eventually h.eventually_isChartAt, hF,
    hK.eventually (eventually_nhdsWithin_iff.1 (hfw.eventually h'.eventually_isChartAt)),
    hK.eventually (eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 hfg)),
    hK.eventually ((Q.continuous_toVec.tendsto w).eventually hg)]
    with y h1 h2 hFy h3 h4 h5 c hc hcy hm h0
  obtain ⟨h6, h7⟩ := h1.self_of_nhds
  obtain ⟨h7, h8⟩ := h7 c hc hcy
  obtain ⟨h8, -, -⟩ := h8 hm
  rw [← hcy, Q.retract_vec] at h2 h3 h4 h5
  have hz := h7.2 hm
  have h9 : (f (κ y, c), c) ∉ W'.wall := fun hz' => h0 <| by
    rw [h8]
    exact subset_zero_of_mem_wallModels h'.mem_wallModels ((h3 hz).mem_wall.self_of_nhds.1 hz').2
  have h10 : (κ y, c) ∉ W.wall := fun hz' => h9 (hf.mapsTo_wall _ hz' hc)
  have h11 : (φ (Q.toVec (κ y, c)), Q.vec c) = y :=
    Prod.ext ((congrArg (fun q => φ (κ y, q)) hcy).trans h6) hcy
  -- the derivative in the charts is invertible
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    (fderiv ℝ (inCharts κ φ' g) y).toLinearMap ∘ₗ .inl ℝ (Fin 3 → ℝ) Q.Vec
  have hL : Function.Surjective L := fun u => by
    obtain ⟨a, -, ha⟩ := hf.exists_fderiv_eq (u := u) hc h2 (h3 hz) hW hW' hz h5
      ((h4 hz).mono fun y hy _ => hy) fun hz' => (h9 hz').elim
    rw [h11] at ha
    exact ⟨a, ha⟩
  have hL2 : L (Pi.single 2 1) ≠ 0 := fun h => by
    simpa using congrFun (LinearMap.injective_iff_surjective.2 hL (h.trans (map_zero L).symm)) 2
  -- only its third coordinate varies along the line
  have hy : (Function.update y.1 2 (y.1 2), y.2) = y := Prod.ext (Function.update_eq_self _ _) rfl
  have h12 : HasDerivAt (fun s => inCharts κ φ' g (Function.update y.1 2 s, y.2))
      (L (Pi.single 2 1)) (y.1 2) :=
    HasFDerivAt.comp_hasDerivAt (y.1 2) (l := inCharts κ φ' g) (l' := fderiv ℝ (inCharts κ φ' g) y)
      (hy.symm ▸ (hFy.differentiableAt (by simp)).hasFDerivAt)
      ((hasDerivAt_update y.1 2 (y.1 2)).prodMk (hasDerivAt_const (y.1 2) y.2))
  have h13 : ∀ᶠ s in 𝓝 (y.1 2), inCharts κ φ' g (Function.update y.1 2 s, y.2) 0 = y.1 0 ∧
      inCharts κ φ' g (Function.update y.1 2 s, y.2) 1 = y.1 1 := by
    have hu : Tendsto (fun s => (Function.update y.1 2 s, y.2)) (𝓝 (y.1 2)) (𝓝 y) :=
      ((continuous_const.update 2 continuous_id).prodMk continuous_const).tendsto' _ _ hy
    have hm' : y.1 2 ∉ m.2 := fun hm' => h10 <| h2.mem_wall.self_of_nhds.2 ⟨hz, by
      rwa [show φ (Q.toVec (κ y, c)) = y.1 from congrArg Prod.fst h11]⟩
    filter_upwards [hu.eventually h1,
      FramedFamily.eventually_mem_wallModels h.mem_wallModels hm hm'] with s h14 h15
    obtain ⟨-, h16, h17⟩ := (h14.2 c hc hcy).2 (by simpa using h15.1)
    exact ⟨h16.trans (by simp), h17.trans (by simp)⟩
  have h14 := hasDerivAt_pi.1 h12
  refine ⟨_, fun h2 => hL2 (funext fun i => ?_), h14 2⟩
  fin_cases i
  · exact (h14 0).unique ((hasDerivAt_const _ (y.1 0)).congr_of_eventuallyEq
      (h13.mono fun s hs => hs.1))
  · exact (h14 1).unique ((hasDerivAt_const _ (y.1 1)).congr_of_eventuallyEq
      (h13.mono fun s hs => hs.2))
  · exact h2

/-- In a chart in which a link map keeps the first two coordinates, the side of a wall on which the
image of a point lies depends only on the side of a surface on which the point lies, if the map is a
fibre bundle over the wall. -/
theorem IsLinkMap.exists_sign_eq (hf : W.IsLinkMap W' id C f) (hW : W.wall ⊆ W.space)
    (hW' : W'.wall ⊆ W'.space) (h : (W.withFrame 0).IsChartAt C w m φ κ)
    (h' : (W'.withFrame 0).IsChartAt C (f w, w.2) m' φ' κ') (hw : w ∈ W.space)
    (hww : (f w, w.2) ∈ W'.wall) (hw0 : φ (Q.toVec w) 2 = 0) (hm : w ∉ W.wall → m = (univ, ∅))
    (hg : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ g v)
    (hfg : ∀ᶠ y in 𝓝[W.space] w, f y = g (Q.toVec y))
    (hφ : ∀ᶠ z in 𝓝[W.space] w, φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧
      φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1) (hfs : Q.IsSmoothOn f W.space)
    (hc : ((W.withFrame 0).fibres f).IsFibreBundle W'.wall) :
    ∃ (p : SignType → SignType) (s : (Fin 3 → ℝ) × Q.Vec → ℝ),
      (∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ s y) ∧
        s (φ (Q.toVec w), Q.vec w.2) = 0 ∧ (∀ y t, s (Function.update y.1 2 t, y.2) = s y) ∧
          (w ∈ W.wall → s = 0) ∧ ∀ᶠ z in 𝓝[W.space] w,
            SignType.sign (φ' (Q.toVec (f z, z.2)) 2) =
              p (SignType.sign (φ (Q.toVec z) 2 - s (φ (Q.toVec z), Q.vec z.2))) := by
  set b₀ : Q.Points W'.dim := (f w, w.2)
  -- the point of the chart over a point of the wall, at a height
  let β : Q.Points W'.dim × ℝ → (Fin 3 → ℝ) × Q.Vec := fun z =>
    (![φ' (Q.toVec z.1) 0, φ' (Q.toVec z.1) 1, z.2], Q.vec z.1.2)
  let k : Q.Points W'.dim × ℝ → Q.Points W.dim := fun z => (κ (β z), z.1.2)
  have hx₀ : β (b₀, 0) = (φ (Q.toVec w), Q.vec w.2) := by
    have h1 := hφ.self_of_nhdsWithin hw
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i
    exacts [h1.1.symm, h1.2.symm, hw0.symm]
  have hβc : ∀ t, ContinuousAt β (b₀, t) := fun t => by
    have h1 : ContinuousAt (fun z : Q.Points W'.dim × ℝ => φ' (Q.toVec z.1)) (b₀, t) :=
      h'.contDiffAt.self_of_nhds.continuousAt.comp (f := fun z : Q.Points W'.dim × ℝ => Q.toVec z.1)
        (Q.continuous_toVec.comp continuous_fst).continuousAt
    refine (continuousAt_pi.2 fun i => ?_).prodMk (Q.continuous_vec.comp
      (continuous_snd.comp continuous_fst)).continuousAt
    fin_cases i
    exacts [continuousAt_pi.1 h1 0, continuousAt_pi.1 h1 1, continuousAt_snd]
  have hβ : Tendsto β (𝓝[W'.wall] b₀ ×ˢ 𝓝 0) (𝓝 (φ (Q.toVec w), Q.vec w.2)) := by
    rw [← hx₀]
    exact (hβc 0).tendsto.mono_left ((Filter.prod_mono_left _ nhdsWithin_le_nhds).trans
      nhds_prod_eq.ge)
  have hk : Tendsto k (𝓝[W'.wall] b₀ ×ˢ 𝓝 0) (𝓝 w) := by
    have h1 : ∀ z, (κ (β z), Q.retract (β z).2) = k z := fun z => Prod.ext rfl (Q.retract_vec z.1.2)
    exact ((tendsto_chart h hw).comp hβ).congr h1
  -- the points of the wall
  have hm0 := eventually_mem_wall_iff h' hww
  have hS : ∀ᶠ b in 𝓝[W'.wall] b₀, b.2 ∈ C ∧ φ' (Q.toVec b) 2 = 0 ∧
      κ' (φ' (Q.toVec b), Q.vec b.2) = b.1 := by
    filter_upwards [nhdsWithin_le_nhds hm0, nhdsWithin_le_nhds h'.mem_space, self_mem_nhdsWithin]
      with b h1 h2 hb
    have h3 := h2.1 (hW' hb)
    exact ⟨h3.1, (h1 (hW' hb)).1 hb, h3.2.2⟩
  have hfw : Tendsto (fun z => (f z, z.2)) (𝓝[W.space] w) (𝓝 b₀) :=
    (hfs.continuousOn w hw).tendsto.prodMk_nhds continuous_snd.continuousWithinAt
  have hwall : ∀ᶠ z in 𝓝[W.space] w, (f z, z.2) ∈ W'.wall ↔ φ' (Q.toVec (f z, z.2)) 2 = 0 := by
    filter_upwards [hfw.eventually hm0, self_mem_nhdsWithin, nhdsWithin_le_nhds h.mem_space]
      with z h1 hz h2
    exact h1 (hf.mapsTo z hz (h2.1 hz).1)
  -- the points over the wall
  let R : Set (Q.Points W.dim) := {y ∈ W.space | (f y, y.2) ∈ W'.wall}
  have hkW : ∀ᶠ z in 𝓝[W'.wall] b₀ ×ˢ 𝓝 0, (k z ∈ W.space ↔ z.2 ∈ m.1) ∧
      φ (Q.toVec (k z)) 2 = z.2 ∧ (z.2 ∈ m.1 → (k z ∈ R ↔ inCharts κ φ' g (β z) 2 = 0) ∧
        (k z ∈ R → (f (k z), (k z).2) = z.1)) := by
    filter_upwards [hβ.eventually (eventually_inCharts h hw hfg hφ), hS.prod_inl _,
      hk.eventually (eventually_nhdsWithin_iff.1 hwall),
      hk.eventually (eventually_nhdsWithin_iff.1 (hfw.eventually h'.mem_space))]
      with z ⟨h1, h2⟩ h3 h4 h5
    obtain ⟨h2, h6⟩ := h2 z.1.2 h3.1 rfl
    refine ⟨h2, congrFun h1 2, fun hz => ?_⟩
    obtain ⟨h7, h8, h9⟩ := h6 hz
    have hkz : k z ∈ W.space := h2.2 hz
    have h10 : k z ∈ R ↔ inCharts κ φ' g (β z) 2 = 0 := by
      rw [h7]
      exact (and_iff_right hkz).trans (h4 hkz)
    refine ⟨h10, fun hR => Prod.ext ?_ rfl⟩
    have h11 : φ' (Q.toVec (f (k z), z.1.2)) = φ' (Q.toVec z.1) := by
      rw [← h7]
      funext i
      fin_cases i
      exacts [h8, h9, (h10.1 hR).trans h3.2.1.symm]
    have h12 := ((h5 hkz).1 (hW' hR.2)).2.2
    exact h12.symm.trans ((congrArg (fun y => κ' (y, Q.vec z.1.2)) h11).trans h3.2.2)
  have hmo : m.1.OrdConnected := by
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl <;> infer_instance
  have hF := eventually_contDiffAt_inCharts h h' hw hg (hfg.self_of_nhdsWithin hw)
  have hβu : ∀ z s, (Function.update (β z).1 2 s, (β z).2) = β (z.1, s) := fun z s =>
    Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
  have hFc : ∀ᶠ z in 𝓝[W'.wall] b₀ ×ˢ 𝓝 0,
      ContinuousAt (fun t => inCharts κ φ' g (β (z.1, t)) 2) z.2 := by
    filter_upwards [hβ.eventually hF] with z hz
    have h1 : ContinuousAt (fun t => β (z.1, t)) z.2 :=
      (((continuous_const.update 2 continuous_id).prodMk continuous_const).congr
        (hβu z)).continuousAt
    exact continuousAt_pi.1 (hz.continuousAt.comp (f := fun t => β (z.1, t)) h1) 2
  have hord : ∃ O ∈ 𝓝[W'.wall] b₀ ×ˢ 𝓝 (0 : ℝ), ∀ c t₁ t₂, (c, t₁) ∈ k ⁻¹' R ∩ O →
      (c, t₂) ∈ k ⁻¹' R ∩ O → ∀ t ∈ Icc t₁ t₂, (c, t) ∈ k ⁻¹' R := by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 ((hkW.and (hFc.and (hS.prod_inl _))).and
      (hβ.eventually (hf.eventually_hasDerivAt hW hW' h h' hw hg hfg hφ)))
    obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.1 hv
    refine ⟨u ×ˢ Metric.ball 0 δ, prod_mem_prod hu (Metric.ball_mem_nhds _ hδ),
      fun c t₁ t₂ h₁ h₂ t ht => ?_⟩
    have hb : ∀ s ∈ Icc t₁ t₂, (c, s) ∈ u ×ˢ v := fun s hs =>
      mk_mem_prod h₁.2.1 (hv ((convex_ball (0 : ℝ) δ).ordConnected.out h₁.2.2 h₂.2.2 hs))
    have ht12 := ht.1.trans ht.2
    obtain ⟨⟨⟨a1, -, a2⟩, -⟩, -⟩ := huv (hb t₁ (left_mem_Icc.2 ht12))
    obtain ⟨⟨⟨b1, -, b2⟩, -⟩, -⟩ := huv (hb t₂ (right_mem_Icc.2 ht12))
    have hm₁ : ∀ s ∈ Icc t₁ t₂, s ∈ m.1 := fun s hs => hmo.out (a1.1 h₁.1.1) (b1.1 h₂.1.1) hs
    have h0 := eq_zero_of_hasDerivAt_ne_zero (h := fun s => inCharts κ φ' g (β (c, s)) 2)
      (fun s hs => (huv (hb s hs)).1.2.1.continuousWithinAt)
      ((a2 (a1.1 h₁.1.1)).1.1 h₁.1) ((b2 (b1.1 h₂.1.1)).1.1 h₂.1) (fun s hs hs0 => by
        have hs' := Ioo_subset_Icc_self hs
        obtain ⟨d, hd, hd'⟩ := (huv (hb s hs')).2 c.2 (huv (hb s hs')).1.2.2.1 rfl (hm₁ s hs') hs0
        exact ⟨d, hd, by simpa only [hβu] using (show HasDerivAt _ d s from hd')⟩) ht
    exact ((huv (hb t ht)).1.1.2.2 (hm₁ t ht)).1.2 h0
  obtain ⟨O, hO, hOS, τ, σ, hτs, hτ, hσ⟩ := hc.exists_sections hfs hww
  have hσc : ∀ e ∈ W.space, (f e, e.2) = b₀ → ContinuousWithinAt (σ e) W'.wall b₀ :=
    fun e he heb => by
      obtain ⟨-, -, g, hg, hgσ⟩ := hσ e he heb
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hgσ (hgσ.self_of_nhdsWithin hww)
      exact (ContinuousAt.comp (f := Q.toVec) hg.self_of_nhds.continuousAt
        Q.continuous_toVec.continuousAt).continuousWithinAt.prodMk
          continuous_snd.continuousWithinAt
  have hk1 : ∀ᶠ y in 𝓝[W.space] w, k ((f y, y.2), φ (Q.toVec y) 2) = y := by
    filter_upwards [hφ, nhdsWithin_le_nhds h.mem_space, self_mem_nhdsWithin] with y h1 h2 hy
    have h3 : β ((f y, y.2), φ (Q.toVec y) 2) = (φ (Q.toVec y), Q.vec y.2) := by
      refine Prod.ext (funext fun i => ?_) rfl
      fin_cases i
      exacts [h1.1.symm, h1.2.symm, rfl]
    exact Prod.ext ((congrArg κ h3).trans (h2.1 hy).2.2) rfl
  have H := exists_eventually_mem_iff_of_arcs (R := R) (S := W'.wall) (O := O) (x := w)
    (p := fun y => (f y, y.2)) (t := fun y => φ (Q.toVec y) 2) (k := k) (τ := fun y => (τ y, b₀.2))
    (σ := σ) ⟨hw, hww⟩ hww hw0 ?_ hk ?_ (hk1.filter_mono (nhdsWithin_mono w fun y hy => hy.1)) ?_ hO
    ((hτs.continuousOn.prodMk continuousOn_const).mono fun y hy => ⟨hy.1.1, hy.2⟩) ?_ ?_ hord
  · obtain ⟨r, r', H⟩ := H
    obtain ⟨hσw, hσO, s, hs, hσs⟩ := hσ w hw rfl
    have hσt : Tendsto (σ w) (𝓝[W'.wall] b₀) (𝓝[W.space] w) := by
      have h1 := (hσc w hw rfl).tendsto
      rw [hσw] at h1
      exact tendsto_nhdsWithin_iff.2 ⟨h1, mem_of_superset hO fun c hc => (hσO c hc).1⟩
    have hσwall : w ∈ W.wall → ∀ᶠ b in 𝓝[W'.wall] b₀, φ (Q.toVec (σ w b)) 2 = 0 := fun hwW => by
      filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin hσt).eventually h.mem_wall, hO]
        with b h1 hb
      exact subset_zero_of_mem_wallModels h.mem_wallModels (h1.1 ((hσO b hb).2.2.2.2 hwW)).2
    obtain ⟨p, hp⟩ := exists_sign_eq_of_section (l := 𝓝[W'.wall] b₀) (e₀ := b₀) (m := m.1)
      (h := fun z => inCharts κ φ' g (β z) 2) (σ := fun b => φ (Q.toVec (σ w b)) 2) (r := r)
      (r' := r') (pure_le_nhdsWithin hww) hmo ((congrArg (fun y => φ (Q.toVec y) 2) hσw).trans hw0)
      ((em (w ∈ W.wall)).symm.imp (fun hwW => congrArg Prod.fst (hm hwW)) hσwall)
      (by
        filter_upwards [H, hkW, (hσt.eventually hk1).prod_inl _, Eventually.prod_inl hO _]
          with z h1 ⟨_, _, h2⟩ h3 hz hzm
        obtain ⟨h2, -⟩ := h2 hzm
        refine ⟨fun hlt => h2.symm.trans (h1.1 hlt), fun hlt => h2.symm.trans (h1.2 hlt),
          fun heq => h2.1 ?_⟩
        obtain ⟨h4, h5, -⟩ := hσO z.1 hz
        rw [h5, ← heq] at h3
        have h6 : k z = σ w z.1 := h3
        rw [h6]
        exact ⟨h4, by rw [h5]; exact hOS hz⟩)
      (hFc.mono fun z hz _ => hz.continuousWithinAt)
      (by
        have h1 : Tendsto (fun t => β (b₀, t)) (𝓝 0) (𝓝 (φ (Q.toVec w), Q.vec w.2)) :=
          (((continuous_const.update 2 continuous_id).prodMk continuous_const).congr
            (hβu (b₀, 0))).tendsto' 0 _ hx₀
        filter_upwards [h1.eventually hF] with t ht _
        have h2 : ContinuousAt (fun b => β (b, t)) b₀ :=
          (hβc t).comp (f := fun b => (b, t)) (Continuous.prodMk_left t).continuousAt
        exact Tendsto.mono_left
          (continuousAt_pi.1 (ht.continuousAt.comp (f := fun b => β (b, t)) h2) 2)
            nhdsWithin_le_nhds)
    -- the point of the wall with the same first two coordinates as the image
    let Y : (Fin 3 → ℝ) × Q.Vec → (Fin 3 → ℝ) × Q.Vec := fun y => (![y.1 0, y.1 1, 0], y.2)
    have hY : ContDiff ℝ ∞ Y := by
      refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd
      fin_cases i <;> dsimp <;> fun_prop
    have hYw : Y (φ (Q.toVec w), Q.vec w.2) = (φ' (Q.toVec b₀), Q.vec w.2) := by
      have h1 := hφ.self_of_nhdsWithin hw
      refine Prod.ext (funext fun i => ?_) rfl
      fin_cases i
      exacts [h1.1, h1.2, (hS.self_of_nhdsWithin hww).2.1.symm]
    have hYt : Tendsto Y (𝓝 (φ (Q.toVec w), Q.vec w.2)) (𝓝 (φ' (Q.toVec b₀), Q.vec w.2)) :=
      hYw ▸ hY.continuous.tendsto _
    let y' : Q.Points W.dim → (Fin 3 → ℝ) × Q.Vec := fun z => Y (φ (Q.toVec z), Q.vec z.2)
    have hy' : Tendsto y' (𝓝 w) (𝓝 (φ' (Q.toVec b₀), Q.vec w.2)) := hYt.comp h.continuousAt
    let b : Q.Points W.dim → Q.Points W'.dim := fun z => (κ' (y' z), z.2)
    have hb1 : ∀ᶠ z in 𝓝[W.space] w, φ' (Q.toVec (b z)) = (y' z).1 :=
      nhdsWithin_le_nhds (hy'.eventually h'.left_inv)
    have hb : Tendsto b (𝓝[W.space] w) (𝓝[W'.wall] b₀) := by
      have h1 : Tendsto b (𝓝 w) (𝓝 b₀) := by
        have h1 := h'.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp hy'
        rw [(hS.self_of_nhdsWithin hww).2.2] at h1
        exact h1.prodMk_nhds (continuous_snd.tendsto w)
      refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
      have hm1 := (h'.mem_space.self_of_nhds.1 (hW' hww)).2.1
      rw [(hS.self_of_nhdsWithin hww).2.1] at hm1
      filter_upwards [hb1, nhdsWithin_le_nhds (h1.eventually h'.mem_space),
        nhdsWithin_le_nhds (h1.eventually hm0), nhdsWithin_le_nhds h.mem_space,
        self_mem_nhdsWithin] with z h2 h3 h4 h5 hz
      rw [h2] at h3 h4
      exact (h4 (h3.2 ⟨(h5.1 hz).1, hm1, rfl⟩)).2 rfl
    have hsw : (s (Q.toVec b₀), Q.vec w.2) = Q.toVec w :=
      congrArg Q.toVec ((hσs.self_of_nhdsWithin hww).symm.trans hσw)
    have key : ∀ᶠ z in 𝓝[W.space] w, SignType.sign (φ' (Q.toVec (f z, z.2)) 2) =
        p (SignType.sign (φ (Q.toVec z) 2 - φ (Q.toVec (σ w (b z))) 2)) := by
      have h1 : Tendsto (fun z => φ (Q.toVec z) 2) (𝓝[W.space] w) (𝓝 0) := by
        rw [← hw0]
        exact Tendsto.mono_left (continuousAt_pi.1 (ContinuousAt.comp (f := Q.toVec)
          h.contDiffAt.self_of_nhds.continuousAt Q.continuous_toVec.continuousAt) 2)
            nhdsWithin_le_nhds
      filter_upwards [(hb.prodMk h1).eventually hp, hb1, nhdsWithin_le_nhds h.mem_space, hfg,
        self_mem_nhdsWithin] with z h2 h3 h4 h5 hz
      have h6 : β (b z, φ (Q.toVec z) 2) = (φ (Q.toVec z), Q.vec z.2) := by
        refine Prod.ext (funext fun i => ?_) rfl
        fin_cases i
        exacts [congrFun h3 0, congrFun h3 1, rfl]
      have h7 : inCharts κ φ' g (φ (Q.toVec z), Q.vec z.2) = φ' (Q.toVec (f z, z.2)) := by
        rw [inCharts, (h4.1 hz).2.2, h5]
        rfl
      rw [← h7, ← h6]
      exact h2 (h4.1 hz).2.1
    by_cases hwW : w ∈ W.wall
    · refine ⟨p, 0, .of_forall fun _ => contDiffAt_const, rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
      filter_upwards [key, hb.eventually (hσwall hwW)] with z h1 h2
      rw [h1, h2]
      rfl
    · have h1 : Tendsto (fun y => (κ' (Y y), y.2)) (𝓝 (φ (Q.toVec w), Q.vec w.2))
          (𝓝 (Q.toVec b₀)) := by
        have h1 := h'.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp hYt
        rw [(hS.self_of_nhdsWithin hww).2.2] at h1
        exact h1.prodMk_nhds (continuous_snd.tendsto _)
      have h2 : Tendsto (fun v => (s v, v.2)) (𝓝 (Q.toVec b₀)) (𝓝 (Q.toVec w)) := by
        rw [← hsw]
        exact hs.self_of_nhds.continuousAt.tendsto.prodMk_nhds (continuous_snd.tendsto _)
      refine ⟨p, fun y => φ (s (κ' (Y y), y.2), y.2) 2, ?_, ?_, fun y t => ?_,
        fun h => (hwW h).elim, ?_⟩
      · filter_upwards [hYt.eventually h'.contDiffAt_symm, h1.eventually hs,
          (h2.comp h1).eventually h.contDiffAt] with y h3 h4 h5
        have h6 : ContDiffAt ℝ ∞ (fun y => (κ' (Y y), y.2)) y :=
          (ContDiffAt.comp y h3 hY.contDiffAt).prodMk contDiffAt_snd
        exact contDiffAt_pi.1 (ContDiffAt.comp y (g := φ) (f := fun y => (s (κ' (Y y), y.2), y.2))
          h5 ((ContDiffAt.comp (g := s) y h4 h6).prodMk contDiffAt_snd)) 2
      · change φ (s (κ' (Y (φ (Q.toVec w), Q.vec w.2)), Q.vec w.2), Q.vec w.2) 2 = 0
        rw [hYw, (hS.self_of_nhdsWithin hww).2.2]
        exact (congrArg (fun v => φ v 2) hsw).trans hw0
      · rfl
      · filter_upwards [key, hb.eventually hσs] with z h3 h4
        rw [h3, h4]
        rfl
  · filter_upwards [(Q.continuous_toVec.tendsto w).eventually h.contDiffAt] with y hy
    exact continuousAt_pi.1 (ContinuousAt.comp (f := Q.toVec) hy.continuousAt
      Q.continuous_toVec.continuousAt) 2
  · filter_upwards [hβ.eventually h.contDiffAt_symm] with z hz
    have h1 : ContinuousAt (fun t => β (z.1, t)) z.2 :=
      (((continuous_const.update 2 continuous_id).prodMk continuous_const).congr
        (hβu z)).continuousAt
    exact (hz.continuousAt.comp (f := fun t => β (z.1, t)) h1).prodMk continuousAt_const
  · filter_upwards [hkW] with z ⟨h1, h2, h3⟩ hz
    exact ⟨(h3 (h1.1 hz.1)).2 hz, h2⟩
  · intro y hy hyO
    obtain ⟨h1, h2, h3⟩ := hτ y hy.1 hyO
    have h4 : (f (τ y, b₀.2), b₀.2) = b₀ := Prod.ext h2 rfl
    exact ⟨⟨h1, h4 ▸ hww⟩, h4, h3⟩
  · intro e he heb
    obtain ⟨h1, h2, -⟩ := hσ e he.1 heb
    refine ⟨h1, hσc e he.1 heb, fun c hc => ?_⟩
    obtain ⟨h3, h4, h5, -⟩ := h2 c hc
    exact ⟨⟨h3, by rw [h4]; exact hOS hc⟩, h4, Prod.ext h5 (congrArg Prod.snd heb).symm⟩

/-- **Over a wall a link map that is a fibre bundle is a fold**: there is a chart in which it keeps
the first two coordinates, and the side of the wall on which the image of a point lies depends only
on the side of a surface on which the point lies. -/
theorem IsLinkMap.exists_fold_chart [FiniteDimensional ℝ Q.Vec] (hf : W.IsLinkMap W' id C f)
    (hW : W.IsManifold C) (hW' : W'.IsManifold C) (hfs : Q.IsSmoothOn f W.space) (hw : w ∈ W.space)
    (hww : (f w, w.2) ∈ W'.wall) (h' : (W'.withFrame 0).IsChartAt C (f w, w.2) m' φ' κ')
    (hc : ((W.withFrame 0).fibres f).IsFibreBundle {z | (z.1, z.2) ∈ W'.wall ∧ z.2 ∈ C}) :
    ∃ m φ κ, ∃ e : SignType → SignType, (W.withFrame 0).IsChartAt C w m φ κ ∧
      φ (Q.toVec w) 2 = 0 ∧ ∀ᶠ z in 𝓝[W.space] w,
        φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧ φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1 ∧
          SignType.sign (φ' (Q.toVec (f z, z.2)) 2) = e (SignType.sign (φ (Q.toVec z) 2)) := by
  obtain ⟨g, hg, hfg⟩ := hfs w hw
  obtain ⟨m, φ, κ, h, h0, hm, hφ⟩ := hf.exists_isChartAt hW hW'.subset hw h' hg hfg
  have hc' : {z : ((ParameterSpace.cube W'.dim).prod Q).Point | (z.1, z.2) ∈ W'.wall ∧ z.2 ∈ C} =
      W'.wall := Set.ext fun z => ⟨fun h => h.1, fun h =>
    have ⟨_, _, _, h'⟩ := hW'.exists_isChartAt z (hW'.subset h)
    ⟨h, (h'.mem_space.self_of_nhds.1 (hW'.subset h)).1⟩⟩
  obtain ⟨p, s, hs, hs0, hs2, hsw, hp⟩ := hf.exists_sign_eq hW.subset hW'.subset h h' hw hww h0 hm
    hg hfg hφ hfs (hc' ▸ hc)
  by_cases hwW : w ∈ W.wall
  · refine ⟨m, φ, κ, p, h, h0, ?_⟩
    filter_upwards [hφ, hp] with z h1 h2
    rw [hsw hwW, Pi.zero_apply, sub_zero] at h2
    exact ⟨h1.1, h1.2, h2⟩
  · obtain rfl := hm hwW
    obtain ⟨κ₁, h₁⟩ := exists_shear h hs (fderiv_single_eq_zero
      (hs.self_of_nhds.differentiableAt (by simp)) fun t => hs2 _ t) (.inl rfl)
    refine ⟨_, _, κ₁, p, h₁, ?_, ?_⟩
    · change φ (Q.toVec w) 2 - s (φ (Q.toVec w), Q.vec w.2) = 0
      rw [h0, hs0, sub_zero]
    · filter_upwards [hφ, hp] with z h1 h2
      exact ⟨h1.1, h1.2, h2⟩

end HigherFusion.WalledFamily

end
