/-
The analytic model of a split diagram represents the bordered manifold.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Splitting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.Coorientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.EndOrientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.OpenBicollar
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.OpenCollarSmoothing
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.Topology.LocalDegreeFibred

/-!
# The model represents the manifold

A topological splitting along the punctured surface of a diagram has a bicollar, which a motion
fixed on the boundary makes smooth along the surface.  The moved splitting shows that the analytic
model of the diagram represents the bordered manifold: the turn is linear, and the surface is
cooriented as the end at the marked circle gives the collar the sign one.

## Main results

* `FloerTheory.BorderedUniqueness.IsTopologicalSplitting.map`: splittings follow homeomorphisms
  fixed on the boundary.
* `FloerTheory.BorderedUniqueness.IsModel.represents`: the model represents the manifold.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function TopologicalSpace BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle directions)
open BorderedFloer.AnalyticDiagramTest renaming rotation → eighthTurn

noncomputable section

namespace FloerTheory.BorderedUniqueness

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M} {φ : ℝ × ℝ → M} {g : ℕ}
  {S : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {c₀ : OpenPartialHomeomorph S ℂ} {e : S → M} {Hα Hβ : Set M}

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A homeomorphism that fixes the parametrised boundary fixes any set in it. -/
private theorem image_parametrisation (T : M ≃ₜ M)
    (hT : ∀ z, T (torusParametrisation φ z) = torusParametrisation φ z)
    (A : Set torusCircle.Surface) :
    T '' (torusParametrisation φ '' A) = torusParametrisation φ '' A := by
  rw [image_image]
  exact image_congr fun z _ => hT z

/-- **A splitting follows a homeomorphism that fixes the boundary.** -/
theorem IsTopologicalSplitting.map (hs : IsTopologicalSplitting φ S a b l c₀ e Hα Hβ)
    (ho : IsBorderedManifold torusCircle o (torusParametrisation φ))
    (hrange : range φ = (𝓡∂ 3).boundary M) (T : M ≃ₜ M)
    (hT : ∀ y ∈ (𝓡∂ 3).boundary M, T y = y) :
    IsTopologicalSplitting φ S a b l c₀ (T ∘ e) (T '' Hα) (T '' Hβ) := by
  have hψ : ∀ z, T (torusParametrisation φ z) = torusParametrisation φ z := fun z =>
    hT _ (ho.isEmbedding_boundary.2 ▸ mem_range_self z)
  have hpart : ∀ A : Set M, T '' A ∩ range φ = A ∩ range φ := fun A => by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      rw [hrange] at hy
      have : T x = x := T.injective (hT _ hy)
      rw [this] at hy ⊢
      exact ⟨hx, hrange ▸ hy⟩
    · rintro ⟨hy, hb⟩
      exact ⟨⟨y, hy, hT y (hrange ▸ hb)⟩, hb⟩
  have hmem : ∀ (A : Set M) (D : Set torusCircle.Surface) (x : M),
      T x ∈ T '' A ∪ torusParametrisation φ '' D ↔ x ∈ A ∪ torusParametrisation φ '' D :=
    fun A D x => by
      rw [← image_parametrisation T hψ D, ← image_union, T.injective.mem_set_image,
        image_parametrisation T hψ D]
  have himage : ∀ P : Set S, (T ∘ e) '' P = T '' (e '' P) := fun P => image_comp T e P
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, fun j => ?_, fun i => ?_, fun s => ?_,
    hs.lower_connected⟩
  · by_contra h
    have hb : T (e x) ∈ (𝓡∂ 3).boundary M :=
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 h
    have h' : T (e x) = e x := T.injective (hT _ hb)
    exact h (by
      show (𝓡∂ 3).IsInteriorPoint (T (e x))
      rw [h']; exact hs.isInteriorPoint x hx)
  · exact T.isEmbedding.comp hs.isEmbedding
  · refine (T.continuous.comp_continuousOn hs.continuousOn_end).congr fun v _ => ?_
    by_cases h : v.2 = 0
    · simp only [h, if_true, comp_apply, hψ]
    · simp only [h, if_false, comp_apply]
  · rw [← image_union, hs.union_eq_univ, image_univ, T.surjective.range_eq]
  · rw [← image_inter T.injective, hs.inter_eq, image_union, himage, ← range_comp]
    congr 1
    exact congrArg range (funext fun t => hψ _)
  · rw [hpart]; exact hs.inter_boundary.1
  · rw [hpart]; exact hs.inter_boundary.2
  · obtain ⟨f, hf⟩ := hs.upper_handlebody
    refine ⟨(T.image Hβ).symm.trans f, fun y => ?_⟩
    have hy : (y : M) = T ((T.image Hβ).symm y : M) :=
      (congrArg Subtype.val ((T.image Hβ).apply_symm_apply y)).symm
    rw [hy, hmem]
    exact hf _
  · obtain ⟨f, hf⟩ := hs.lower_handlebody
    refine ⟨(T.image Hα).symm.trans f, fun y => ?_⟩
    have hy : (y : M) = T ((T.image Hα).symm y : M) :=
      (congrArg Subtype.val ((T.image Hα).apply_symm_apply y)).symm
    rw [hy, hmem]
    exact hf _
  · obtain ⟨F, hF, hFr, hFb, hFc⟩ := hs.upper_disc j
    refine ⟨T ∘ F, T.isEmbedding.comp hF, ?_, fun z => (hmem _ _ _).trans (hFb z), ?_⟩
    · rw [range_comp]; exact image_mono hFr
    · rw [image_comp, hFc, himage]
  · obtain ⟨F, hF, hFr, hFb, hFc⟩ := hs.lower_disc i
    refine ⟨T ∘ F, T.isEmbedding.comp hF, ?_, fun z => (hmem _ _ _).trans (hFb z), ?_⟩
    · rw [range_comp]; exact image_mono hFr
    · rw [image_comp, hFc, himage]
  · obtain ⟨F, hF, hFr, hFb, hFc⟩ := hs.loop_disc s
    refine ⟨T ∘ F, T.isEmbedding.comp hF, ?_, fun z => (hmem _ _ _).trans (hFb z), ?_⟩
    · rw [range_comp]; exact image_mono hFr
    · rw [image_comp, hFc, image_union, himage, image_parametrisation T hψ]

/-- The end of the model, in turn and height. -/
private def endPolar (H : AnalyticBorderedDiagram torusCircle) (z : ℂ) : H.Surface :=
  H.endChart.symm ((z.im : ℂ) * Complex.exp (((-(2 * π) * z.re : ℝ) : ℂ) * Complex.I))

/-- The turn and height in the plane of the chart. -/
private def polarCoord (z : ℂ) : ℂ :=
  (z.im : ℂ) * Complex.exp (((-(2 * π) * z.re : ℝ) : ℂ) * Complex.I)

/-- The logarithm of the height. -/
private def logHeight (z : ℂ) : ℂ := (⟨z.re, Real.log z.im / (2 * π)⟩ : ℂ)

private theorem isOrientationPreservingAt_polarCoord {z : ℂ} (hz : 0 < z.im) :
    IsOrientationPreservingAt polarCoord z := by
  -- an exponential after the logarithm of the height
  have hlog : IsOrientationPreservingAt (fun h : ℝ => Real.log h / (2 * π)) z.im := by
    refine isOrientationPreservingAt_of_hasFDerivAt
      ((Real.hasDerivAt_log hz.ne').div_const (2 * π)).hasFDerivAt ?_ ?_
    · filter_upwards [eventually_gt_nhds hz] with h hh
      exact (Real.continuousAt_log hh.ne').div_const _
    · have : (0 : ℝ) < z.im⁻¹ / (2 * π) := by positivity
      simpa [ContinuousLinearMap.det, LinearMap.det_ring] using this
  have hfib := (IsOrientationPreservingAt.prodMap (isOrientationPreservingAt_id z.re) hlog).conj
    Complex.equivRealProdCLM.symm
  have hL : IsOrientationPreservingAt logHeight z := by
    have := hfib.congr (g' := logHeight) (Eventually.of_forall fun w => by
      simp [logHeight, Complex.ext_iff])
    rwa [show Complex.equivRealProdCLM.symm (z.re, z.im) = z from
      Complex.equivRealProdCLM.symm_apply_apply z] at this
  have hexp : IsOrientationPreservingAt (fun w : ℂ => Complex.exp (-(2 * π) * Complex.I * w))
      (logHeight z) :=
    Complex.isOrientationPreservingAt_of_hasDerivAt
      (((hasDerivAt_id (logHeight z)).const_mul (-(2 * π) * Complex.I)).cexp)
      (by simp [Real.pi_ne_zero])
      (Eventually.of_forall fun w => by fun_prop)
  refine (IsOrientationPreservingAt.comp (g := logHeight) hexp hL).congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  show Complex.exp (-(2 * π) * Complex.I * logHeight w) = polarCoord w
  rw [polarCoord, ← Real.exp_log hw, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  refine Complex.ext ?_ ?_ <;> simp [logHeight]
  field_simp

/-- The inverse of the chart at the end, read in a chart of the surface, preserves orientation. -/
private theorem isOrientationPreservingAt_endChart_symm {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) {w : ℂ} (hw : w ∈ H.endChart.target) :
    IsOrientationPreservingAt (fun z => chartAt ℂ (H.endChart.symm w) (H.endChart.symm z)) w := by
  obtain ⟨-, -, -, hd, hd'⟩ := H.endChart_spec
  set q := H.endChart.symm w
  set e := chartAt ℂ q
  have hq : q ∈ H.endChart.source := H.endChart.map_target hw
  have hdiff : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ (fun z => e (H.endChart.symm z)) z := by
    filter_upwards [H.endChart.open_target.mem_nhds hw,
      (H.endChart.continuousAt_symm hw).preimage_mem_nhds
        (e.open_source.mem_nhds (mem_chart_source ℂ q))] with z hz hze
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ q) hze).comp z
        (hd'.mdifferentiableAt (H.endChart.open_target.mem_nhds hz)))
  have hback : DifferentiableAt ℂ (fun z => H.endChart (e.symm z)) (e q) := by
    refine mdifferentiableAt_iff_differentiableAt.1
      ((MDifferentiableAt.comp (e q) ?_
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q) (mem_chart_target ℂ q))))
    rw [e.left_inv (mem_chart_source ℂ q)]
    exact hd.mdifferentiableAt (H.endChart.open_source.mem_nhds hq)
  have hid : (fun z => H.endChart (e.symm (e (H.endChart.symm z)))) =ᶠ[𝓝 w] id := by
    filter_upwards [H.endChart.open_target.mem_nhds hw,
      (H.endChart.continuousAt_symm hw).preimage_mem_nhds
        (e.open_source.mem_nhds (mem_chart_source ℂ q))] with z hz hze
    rw [e.left_inv hze, H.endChart.right_inv hz, id_eq]
  have hmul := ((hback.hasDerivAt.comp w hdiff.self_of_nhds.hasDerivAt).congr_of_eventuallyEq
    hid.symm).unique (hasDerivAt_id w)
  refine Complex.isOrientationPreservingAt_of_hasDerivAt hdiff.self_of_nhds.hasDerivAt
    (right_ne_zero_of_mul (hmul.trans_ne one_ne_zero))
    (hdiff.mono fun z hz => hz.continuousAt)

/-- The surface of a diagram without its puncture is connected. -/
private theorem isPreconnected_compl_puncture {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) : IsPreconnected ({H.puncture}ᶜ : Set H.Surface) := by
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  rw [compl_eq_univ_sdiff]
  refine Surface.isPreconnected_diff_singleton_of_isOpen isPreconnected_univ
    H.endChart.open_source hp (subset_univ _) ?_
  have hball : IsPreconnected ((fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Ioo 0 1 ×ˢ univ)) :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))
  convert hball.image H.endChart.symm (H.endChart.continuousOn_symm.mono ?_) using 1
  · ext x
    constructor
    · rintro ⟨hx, hxp⟩
      have hne : H.endChart x ≠ 0 := fun h =>
        hxp (H.endChart.injOn hx hp (h.trans hp0.symm))
      refine ⟨_, ⟨(‖H.endChart x‖, Complex.arg (H.endChart x)),
        ⟨⟨norm_pos_iff.2 hne, mem_ball_zero_iff.1 (htgt ▸ H.endChart.map_source hx)⟩, trivial⟩,
        Complex.norm_mul_exp_arg_mul_I _⟩, H.endChart.left_inv hx⟩
    · rintro ⟨_, ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩, rfl⟩
      have hm : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ H.endChart.target := by
        rw [htgt, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg hr.1.le]
        exact hr.2
      refine ⟨H.endChart.map_target hm, fun he => ?_⟩
      have := congrArg H.endChart (mem_singleton_iff.1 he)
      rw [H.endChart.right_inv hm, hp0] at this
      exact hr.1.ne' (by simpa [Complex.exp_ne_zero] using this)
  · rintro _ ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
    rw [htgt, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hr.1.le]
    exact hr.2

variable {H : AnalyticBorderedDiagram torusCircle} {hg : H.alphaCount = g}
  {Φ : H.Surface ≃ₜ S} {ρ : ℝ}

/-- **The model of a split diagram represents the bordered manifold.** -/
theorem IsModel.represents (hM : IsModel H hg Φ ρ a b l c₀)
    (ho : IsBorderedManifold torusCircle o (torusParametrisation φ))
    (hrange : range φ = (𝓡∂ 3).boundary M)
    (hs : IsTopologicalSplitting φ S a b l c₀ e Hα Hβ) :
    H.Represents o (torusParametrisation φ) := by
  classical
  have := ho.compactSpace
  have hψb : ∀ z, torusParametrisation φ z ∈ (𝓡∂ 3).boundary M := fun z =>
    ho.isEmbedding_boundary.2 ▸ mem_range_self z
  have hb : ∀ {y : M}, ¬ (𝓡∂ 3).IsInteriorPoint y ↔ y ∈ (𝓡∂ 3).boundary M :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).symm
  have hne : ∀ x, x ≠ H.puncture ↔ (Φ x : M) ≠ l 0 1 := fun x => not_congr
    ⟨fun h => h ▸ hM.puncture_eq, fun h => Φ.injective (Subtype.ext (h.trans hM.puncture_eq.symm))⟩
  -- the bicollar of the punctured surface
  have hcompact : ∀ {n : ℕ} {A : Set M}, (A ≃ₜ Manifold3.handlebody n) →
      CompactSpace A ∧ TopManifold.IsTopologicalManifold 3 A := fun {n A} f => by
    have : CompactSpace (Manifold3.handlebody n) :=
      isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody n)
    have : CompactSpace A := f.symm.compactSpace
    exact ⟨this, TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody f x⟩
  obtain ⟨fα, hfα⟩ := hs.lower_handlebody
  obtain ⟨fβ, hfβ⟩ := hs.upper_handlebody
  obtain ⟨_, hAm⟩ := hcompact fα
  obtain ⟨_, hBm⟩ := hcompact fβ
  have hbA : ∀ x : Hα, x ∈ TopManifold.boundary 3 Hα ↔
      (x : M) ∈ Hβ ∨ (x : M) ∉ (𝓡∂ 3).interior M := fun x => by
    rw [Manifold3.mem_boundary_iff_of_homeomorph_handlebody fα x, ← hfα, mem_union,
      ← hs.inter_boundary.1, hrange]
    exact or_congr Iff.rfl ⟨fun h => hb.2 h.2, fun h => ⟨x.2, hb.1 h⟩⟩
  have hbB : ∀ x : Hβ, x ∈ TopManifold.boundary 3 Hβ ↔
      (x : M) ∈ Hα ∨ (x : M) ∉ (𝓡∂ 3).interior M := fun x => by
    rw [Manifold3.mem_boundary_iff_of_homeomorph_handlebody fβ x, ← hfβ, mem_union,
      ← hs.inter_boundary.2, hrange]
    exact or_congr Iff.rfl ⟨fun h => hb.2 h.2, fun h => ⟨x.2, hb.1 h⟩⟩
  have hO : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  obtain ⟨κ, hκ, hκi, hκ0, hκA, hκB⟩ := exists_openBicollar hAm hBm hs.union_eq_univ hO hbA hbB
  -- the punctured model, with that surface
  let X : Opens H.Surface := ⟨{H.puncture}ᶜ, isOpen_compl_singleton⟩
  have hW : Hα ∩ Hβ ∩ (𝓡∂ 3).interior M = e '' {x : S | (x : M) ≠ l 0 1} := by
    have h1 : e '' {x : S | (x : M) ≠ l 0 1} ⊆ (𝓡∂ 3).interior M := by
      rintro _ ⟨x, hx, rfl⟩; exact hs.isInteriorPoint x hx
    rw [hs.inter_eq, union_inter_distrib_right, inter_eq_left.2 h1]
    refine union_eq_self_of_subset_right ?_
    rintro y ⟨⟨t, rfl⟩, hy⟩
    exact absurd hy (hb.2 (hψb _))
  let ΦX : X ≃ₜ {x : S | (x : M) ≠ l 0 1} := Φ.subtype fun x => hne x
  let θ : X ≃ₜ ↥(Hα ∩ Hβ ∩ (𝓡∂ 3).interior M) :=
    (ΦX.trans hs.isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr (by rw [hW, Set.range_domRestrict]))
  have hθ : ∀ x : X, (θ x : M) = e (Φ x) := fun x => rfl
  let c : X × ℝ → M := fun p => κ (θ p.1, p.2)
  have hc : Topology.IsOpenEmbedding c := hκ.comp (θ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  -- smoothed
  obtain ⟨u, hu, hu0, huc⟩ : ∃ u : X → ℝ, Continuous u ∧ (∀ x, u x ∈ Ioc (0 : ℝ) 1) ∧
      ∀ r, 0 < r → IsCompact {x | r ≤ u x} := by
    have := Manifold.metrizableSpace 𝓘(ℝ, ℂ) H.Surface
    let := TopologicalSpace.metrizableSpaceMetric H.Surface
    refine ⟨fun x => min 1 (dist (x : H.Surface) H.puncture),
      continuous_const.min (continuous_subtype_val.dist continuous_const),
      fun x => ⟨lt_min one_pos (dist_pos.2 x.2), min_le_left _ _⟩, fun r hr => ?_⟩
    refine X.2.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      (K := {y | r ≤ min 1 (dist y H.puncture)}) ?_ fun y hy => ⟨⟨y, fun h => ?_⟩, rfl⟩
    · exact (isClosed_le continuous_const
        (continuous_const.min (continuous_id.dist continuous_const))).isCompact
    · rw [mem_singleton_iff] at h
      have hy' : r ≤ min 1 (dist y H.puncture) := hy
      rw [h, dist_self, min_eq_right zero_le_one] at hy'
      linarith
  obtain ⟨T, hTout, hTd⟩ := exists_homeomorph_smooth_open_collar Complex.finrank_real_complex hu
    hu0 huc hc (range_subset_iff.2 fun p => hκi ⟨_, rfl⟩)
  have hT : ∀ y ∈ (𝓡∂ 3).boundary M, T y = y := fun y hy =>
    hTout y fun ⟨p, _, hp⟩ => hb.2 hy (hp ▸ hκi ⟨_, rfl⟩)
  have hs' := hs.map ho hrange T hT
  -- the collar on the model
  set e' : H.Surface → M := fun x => T (e (Φ x))
  let C : H.Surface × ℝ → M := fun p =>
    if h : p.1 ≠ H.puncture then T (c (⟨p.1, h⟩, p.2)) else e' p.1
  have hCX : ∀ (x : X) t, C ((x : H.Surface), t) = T (c (x, t)) := fun x t => dif_pos x.2
  have hC0 : ∀ x, x ≠ H.puncture → C (x, 0) = e' x := fun x hx => by
    rw [hCX ⟨x, hx⟩]
    show T (κ (θ _, 0)) = _
    rw [hκ0, hθ]
  have hCA : ∀ x, x ≠ H.puncture → ∀ t, C (x, t) ∈ T '' Hα ↔ t ≤ 0 := fun x hx t => by
    rw [hCX ⟨x, hx⟩, T.injective.mem_set_image]
    exact hκA _ _
  have hCB : ∀ x, x ≠ H.puncture → ∀ t, C (x, t) ∈ T '' Hβ ↔ 0 ≤ t := fun x hx t => by
    rw [hCX ⟨x, hx⟩, T.injective.mem_set_image]
    exact hκB _ _
  have hCint : ∀ x, x ≠ H.puncture → ∀ t, (𝓡∂ 3).IsInteriorPoint (C (x, t)) := fun x hx t => by
    by_contra h
    rw [hb, hCX ⟨x, hx⟩] at h
    have h' := T.injective (hT _ h)
    rw [h'] at h
    exact hb.2 h (hκi ⟨_, rfl⟩)
  have hCc : ContinuousOn C ({H.puncture}ᶜ ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (T.continuous.comp (hc.continuous.comp (((continuous_fst.comp
      continuous_subtype_val).subtype_mk fun p => p.2.1).prodMk
      (continuous_snd.comp continuous_subtype_val)))).congr fun p => (hCX ⟨_, p.2.1⟩ _).symm
  have hCi : InjOn C ({H.puncture}ᶜ ×ˢ univ) := fun p hp q hq h => by
    rw [show C p = _ from hCX ⟨_, hp.1⟩ p.2, show C q = _ from hCX ⟨_, hq.1⟩ q.2] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (T.injective h))
    exact Prod.ext (congrArg Subtype.val h1) h2
  have hCd : ∀ x, x ≠ H.puncture →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ C (x, (0 : ℝ)) := fun x hx => by
    have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞
        (fun p : X × ℝ => ((p.1 : H.Surface), p.2)) (⟨x, hx⟩, (0 : ℝ)) :=
      IsLocalDiffeomorphAt.prodMap (FactorizationHomology.isLocalDiffeomorph_opens_val X ⟨x, hx⟩)
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
    have := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := C) hj (hTd ⟨x, hx⟩)
      (Eventually.of_forall fun p => hCX p.1 p.2)
    exact this
  have he : ∀ x, x ≠ H.puncture → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e' x ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e' x) := fun x hx => by
    have hev : e' =ᶠ[𝓝 x] fun y => C (y, (0 : ℝ)) :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun y hy => (hC0 y hy).symm
    have hi : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ (fun y : H.Surface => (y, (0 : ℝ))) x :=
      contMDiffAt_id.prodMk contMDiffAt_const
    refine ⟨(ContMDiffAt.comp (g := C) x (hCd x hx).contMDiffAt hi).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq]
    have hd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡∂ 3) C (x, (0 : ℝ)) :=
      (hCd x hx).mdifferentiableAt (by simp)
    rw [show (fun y => C (y, (0 : ℝ))) = C ∘ fun y => (y, (0 : ℝ)) from rfl,
      mfderiv_comp x hd (hi.mdifferentiableAt (by simp)),
      mfderiv_prod_left]
    intro v w h
    have := ((hCd x hx).mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← ContinuousLinearEquiv.coe_coe,
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hCd x hx) (by simp)] at this
    exact congrArg Prod.fst (this h)
  -- the end
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  have hball : ∀ {t h : ℝ}, h ∈ Ioo (0 : ℝ) 1 →
      (h : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ H.endChart.target ∧
        H.endChart.symm ((h : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ≠ H.puncture :=
    fun {t h} hh => by
    have hm : (h : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ H.endChart.target := by
      rw [htgt, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_of_nonneg hh.1.le]
      exact hh.2
    refine ⟨hm, fun he => ?_⟩
    have := congrArg H.endChart he
    rw [H.endChart.right_inv hm, hp0] at this
    exact hh.1.ne' (by simpa [Complex.exp_ne_zero] using this)
  set E : ℝ × ℝ → M := fun v => if v.2 = 0 then
      torusParametrisation φ (Surface.markedCircle torusCircle v.1)
    else e' (H.endChart.symm ((v.2 : ℂ) * Complex.exp (((-(2 * π) * v.1 : ℝ) : ℂ) * Complex.I)))
    with hEdef
  have hEc : ContinuousOn E (Icc 0 1 ×ˢ Ico 0 1) := by
    refine (hs'.continuousOn_end.comp (f := fun v : ℝ × ℝ => (v.1, ρ * v.2))
      (Continuous.continuousOn (by fun_prop)) fun v hv => ⟨hv.1,
        mul_nonneg hM.factor_mem.1.le hv.2.1,
        by nlinarith [hv.2.1, hv.2.2, hM.factor_mem.1, hM.factor_mem.2]⟩).congr fun v hv => ?_
    simp only [hEdef, comp_apply, mul_eq_zero, hM.factor_mem.1.ne', false_or]
    split_ifs with h
    · rfl
    · have hz : (v.2 : ℂ) * Complex.exp (((-(2 * π) * v.1 : ℝ) : ℂ) * Complex.I) ∈
          ball (0 : ℂ) 1 :=
        htgt ▸ (hball ⟨lt_of_le_of_ne hv.2.1 (Ne.symm h), hv.2.2⟩).1
      show T (e (Φ _)) = T (e _)
      rw [hM.chart_eq _ hz, rotation_symm_apply]
      congr 3
      rw [show ((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I =
          ((π / 4 : ℝ) : ℂ) * Complex.I + ((-(2 * π) * v.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add]
      push_cast
      ring
  have hturn : AnalyticBorderedDiagram.IsTurn H.angle fun t => -(2 * π) * t := by
    refine ⟨Continuous.continuousOn (by fun_prop), fun x _ y _ hxy => ?_, by simp, by simp,
      fun q => ?_⟩
    · nlinarith [Real.pi_pos]
    · rw [hM.angle_eq]
      fin_cases q <;> simp [directions] <;> ring
  -- the coorientation
  have hco : H.IsCooriented o e' (T '' Hβ) := by
    obtain ⟨f', hf'⟩ := hs'.upper_handlebody
    obtain ⟨_, hB'm⟩ := hcompact f'
    have hbB' : ∀ x : ↥(T '' Hβ), x ∈ TopManifold.boundary 3 ↥(T '' Hβ) ↔
        (x : M) ∈ T '' Hα ∨ ¬ (𝓡∂ 3).IsInteriorPoint (x : M) := fun x => by
      rw [Manifold3.mem_boundary_iff_of_homeomorph_handlebody f' x, ← hf', mem_union,
        ← hs'.inter_boundary.2, hrange]
      exact or_congr Iff.rfl ⟨fun h => hb.2 h.2, fun h => ⟨x.2, hb.1 h⟩⟩
    set V : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}
    have hV : IsOpen V := (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
    have hσt : MapsTo polarCoord V H.endChart.target := fun z hz => (hball hz.2).1
    have hσX : ∀ z ∈ V, endPolar H z ≠ H.puncture := fun z hz => (hball hz.2).2
    have hσc : ContinuousOn (endPolar H) V :=
      H.endChart.continuousOn_symm.comp (by fun_prop) hσt
    have hσi : InjOn (endPolar H) V := fun z hz w hw h => by
      have h1 : polarCoord z = polarCoord w := H.endChart.symm.injOn (hσt hz) (hσt hw) h
      have h2 : z.im = w.im := by
        have := congrArg norm h1
        simpa [polarCoord, Complex.norm_exp, abs_of_pos hz.2.1, abs_of_pos hw.2.1]
          using this
      rw [polarCoord, polarCoord, h2] at h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hw.2.1.ne') h1)
      have h3 : -(2 * π) * z.re = -(2 * π) * w.re + m * (2 * π) := by
        simpa using congrArg Complex.im hm
      have h4 : z.re = w.re - m := by nlinarith [Real.pi_pos]
      have hm0 : m = 0 := by
        have a1 : (m : ℝ) < 1 := by linarith [hw.1.2, hz.1.1]
        have a2 : -1 < (m : ℝ) := by linarith [hw.1.1, hz.1.2]
        have b1 : m < 1 := by exact_mod_cast a1
        have b2 : -1 < m := by exact_mod_cast a2
        omega
      exact Complex.ext (by rw [h4, hm0]; simp) h2
    set ζ₀ : ℂ := ⟨1 / 2, 1 / 2⟩
    have hζ₀ : ζ₀ ∈ V := by constructor <;> norm_num [ζ₀]
    have hσ : IsOrientationPreservingAt
        (fun z => chartAt ℂ (endPolar H ζ₀) (endPolar H z)) ζ₀ := by
      exact IsOrientationPreservingAt.comp
        (k := fun w => chartAt ℂ (endPolar H ζ₀) (H.endChart.symm w)) (g := polarCoord)
        (isOrientationPreservingAt_endChart_symm H (hσt hζ₀))
        (isOrientationPreservingAt_polarCoord hζ₀.2.1)
    set v₀ : EuclideanSpace ℝ (Fin 3) := planeTimesLine.symm (ζ₀, (0 : ℝ))
    have hv₀ : planeTimesLine v₀ = (ζ₀, (0 : ℝ)) := planeTimesLine.apply_symm_apply _
    rw [planeTimesLine_apply] at hv₀
    refine isCooriented_of_hasLocalSign hCc hCi hCd hC0 (fun x hx t ht => (hCB x hx t).2 ht)
      (isPreconnected_compl_puncture H) hV hζ₀ hσc hσi hσX hσ
      (hasLocalSign_endCollar ho hB'm hbB'
        (hs'.inter_boundary.2 ▸ inter_subset_left) hEc (fun t _ => by simp [hEdef])
        (G := fun v => C (endPolar H (planeTimesLine v).1, (planeTimesLine v).2))
        ?_ ?_ (fun v h0 h1 => ?_) (fun v h0 h1 => ?_) (fun v h0 h1 => ?_)
        (fun v h0 h1 h2 => ?_) ?_ ?_)
    · exact hCc.comp ((hσc.comp (continuous_fst.comp planeTimesLine.continuous).continuousOn
        fun v hv => (hv : (planeTimesLine v).1 ∈ V)).prodMk
        (continuous_snd.comp planeTimesLine.continuous).continuousOn)
        fun v hv => ⟨hσX _ hv, trivial⟩
    · intro v hv w hw h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (hCi (mk_mem_prod (hσX _ hv) trivial) (mk_mem_prod (hσX _ hw) trivial) h)
      exact planeTimesLine.injective (Prod.ext (hσi hv hw h1) h2)
    · exact hCint _ (hσX _ ⟨h0, h1⟩) _
    · exact hCA _ (hσX _ ⟨h0, h1⟩) _
    · exact hCB _ (hσX _ ⟨h0, h1⟩) _
    · have h2' : (planeTimesLine v).2 = 0 := h2
      rw [h2', hC0 _ (hσX _ ⟨h0, h1⟩)]
      exact (if_neg h1.1.ne').symm
    · have := congrArg (fun p : ℂ × ℝ => p.1.re) hv₀
      show v₀ 0 ∈ _
      rw [show v₀ 0 = ζ₀.re from this]
      exact hζ₀.1
    · have := congrArg (fun p : ℂ × ℝ => p.1.im) hv₀
      show v₀ 1 ∈ _
      rw [show v₀ 1 = ζ₀.im from this]
      exact hζ₀.2
  -- the statement
  have hpre : Φ ⁻¹' {x : S | (x : M) ≠ l 0 1} = {H.puncture}ᶜ := by
    ext x; exact (hne x).symm
  have himg : ∀ A : Set S, e' '' (Φ ⁻¹' A) = (T ∘ e) '' A := fun A => by
    rw [show e' = (T ∘ e) ∘ Φ from rfl, image_comp, Φ.image_preimage]
  have hinter : T '' Hα ∩ T '' Hβ = e' '' {H.puncture}ᶜ ∪ range fun t =>
      torusParametrisation φ (Surface.markedCircle torusCircle t) := by
    rw [hs'.inter_eq, ← himg, hpre]
  have hgenus : H.genus = g + 1 := by simp [AnalyticBorderedDiagram.genus, hg, Nat.add_comm]
  have hsub : ∀ {B A : Set M} (D : Set torusCircle.Surface) {y : M}, y ∈ B →
      (B ∩ A = e' '' {H.puncture}ᶜ ∪ range fun t =>
        torusParametrisation φ (Surface.markedCircle torusCircle t)) →
      (y ∈ (e' '' {H.puncture}ᶜ ∪ range fun t =>
        torusParametrisation φ (Surface.markedCircle torusCircle t)) ∪
          torusParametrisation φ '' D ↔ y ∈ A ∪ torusParametrisation φ '' D) :=
    fun {B A} D {y} hy hBA => by
      rw [← hBA]
      exact or_congr ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩ Iff.rfl
  have hinter' : T '' Hβ ∩ T '' Hα = _ := (inter_comm _ _).trans hinter
  refine ⟨ho, e', T '' Hα, T '' Hβ, fun t => -(2 * π) * t, fun x hx =>
    ⟨hs'.isInteriorPoint _ ((hne x).1 hx), he x hx⟩, ?_, hturn, hEc, hs'.union_eq_univ, hinter,
    ?_, ?_, ?_, fun j => ?_, fun i => ?_, fun i => ?_, hco⟩
  · exact hs'.isEmbedding.comp (Φ.subtype fun x => hne x).isEmbedding
  · rw [ho.isEmbedding_boundary.2, ← hrange]
    exact hs'.inter_boundary
  · obtain ⟨f, hf⟩ := hs'.upper_handlebody
    rw [hgenus]
    exact ⟨f, fun y => (hsub _ y.2 hinter').trans (hf y)⟩
  · obtain ⟨f, hf⟩ := hs'.lower_handlebody
    rw [hgenus]
    exact ⟨f, fun y => (hsub _ y.2 hinter).trans (hf y)⟩
  · obtain ⟨j, rfl⟩ : ∃ j' : Fin (g + 1), j'.cast (by omega) = j := ⟨j.cast (by omega), by simp⟩
    obtain ⟨F, hF, hFr, hFb, hFc⟩ := hs'.upper_disc j
    refine ⟨F, hF, hFr, fun z => (hsub _ (hFr ⟨z, rfl⟩) hinter').trans (hFb z), hFc.trans ?_⟩
    rw [← himg]
    exact congrArg _ (ext fun x => (hM.mem_beta j x).symm)
  · obtain ⟨i, rfl⟩ : ∃ i' : Fin g, i'.cast hg.symm = i := ⟨i.cast hg, by simp⟩
    obtain ⟨F, hF, hFr, hFb, hFc⟩ := hs'.lower_disc i
    refine ⟨F, hF, hFr, fun z => (hsub _ (hFr ⟨z, rfl⟩) hinter).trans (hFb z), hFc.trans ?_⟩
    rw [← himg]
    exact congrArg _ (ext fun x => (hM.mem_alpha i x).symm)
  · obtain ⟨F, hF, hFr, hFb, hFc⟩ := hs'.loop_disc i
    refine ⟨F, hF, hFr, fun z => (hsub _ (hFr ⟨z, rfl⟩) hinter).trans (hFb z), hFc.trans ?_⟩
    rw [← himg]
    refine congrArg (fun A => e' '' A ∪ _) (ext fun x => ?_)
    exact and_congr (hM.mem_arc i x).symm (hne x).symm

end FloerTheory.BorderedUniqueness

end
