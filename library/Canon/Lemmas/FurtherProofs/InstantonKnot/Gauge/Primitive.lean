/-
Primitives of closed one-forms with values in flat bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FlatSections

/-!
# Primitives of closed one-forms

Let `F` be a bundle without curvature near a point, and let `a` be a one-form with values in `F`
whose exterior derivative vanishes there.  Then near this point `a` is the covariant derivative of a
section, which can have any value at the point.  In a gauge the form and the potential of the
connection together are a flat connection of one dimension more.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_gradient_eq`: primitives near a point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {x : M} {k : T.Index}
  {a : M → PiLp 2 fun _ : Fin n => V}

/-- A linear map and a vector as an affine map, which acts on one dimension more. -/
private def affineMap (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V →L[ℝ] V) × V →L[ℝ] V × ℝ →L[ℝ] V × ℝ :=
  ContinuousLinearMap.compL ℝ (V × ℝ) V (V × ℝ) (.inl ℝ V ℝ) ∘L
    ((ContinuousLinearMap.compL ℝ (V × ℝ) V V).flip (.fst ℝ V ℝ)).coprod
      (-ContinuousLinearMap.smulRightL ℝ (V × ℝ) V (.snd ℝ V ℝ))

private theorem affineMap_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V) (b q : V) (c : ℝ) : affineMap V (L, b) (q, c) = (L q - c • b, 0) := by
  simp [affineMap, sub_eq_add_neg]

omit [BoundarylessManifold I M] in
/-- The exterior derivative of a closed one-form in a gauge. -/
private theorem sum_frameDeriv_eq (hk : x ∈ T.source k) (ha : F.forms.IsDiffAt a x)
    (h : ∀ i j, F.extDeriv a i j x = 0) (i j : Fin n) :
    frameDeriv (T.gauge k) i (fun y => F.forms.read k a y j) x -
      frameDeriv (T.gauge k) j (fun y => F.forms.read k a y i) x -
        ∑ m, T.bracket k i j m x • F.forms.read k a x m =
      F.gaugeForm k j x (F.forms.read k a x i) - F.gaugeForm k i x (F.forms.read k a x j) := by
  have h1 := sum_turn_extDeriv hk ha i j
  simp only [h, map_zero, smul_zero, Finset.sum_const_zero, ← gaugeForm_apply] at h1
  rw [eq_comm, add_eq_zero_iff_eq_neg, neg_sub] at h1
  exact h1

set_option maxSynthPendingDepth 3 in
/-- A closed one-form in a gauge, in coordinates, together with the potential: an affine connection
which is flat where the bundle is. -/
private theorem exists_isFlatAlong (ha : F.forms.IsSmooth a) {U : Set E} (hU : IsOpen U)
    {p : E → T.piece k} (hp : ContMDiffOn 𝓘(ℝ, E) I ∞ p U)
    (h : ∀ x ∈ U, ∀ i j, F.curvatureMap i j (p x) = 0)
    (hd : ∀ x ∈ U, ∀ i j, F.extDeriv a i j (p x) = 0) :
    ∃ Γ : E → E →L[ℝ] V × ℝ →L[ℝ] V × ℝ,
      PropertyP.IsFlatAlong (ContinuousLinearMap.id ℝ E) Γ U ∧ ∀ x v q c, Γ x v (q, c) =
        (∑ i, (T.isLocalFrameOn_gaugeFrame k).coeff i (p x) (mfderiv 𝓘(ℝ, E) I p x v) •
          (F.gaugeForm k i (p x) q - c • F.forms.read k a (p x) i), 0) := by
  set he := T.isLocalFrameOn_gaugeFrame k
  obtain ⟨A, hA, hAe, hA0⟩ := F.exists_coordinateForm k hU hp
  have hB (i : Fin n) : ContMDiff I 𝓘(ℝ, V) ∞ fun z : T.piece k => F.forms.read k a z i := fun z =>
    ((PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).contMDiff.contMDiffAt.comp _
      (ha.contMDiffAt z.2)).comp z (contMDiff_subtype_val z)
  obtain ⟨α, hα, hαe, hαd⟩ := exists_formPullback he hU hp hB
  have hαx (x : E) (hx : x ∈ U) (v w : E) : fderiv ℝ α x v w - fderiv ℝ α x w v =
      A x w (α x v) - A x v (α x w) := by
    have h1 (i j : Fin n) : frameDeriv (T.gaugeFrame k) i (fun z => F.forms.read k a z j) (p x) =
        frameDeriv (T.gauge k) i (fun z => F.forms.read k a z j) (p x) :=
      MetricFrame.frameDeriv_gaugeFrame_eq (((PiLp.proj 2 (fun _ : Fin n => V) j :
        _ →L[ℝ] V).contMDiff.contMDiffAt.comp _ (ha.contMDiffAt (p x).2)).mdifferentiableAt
          (by simp)) i
    rw [hαd x hx]
    simp only [h1, T.structureFunction_gaugeFrame,
      sum_frameDeriv_eq (p x).2 (ha.isDiffAt _) (hd x hx)]
    rw [hAe, hAe, hαe, hαe]
    simp only [smul_sub, Finset.sum_sub_distrib, map_sum, map_smul, sum_apply,
      smul_apply, Finset.smul_sum, smul_smul]
    exact congrArg₂ (· - ·) rfl (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [mul_comm]))
  have hs (s : E) : ContDiffOn ℝ ∞ (fun x => (A x s, α x s)) U :=
    (hA.clm_apply contDiffOn_const).prodMk (hα.clm_apply contDiffOn_const)
  have hΓ : ContDiffOn ℝ ∞ (fun x => affineMap V ∘L (A x).prod (α x)) U :=
    contDiffOn_clm_apply.2 fun s => (affineMap V).contDiff.comp_contDiffOn (hs s)
  have hΓd (x : E) (hx : x ∈ U) (v w : E) :
      fderiv ℝ (fun x => affineMap V ∘L (A x).prod (α x)) x v w =
        affineMap V (fderiv ℝ A x v w, fderiv ℝ α x v w) := by
    have hd {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E → E →L[ℝ] W}
        (hf : ContDiffOn ℝ ∞ f U) : HasFDerivAt (fun y => f y w) ((fderiv ℝ f x).flip w) x := by
      have h1 := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      simpa using h1.clm_apply (hasFDerivAt_const w x)
    exact DFunLike.congr_fun ((hd hΓ).unique
      ((affineMap V).hasFDerivAt.comp x ((hd hA).prodMk (hd hα)))) v
  refine ⟨fun x => affineMap V ∘L (A x).prod (α x), ⟨hΓ, ?_⟩, fun x v q c => ?_⟩
  · rintro x v w ⟨q, c⟩ hx
    have h1 : fderiv ℝ A x v w q - fderiv ℝ A x w v q + (A x v (A x w q) - A x w (A x v q)) = 0 :=
      DFunLike.congr_fun (hA0 x hx
        (gaugeCurvature_eq_zero_of_curvatureMap (h x hx) (p x).2) v w) q
    have h2 := hαx x hx v w
    have h3 (y : E) : (affineMap V ∘L (A x).prod (α x)) y = affineMap V (A x y, α x y) := rfl
    simp only [ContinuousLinearMap.id_apply, hΓd x hx, h3, affineMap_apply]
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_zero, map_sub, map_smul, zero_smul, sub_zero]
    linear_combination (norm := module) h1 - c • h2
  · refine (affineMap_apply (A x v) (α x v) q c).trans (congrArg (·, 0) ?_)
    rw [hAe, hαe]
    simp only [smul_sub, Finset.smul_sum, smul_comm c, sum_apply, smul_apply,
      Finset.sum_sub_distrib]

/-- **Primitives near a point** of closed one-forms with values in a bundle without curvature. -/
theorem exists_gradient_eq (ha : F.forms.IsSmooth a)
    (h : ∀ᶠ y in 𝓝 x, ∀ i j, F.curvatureMap i j y = 0)
    (hd : ∀ᶠ y in 𝓝 x, ∀ i j, F.extDeriv a i j y = 0) (v : V) :
    ∃ f : M → V, f x = v ∧ ∀ᶠ y in 𝓝 x, F.IsSmoothAt f y ∧ F.gradient f y = a y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index x
  set he := T.isLocalFrameOn_gaugeFrame k
  let x' : T.piece k := ⟨x, T.mem_source_index x⟩
  set φ := extChartAt I x'
  have h0 : φ.target ∩ φ.symm ⁻¹' {y | (∀ i j, F.curvatureMap i j (y : M) = 0) ∧
      ∀ i j, F.extDeriv a i j y = 0} ∈ 𝓝 (φ x') := by
    refine Filter.inter_mem (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x')))) ?_
    refine (continuousAt_extChartAt_symm x').preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact (continuousAt_subtype_val (x := x')).eventually (h.and hd)
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 h0
  obtain ⟨Γ, hΓ, hΓe⟩ := exists_isFlatAlong ha (Metric.isOpen_ball (x := φ x') (ε := r))
    ((contMDiffOn_extChartAt_symm x').mono fun y hy => (hrS hy).1)
    (fun y hy => (hrS hy).2.1) fun y hy => (hrS hy).2.2
  obtain ⟨g, hg, hg0⟩ := PropertyP.exists_isParallelAlong hΓ Metric.isOpen_ball
    (σ := fun y => y - φ x') (fun y s => add_sub_right_comm y s _)
    (contDiff_id.sub contDiff_const) (fun y hy τ hτ => by
      have h1 : y - (1 - τ) • (y - φ x') - φ x' = τ • (y - φ x') := by module
      rw [ContinuousLinearMap.id_apply, mem_ball_iff_norm, h1, norm_smul,
        Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt (mem_ball_iff_norm.1 hy))
    (h := fun _ => (F.turn k x v, (1 : ℝ))) contDiffOn_const
  have hgd (y : E) (hy : y ∈ Metric.ball (φ x') r) : DifferentiableAt ℝ g y :=
    (hg.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hg1 (y : E) (hy : y ∈ Metric.ball (φ x') r) : (g y).2 = 1 := by
    have h1 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun y => (g y).2)
      (convex_ball _ _).isPreconnected (fun y hy => (hgd y hy).snd.differentiableWithinAt)
      (fun y hy => ContinuousLinearMap.ext fun s => ?_) hy (Metric.mem_ball_self hr)
    · exact h1.trans (congrArg Prod.snd (hg0 _ (Metric.mem_ball_self hr) (sub_self _)))
    · refine (DFunLike.congr_fun (hgd y hy).hasFDerivAt.snd.fderiv s).trans
        ((congrArg Prod.snd (hg.fderiv_eq y s hy)).trans ?_)
      exact (congrArg (fun q : V × ℝ => -q.2) (hΓe y s (g y).1 (g y).2)).trans neg_zero
  let f (y : M) : V := (F.turn k y).symm (g (extChartAt I x y)).1
  have hf (y : M) : F.read k f y = (g (extChartAt I x y)).1 := (F.turn k y).apply_symm_apply _
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (chartAt H x).source :=
    contMDiffOn_extChartAt
  have h2 : ∀ᶠ y in 𝓝 x, extChartAt I x y ∈ Metric.ball (φ x') r :=
    (continuousAt_extChartAt x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  refine ⟨f, ?_, ?_⟩
  · have h3 : g (extChartAt I x x) = (F.turn k x v, 1) :=
      hg0 _ (Metric.mem_ball_self hr) (sub_self _)
    rw [show f x = (F.turn k x).symm (g (extChartAt I x x)).1 from rfl, h3,
      LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [h2, (chartAt H x).open_source.mem_nhds (mem_chart_source H x),
    (T.isOpen_source k).mem_nhds (T.mem_source_index x)] with y hyb hyc hyk
  let y' : T.piece k := ⟨y, hyk⟩
  have h3 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) y :=
    h1.contMDiffAt ((chartAt H x).open_source.mem_nhds hyc)
  have h4 : ContDiffAt ℝ ∞ (fun y => (g y).1) (extChartAt I x y) :=
    (hg.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)).fst
  have h5 : F.IsSmoothAt f y := (isSmoothAt_iff hyk).2
    ((h4.comp_contMDiffAt h3).congr_of_eventuallyEq (Filter.Eventually.of_forall hf))
  have hyφ : y' ∈ φ.source := by
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hyc
  refine ⟨h5, (F.forms.turn k y).injective (PiLp.ext fun i => ?_)⟩
  have h6 := frameDeriv_read (x := y') h5.isDiffAt i
  let B (j : Fin n) (z : T.piece k) : V :=
    F.gaugeForm k j z (F.read k f y) - (1 : ℝ) • F.forms.read k a z j
  have h7 : ∀ (z : T.piece k) (w : TangentSpace I z), z = y' → (w : E) = T.gaugeFrame k i y' →
      ∑ j, he.coeff j z w • B j z = B i y' := by
    rintro _ _ rfl rfl
    exact Manifold.ofFrame_apply_frame he B i y'
  have h8 : frameDeriv (T.gaugeFrame k) i (fun z => F.read k f z) y' = -B i y' := by
    have h9 : (fun z : T.piece k => F.read k f z) = (fun y => (g y).1) ∘ φ := funext fun z => hf z
    have h10 : DifferentiableAt ℝ (fun y => (g y).1) (φ y') := h4.differentiableAt (by simp)
    have h11 : MDifferentiableAt I 𝓘(ℝ, E) φ y' :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hyφ)
    have h12 := HasMFDerivAt.comp y' h10.hasFDerivAt.hasMFDerivAt h11.hasMFDerivAt
    rw [frameDeriv, h9, h12.mfderiv]
    have h13 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ y') :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x').contMDiffAt (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds hyb) fun z hz => (hrS hz).1)).mdifferentiableAt (by simp)
    have h14 := (h13.hasMFDerivAt.comp y' h11.hasMFDerivAt).congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [(isOpen_extChartAt_source x').mem_nhds hyφ] with z hz
      exact (φ.left_inv hz).symm)
    have h15 := h7 _ _ (φ.left_inv hyφ)
      (DFunLike.congr_fun (h14.mfderiv.symm.trans mfderiv_id) (T.gaugeFrame k i y'))
    have h16 : g (φ y') = (F.read k f y, 1) := Prod.ext (hf y).symm (hg1 _ hyb)
    refine (DFunLike.congr_fun (hgd _ hyb).hasFDerivAt.fst.fderiv _).trans
      ((congrArg Prod.fst (hg.fderiv_eq (φ y') (mfderiv I 𝓘(ℝ, E) φ y' (T.gaugeFrame k i y'))
        hyb)).trans ?_)
    rw [h16]
    exact congrArg Neg.neg ((congrArg Prod.fst (hΓe _ _ _ _)).trans h15)
  have h9 : -B i y' = F.forms.read k a y i - F.gaugeForm k i y (F.read k f y) := by
    simp only [B, one_smul, neg_sub, y']
  exact sub_left_inj.1 (h6.symm.trans (h8.trans h9))

end FurtherProofs.InstantonKnot.MetricBundle
