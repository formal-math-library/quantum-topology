/-
A Riemann surface restructured so that a given smooth disc is holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Manifold.SurfaceComplexStructure
import Canon.Geometry.Manifold.SymmetricProduct

/-!
# A holomorphic disc

A smooth chart of a Riemann surface onto the unit disc becomes, on every smaller concentric disc,
a holomorphic chart of another complex structure of the same smooth surface.  The charts of the
new structure are that chart on the smaller closed disc and the old ones off it, conjugated when
the given chart reverses orientation.

## Main results

* `FloerTheory.BorderedUniqueness.exists_riemannSurface_holomorphic_disc`: the structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace FloerTheory.BorderedUniqueness

universe u

variable {Y : Type u} [TopologicalSpace Y]

/-- A surface with a second atlas. -/
def Restructured (_cs : ChartedSpace ℂ Y) : Type u := Y

instance (cs : ChartedSpace ℂ Y) : TopologicalSpace (Restructured cs) :=
  inferInstanceAs (TopologicalSpace Y)

instance (cs : ChartedSpace ℂ Y) : ChartedSpace ℂ (Restructured cs) := cs

variable [cY : ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The determinant of the derivative of a map to the plane. -/
private def jac (f : Y → ℂ) (y : Y) : ℝ :=
  (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det

omit [RiemannSurface Y] in
/-- The derivative of a composite with a map of the plane. -/
private theorem jac_comp {f : Y → ℂ} {G : ℂ → ℂ} {y : Y}
    (hG : DifferentiableAt ℝ G (f y)) (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y) :
    jac (G ∘ f) y = (fderiv ℝ G (f y)).det * jac f y := by
  unfold jac
  rw [mfderiv_comp y hG.mdifferentiableAt hf, mfderiv_eq_fderiv]
  exact FloerAnalysis.det_comp_clm _ _

omit [RiemannSurface Y] in
/-- The change between two smooth charts multiplies the determinants. -/
private theorem jac_eq_mul {c d : OpenPartialHomeomorph Y ℂ}
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ d d.source)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source) {y : Y} (hy : y ∈ c.source)
    (hy' : y ∈ d.source) : jac d y = (fderiv ℝ (d ∘ c.symm) (c y)).det * jac c y := by
  have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (d ∘ c.symm) (c y) := by
    refine ContMDiffAt.comp (c y) ?_
      (hc'.contMDiffAt (c.open_target.mem_nhds (c.map_source hy)))
    rw [c.left_inv hy]
    exact hd.contMDiffAt (d.open_source.mem_nhds hy')
  have heq : (d : Y → ℂ) =ᶠ[𝓝 y] (d ∘ c.symm) ∘ c :=
    eventually_of_mem (c.open_source.mem_nhds hy) fun x hx => congrArg d (c.left_inv hx).symm
  have h := jac_comp ((hs.mdifferentiableAt (by simp)).differentiableAt)
    ((hc.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  unfold jac at h ⊢
  rw [heq.mfderiv_eq]
  exact h

/-- The orientation of a smooth chart on a preconnected domain is constant. -/
private theorem exists_sign {e : OpenPartialHomeomorph Y ℂ}
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    (hconn : IsPreconnected e.target) :
    (∀ y ∈ e.source, 0 < jac e y) ∨ ∀ y ∈ e.source, jac e y < 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ Y := RiemannSurface.isManifold_real
  have hpos : ∀ z, ∀ y ∈ e.source, y ∈ (chartAt ℂ z).source →
      0 < jac (chartAt ℂ z) y ∧
        jac (chartAt ℂ z) y = (fderiv ℝ (chartAt ℂ z ∘ e.symm) (e y)).det * jac e y :=
    fun z y hy hyz => ⟨FloerAnalysis.det_mfderiv_chartAt_pos hyz,
      jac_eq_mul he' contMDiffOn_chart he hy hyz⟩
  have hne : ∀ y ∈ e.source, jac e y ≠ 0 := fun y hy h0 => by
    obtain ⟨h1, h2⟩ := hpos y y hy (mem_chart_source ℂ y)
    rw [h2, h0, mul_zero] at h1
    exact lt_irrefl _ h1
  set F : ℂ → ℝ := fun u => jac e (e.symm u)
  have hloc : ∀ u ∈ e.target, ∀ᶠ v in 𝓝 u, (0 < F v ↔ 0 < F u) := by
    intro u hu
    have hy : e.symm u ∈ e.source := e.map_target hu
    set φ := chartAt ℂ (e.symm u)
    have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (φ ∘ e.symm) u :=
      ContMDiffAt.comp u
        (contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds (mem_chart_source ℂ _)))
        (he'.contMDiffAt (e.open_target.mem_nhds hu))
    have hc : ContinuousAt (fun v => (fderiv ℝ (φ ∘ e.symm) v).det) u :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (hs.contDiffAt.continuousAt_fderiv (by simp))
    have hkey : ∀ᶠ v in 𝓝 u, 0 < (fderiv ℝ (φ ∘ e.symm) v).det * F v := by
      filter_upwards [e.open_target.mem_nhds hu,
        (e.continuousAt_symm hu).preimage_mem_nhds
          (φ.open_source.mem_nhds (mem_chart_source ℂ _))] with v hv hv'
      obtain ⟨h1, h2⟩ := hpos _ _ (e.map_target hv) hv'
      rwa [h2, e.right_inv hv] at h1
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hkey.self_of_nhds.ne') with hd | hd
    · filter_upwards [hkey, hc.eventually (gt_mem_nhds hd)] with v h1 h2
      exact iff_of_false (fun h => (mul_neg_of_neg_of_pos h2 h).not_gt h1)
        fun h => (mul_neg_of_neg_of_pos hd h).not_gt hkey.self_of_nhds
    · filter_upwards [hkey, hc.eventually (lt_mem_nhds hd)] with v h1 h2
      exact iff_of_true (pos_of_mul_pos_right h1 h2.le)
        (pos_of_mul_pos_right hkey.self_of_nhds hd.le)
  by_cases h : ∃ u ∈ e.target, 0 < F u
  · obtain ⟨u, hu, hFu⟩ := h
    refine Or.inl fun y hy => ?_
    by_contra hn
    obtain ⟨v, hv, hv1, hv2⟩ := hconn _ _ (isOpen_setOfPred_eventually_nhds (p := fun v => 0 < F v))
      (isOpen_setOfPred_eventually_nhds (p := fun v => ¬0 < F v))
      (fun v hv => by
        by_cases hp : 0 < F v
        · exact Or.inl ((hloc v hv).mono fun w hw => hw.2 hp)
        · exact Or.inr ((hloc v hv).mono fun w hw => fun h => hp (hw.1 h)))
      ⟨u, hu, (hloc u hu).mono fun w hw => hw.2 hFu⟩
      ⟨e y, e.map_source hy, (hloc _ (e.map_source hy)).mono fun w hw h =>
        hn (by simpa [F, e.left_inv hy] using hw.1 h)⟩
    exact hv2.self_of_nhds hv1.self_of_nhds
  · push Not at h
    exact Or.inr fun y hy => lt_of_le_of_ne
      (by simpa [F, e.left_inv hy] using h _ (e.map_source hy)) (hne y hy)

/-- **A smooth disc made holomorphic.**  A Riemann surface has another complex structure, with the
same smooth functions, in which a given smooth chart onto the unit disc is holomorphic on a
smaller disc. -/
theorem exists_riemannSurface_holomorphic_disc [SigmaCompactSpace Y]
    {e : OpenPartialHomeomorph Y ℂ} (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target) (het : e.target = ball 0 1)
    {r : ℝ} (hr : r < 1) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (Φ : X ≃ₜ Y) (f : OpenPartialHomeomorph X ℂ),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm ∧
      f.target = ball 0 r ∧ (∀ z ∈ ball (0 : ℂ) r, Φ (f.symm z) = e.symm z) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ Y := RiemannSurface.isManifold_real
  have hrb : closedBall (0 : ℂ) r ⊆ e.target := het ▸ closedBall_subset_ball hr
  set K : Set Y := e.symm '' closedBall 0 r
  have hK : IsClosed K :=
    ((isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono hrb)).isClosed
  obtain ⟨L, hL⟩ : ∃ L : ℂ ≃L[ℝ] ℂ,
      ∀ y ∈ e.source, 0 < (L : ℂ →L[ℝ] ℂ).det * jac e y := by
    rcases exists_sign he he' (het ▸ (convex_ball 0 1).isPreconnected) with h | h
    · refine ⟨ContinuousLinearEquiv.refl ℝ ℂ, fun y hy => ?_⟩
      simpa [ContinuousLinearMap.det] using h y hy
    · refine ⟨Complex.conjCLE, fun y hy => mul_pos_of_neg_of_neg ?_ (h y hy)⟩
      show LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0
      simp [Complex.det_conjLIE]
  -- the charts
  let q : Y → OpenPartialHomeomorph Y ℂ := fun x =>
    if x ∈ K then e
    else ((chartAt ℂ x).trans L.toHomeomorph.toOpenPartialHomeomorph).restrOpen _ hK.isOpen_compl
  have hgood : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (q x) (q x).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (q x).symm (q x).target ∧
      ∀ y ∈ (q x).source, 0 < (L : ℂ →L[ℝ] ℂ).det * jac (q x) y := by
    intro x
    by_cases hx : x ∈ K
    · rw [show q x = e from if_pos hx]
      exact ⟨he, he', hL⟩
    rw [show q x = _ from if_neg hx]
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · exact L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart.mono fun y hy => hy.1.1)
    · exact contMDiffOn_chart_symm.comp L.symm.contDiff.contMDiff.contMDiffOn
        fun z hz => hz.1.2
    · have hd := jac_comp (f := chartAt ℂ x) (G := L) (y := y) L.differentiableAt
        ((contMDiffOn_chart.contMDiffAt ((chartAt ℂ x).open_source.mem_nhds hy.1.1))
          |>.mdifferentiableAt (n := ∞) (by simp))
      change 0 < (L : ℂ →L[ℝ] ℂ).det * jac (L ∘ chartAt ℂ x) y
      rw [hd, L.fderiv, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero)
        (FloerAnalysis.det_mfderiv_chartAt_pos hy.1.1)
  have hmem : ∀ x, x ∈ (q x).source := fun x => by
    by_cases hx : x ∈ K
    · rw [show q x = e from if_pos hx]
      obtain ⟨z, hz, rfl⟩ := hx
      exact e.map_target (hrb hz)
    · rw [show q x = _ from if_neg hx]
      exact ⟨⟨mem_chart_source ℂ x, mem_univ _⟩, hx⟩
  have hsm : ∀ x y, ContDiffOn ℝ ∞ (q y ∘ (q x).symm) ((q x).symm.trans (q y)).source :=
    fun x y => contMDiffOn_iff_contDiffOn.1
      ((hgood y).1.comp ((hgood x).2.1.mono fun z hz => hz.1) fun z hz => hz.2)
  obtain ⟨cs, hR, hcompat⟩ :=
    Manifold.exists_riemannSurface_of_positiveCharts_conformal q hmem hsm fun x y z hz => by
      have h1 : (q x).symm z ∈ (q x).source := (q x).map_target hz.1
      have h2 := jac_eq_mul (hgood x).2.1 (hgood y).1 (hgood x).1 h1 hz.2
      rw [show q x ((q x).symm z) = z from (q x).right_inv hz.1] at h2
      have h3 : 0 < (L : ℂ →L[ℝ] ℂ).det * jac (q y) ((q x).symm z) := (hgood y).2.2 _ hz.2
      rw [h2, mul_left_comm] at h3
      exact pos_of_mul_pos_left h3 ((hgood x).2.2 _ h1).le
  have hR' : RiemannSurface (Restructured cs) := hR
  let _ : ChartedSpace ℂ Y := cY
  let Φ : Restructured cs ≃ₜ Y := Homeomorph.refl Y
  let χ : Restructured cs → OpenPartialHomeomorph (Restructured cs) ℂ := fun x => chartAt ℂ x
  have hχ : ∀ x, x ∈ (χ x).source := fun x => mem_chart_source ℂ x
  -- the changes between the charts of the two structures
  have hchg : ∀ (x : Y) (z : Restructured cs), ∀ p ∈ (q x).source, Φ.symm p ∈ (χ z).source →
      ContDiffAt ℝ ∞ (fun v => χ z (Φ.symm ((q x).symm v))) (q x p) ∧
      ContDiffAt ℝ ∞ (fun v => q x (Φ ((χ z).symm v))) (χ z (Φ.symm p)) := by
    intro x z p hp hp'
    obtain ⟨h1, h2, -, -⟩ := hcompat x (Φ z)
    refine ⟨h1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
      ⟨(q x).map_source hp, ?_⟩), h2.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
      ⟨(χ z).map_source hp', ?_⟩)⟩
    · show Φ.symm ((q x).symm (q x p)) ∈ (χ z).source
      rwa [(q x).left_inv hp]
    · show Φ ((χ z).symm (χ z (Φ.symm p))) ∈ (q x).source
      rwa [(χ z).left_inv hp', Φ.apply_symm_apply]
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (Restructured cs) := RiemannSurface.isManifold_real
  have hΦ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ := fun z => by
    have hc := (hchg (Φ z) z (Φ z) (hmem _) (by simpa using hχ z)).2
    rw [Φ.symm_apply_apply] at hc
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        ((q (Φ z)).symm ∘ fun v => q (Φ z) (Φ ((χ z).symm v))) (χ z z) := by
      refine ContMDiffAt.comp (χ z z) ?_ hc.contMDiffAt
      rw [(χ z).left_inv (hχ z)]
      exact (hgood _).2.1.contMDiffAt ((q (Φ z)).open_target.mem_nhds
        ((q (Φ z)).map_source (hmem _)))
    refine (h1.comp z (contMDiffOn_chart.contMDiffAt
      ((χ z).open_source.mem_nhds (hχ z)))).congr_of_eventuallyEq ?_
    filter_upwards [(χ z).open_source.mem_nhds (hχ z), Φ.continuous.continuousAt.preimage_mem_nhds
      ((q (Φ z)).open_source.mem_nhds (hmem _))] with y hy hy'
    show Φ y = (q (Φ z)).symm (q (Φ z) (Φ ((χ z).symm (χ z y))))
    rw [(χ z).left_inv hy]
    exact ((q _).left_inv hy').symm
  have hΦ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.symm := fun w => by
    set z := Φ.symm w
    have hc := (hchg w z w (hmem _) (hχ z)).1
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        ((χ z).symm ∘ fun v => χ z (Φ.symm ((q w).symm v))) (q w w) := by
      refine ContMDiffAt.comp (q w w) ?_ hc.contMDiffAt
      rw [(q w).left_inv (hmem w)]
      exact contMDiffOn_chart_symm.contMDiffAt
        ((χ z).open_target.mem_nhds ((χ z).map_source (hχ z)))
    refine (h1.comp w ((hgood w).1.contMDiffAt
      ((q w).open_source.mem_nhds (hmem w)))).congr_of_eventuallyEq ?_
    filter_upwards [Φ.symm.continuous.continuousAt.preimage_mem_nhds
      ((χ z).open_source.mem_nhds (hχ z)), (q w).open_source.mem_nhds (hmem w)] with y hy hy'
    show Φ.symm y = (χ z).symm (χ z (Φ.symm ((q w).symm (q w y))))
    rw [(q w).left_inv hy']
    exact ((χ z).left_inv hy).symm
  let f : OpenPartialHomeomorph (Restructured cs) ℂ :=
    Φ.toOpenPartialHomeomorph.trans (e.symm.restrOpen (ball 0 r) isOpen_ball).symm
  have hfs : ∀ y, y ∈ f.source ↔ Φ y ∈ e.source ∧ e (Φ y) ∈ ball (0 : ℂ) r := fun y =>
    ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hft : f.target = ball 0 r :=
    (inter_eq_left.2 fun v _ => mem_univ _).trans
      (inter_eq_right.2 (ball_subset_closedBall.trans hrb))
  have heq : ∀ y ∈ f.source, ∀ x, Φ y ∈ (q x).source → q x = e := by
    intro y hy x hx
    obtain ⟨hy, hyr⟩ := (hfs y).1 hy
    by_cases hxK : x ∈ K
    · exact if_pos hxK
    rw [show q x = _ from if_neg hxK] at hx
    exact absurd (⟨e (Φ y), ball_subset_closedBall hyr, e.left_inv hy⟩ : Φ y ∈ K) hx.2
  have hcf : ∀ y ∈ f.source,
      DifferentiableAt ℂ (fun v => χ y (Φ.symm (e.symm v))) (e (Φ y)) ∧
        DifferentiableAt ℂ (fun v => e (Φ ((χ y).symm v))) (χ y y) := by
    intro y hy
    have h := (hcompat (Φ y) (Φ y)).2.2.2 (Φ y) ⟨hmem _, hχ y⟩ fun i j hi hj => by
      rw [heq y hy i hi, heq y hy j hj]
      refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds (e.map_source ((hfs y).1 hy).1)] with v hv
      exact e.right_inv hv
    rw [heq y hy (Φ y) (hmem _)] at h
    exact h
  refine ⟨Restructured cs, instTopologicalSpaceRestructured cs,
    instChartedSpaceComplexRestructured cs, hR', Φ, f, hΦ, hΦ', hft, fun z _ => rfl,
    fun y hy => ?_, fun v hv => ?_⟩
  · refine MDifferentiableAt.mdifferentiableWithinAt ?_
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((fun v => e (Φ ((χ y).symm v))) ∘ χ y) y :=
      MDifferentiableAt.comp y (hcf y hy).2.mdifferentiableAt
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ y) (hχ y))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(χ y).open_source.mem_nhds (hχ y)] with x hx
    show e (Φ x) = e (Φ ((χ y).symm (χ y x)))
    rw [(χ y).left_inv hx]
  · refine MDifferentiableAt.mdifferentiableWithinAt ?_
    set y := f.symm v
    have hy : y ∈ f.source := f.map_target hv
    have hev : e (Φ y) = v := f.right_inv hv
    have h := (hcf y hy).1
    rw [hev] at h
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((χ y).symm ∘ fun u => χ y (Φ.symm (e.symm u))) v := by
      refine MDifferentiableAt.comp v ?_ h.mdifferentiableAt
      exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y)
        ((χ y).map_source (hχ y))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(f.continuousAt_symm hv).preimage_mem_nhds
      ((χ y).open_source.mem_nhds (hχ y))] with u hu
    show Φ.symm (e.symm u) = (χ y).symm (χ y (Φ.symm (e.symm u)))
    exact ((χ y).left_inv hu).symm

end FloerTheory.BorderedUniqueness
