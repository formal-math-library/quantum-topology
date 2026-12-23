/-
Twisted curves read in charts over the strip, up to the edges.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveCharts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Charts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Regularity

/-!
# Twisted curves in charts over the strip

Read in a chart over the strip and in a chart of the surface, the surface projection of a twisted
curve is smooth on the closed strip off east infinity.  Where the twist does nothing to it, as near
the punctures, it solves the planar equation with the coefficients of the path at the first
coordinate of the projection to the strip, edges included.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.contMDiffOn_surface_stripChart`,
  `BorderedFloer.Isotopy.IsSimpleCurve.contMDiffOn_projection_stripChart`: smoothness in a chart.
* `BorderedFloer.Isotopy.IsSimpleCurve.reading_equation`: the equation where nothing is twisted.
* `BorderedFloer.Isotopy.IsSimpleCurve.endReading_equation`: the Cauchy-Riemann equation of the
  reading in the chart at the puncture.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer EuclideanHalfSpace StripCover CauchyTransform
open DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy.IsSimpleCurve

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
include hJ h

variable (c : StripChart v) (hc : Disjoint c.source (Pm ∪ Pp))
include hc

/-- In a chart over the strip the surface projection is smooth up to the edges off the punctures
at east infinity. -/
theorem contMDiffOn_surface_stripChart :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ c.invFun) (c.target ∩ c.invFun ⁻¹' Eᶜ) := by
  intro w hw
  refine (h.contMDiffAt_surface hJ fun hq => ?_).comp_contMDiffWithinAt w
    ((contMDiffOn_stripChart_symm h.isStripMap c hc w hw.1).mono inter_subset_left)
  exact hq.elim (fun hp => disjoint_left.1 hc (c.map_target' hw.1) hp) hw.2

omit hJ in
/-- In a chart over the strip the projection to the strip is smooth up to the edges. -/
theorem contMDiffOn_projection_stripChart :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (v ∘ c.invFun) c.target := fun w hw =>
  (CurveRegularity.contMDiffAt_stripMap h.isStripMap
    (disjoint_left.1 hc (c.map_target' hw))).comp_contMDiffWithinAt w
      (contMDiffOn_stripChart_symm h.isStripMap c hc w hw)

/-- **The equation up to the edges.**  In a smooth chart of the surface the reading of the curve is
smooth on the closed strip off east infinity, and near the points where the twist does nothing to
the curve it solves the planar equation of the path at the first coordinate of the projection. -/
theorem reading_equation {b : OpenPartialHomeomorph H.Surface ℂ}
    (hba : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    let π := fun a : ℝ × ℝ => c.invFun (Complex.equivRealProdCLM.symm a)
    let f := fun a => b (u (π a))
    let σ := fun a => (v (π a)).re
    let S := {a : ℝ × ℝ | Complex.equivRealProdCLM.symm a ∈ c.target ∧ π a ∉ E ∧
      u (π a) ∈ b.source}
    ContDiffOn ℝ ∞ f S ∧ ContDiffOn ℝ ∞ σ S ∧ UniqueDiffOn ℝ S ∧ ∀ a ∈ S,
      (∀ᶠ z in 𝓝[S] a, H.twist (v (π z)) (u (π z)) = u (π z)) →
      fderivWithin ℝ f S a (1, 0) +
        CurveBootstrap.chartAlong b J σ (a, f a) (fderivWithin ℝ f S a (0, 1)) = 0 := by
  intro π f σ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap with hL
  have hES : ∀ a ∈ S, L a ∈ c.target ∩ c.invFun ⁻¹' Eᶜ := fun a ha => ⟨ha.1, ha.2.1⟩
  have hgS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun a => u (π a)) S :=
    (h.contMDiffOn_surface_stripChart hJ c hc).comp L.contDiff.contMDiff.contMDiffOn hES
  have hf : ContDiffOn ℝ ∞ f S :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hba).comp hgS
      fun a ha => ha.2.2)
  have hσ : ContDiffOn ℝ ∞ σ S :=
    Complex.reCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      ((h.contMDiffOn_projection_stripChart c hc).comp L.contDiff.contMDiff.contMDiffOn
        fun a ha => ha.1))
  -- the domain is a relatively open part of the strip, and its interior part is dense in it
  obtain ⟨O, hO, hSO⟩ : ∃ O, IsOpen O ∧ S = HeegaardFloer.strip ∩ O := by
    have hcont : ContinuousOn (c.invFun ∘ L) (L ⁻¹' c.target) :=
      c.continuousOn_invFun.comp L.continuous.continuousOn (mapsTo_preimage L c.target)
    obtain ⟨O, hO, hOS⟩ := continuousOn_iff'.1 hcont (Eᶜ ∩ u ⁻¹' b.source)
      ((h.punctures.1.subset subset_union_right).isClosed.isOpen_compl.inter
        (b.open_source.preimage h.continuous.1))
    refine ⟨L ⁻¹' c.region ∩ O, (c.open_region.preimage L.continuous).inter hO, ?_⟩
    ext a
    have h1 : L a ∈ c.target ↔ L a ∈ c.region ∧ a ∈ HeegaardFloer.strip := by
      rw [c.target_eq]
      simp [closedStrip, HeegaardFloer.strip, hL, Complex.equivRealProdCLM_symm_apply]
    have h2 := Set.ext_iff.1 hOS a
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Function.comp_apply] at h2 h1 ⊢
    show L a ∈ c.target ∧ π a ∉ E ∧ u (π a) ∈ b.source ↔ _
    tauto
  have hud : UniqueDiffOn ℝ S := by
    rw [hSO]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter hO
  refine ⟨hf, hσ, hud, fun a ha hstill => ?_⟩
  have hin : ∀ a ∈ S ∩ interior HeegaardFloer.strip,
      (∀ᶠ z in 𝓝[S] a, H.twist (v (π z)) (u (π z)) = u (π z)) → fderivWithin ℝ f S a (1, 0) +
      CurveBootstrap.chartAlong b J σ (a, f a) (fderivWithin ℝ f S a (0, 1)) = 0 := by
    rintro a ⟨ha, hai⟩ hstill
    have hmem : S ∈ 𝓝 a := hSO ▸ inter_mem (mem_interior_iff_mem_nhds.1 hai)
      (hO.mem_nhds (hSO.subset ha).2)
    rw [nhdsWithin_eq_nhds.2 hmem] at hstill
    have hw : L a ∈ c.region ∩ openStrip := by
      refine ⟨(c.target_eq.subset ha.1).1, ?_⟩
      simpa [HeegaardFloer.strip, interior_prod_eq, openStrip, hL,
        Complex.equivRealProdCLM_symm_apply] using hai
    have hcv := (h.isInsideCurve hJ).isSurfaceCurveOn_stripChart c
    have hev : H.moving Pm Pp u v ∘ c.invFun =ᶠ[𝓝 (L a)] u ∘ c.invFun := by
      filter_upwards [(Complex.equivRealProdCLM.continuous.tendsto' (L a) a
        (Complex.equivRealProdCLM.apply_symm_apply a)).eventually hstill, hcv.isOpen.mem_nhds hw]
        with z hz hzw
      refine (TwistedDiagram.moving_of_notMem
        (disjoint_left.1 hc (c.map_target' (c.isOpen_inner.2 hzw)))).trans ?_
      simpa only [π, ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply] using hz
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun a => u (π a)) a :=
      ((hgS a ha).contMDiffAt hmem).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ c.invFun) (L a) :=
      (((hcv.smooth _ hw).contMDiffAt (hcv.isOpen.mem_nhds hw)).congr_of_eventuallyEq
        hev.symm).mdifferentiableAt (by simp)
    rw [fderivWithin_of_mem_nhds hmem]
    refine CurveBootstrap.planar_equation hJ.1 hba hd ha.2.2
      (Ioo_subset_Icc_self (hcv.strip _ hw)) ?_
    have hdv : ∀ e, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun a => u (π a)) a e =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ c.invFun) (L a) (L e) := fun e => by
      rw [show (fun a => u (π a)) = (u ∘ c.invFun) ∘ L from rfl,
        mfderiv_comp a hgd L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
      rfl
    have h1 : L (1, 0) = 1 := by simp [hL, Complex.equivRealProdCLM_symm_apply]
    have h2 : L (0, 1) = Complex.I := by simp [hL, Complex.equivRealProdCLM_symm_apply]
    have heq := hcv.equation _ hw
    rw [hev.mfderiv_eq] at heq
    rw [hev.self_of_nhds] at heq
    have h3 := (hdv (0, 1)).trans (congrArg _ h2)
    have h4 := (hdv (1, 0)).trans (congrArg _ h1)
    exact h3.trans (heq.trans (congrArg _ h4.symm))
  -- both sides are continuous on the domain
  have hd1 : ∀ e, ContinuousOn (fun a => fderivWithin ℝ f S a e) S := fun e =>
    (hf.continuousOn_fderivWithin hud (by simp)).clm_apply continuousOn_const
  have hco : ContinuousOn (fun a => CurveBootstrap.chartAlong b J σ (a, f a)) S :=
    (FloerAnalysis.continuousOn_chartCoeff_pathFamily
      (P := fun _ : Unit => (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)) continuous_const
      (fun _ => hJ.1) hba 0).comp
      (continuousOn_const.prodMk (hσ.continuousOn.prodMk hf.continuousOn))
      fun a ha => ⟨mem_univ (), h.strip _ (disjoint_left.1 hc (c.map_target' ha.1)),
        b.map_source ha.2.2⟩
  obtain ⟨O', hO', haO', hstill'⟩ := mem_nhdsWithin.1 (eventually_eventually_nhdsWithin.2 hstill)
  have hcl : a ∈ closure (S ∩ (interior HeegaardFloer.strip ∩ O')) := by
    obtain ⟨ha1, ha2⟩ := hSO.subset ha
    have hcvx : Convex ℝ (HeegaardFloer.strip) := (convex_Icc 0 1).prod convex_univ
    have h3 : a ∈ closure (interior HeegaardFloer.strip) :=
      (hcvx.closure_interior_eq_closure_of_nonempty_interior
        ⟨(1 / 2, 0), by norm_num [HeegaardFloer.strip, interior_prod_eq]⟩).symm.subset
          (subset_closure ha1)
    refine closure_mono (fun z hz => ?_) ((hO.inter hO').inter_closure ⟨⟨ha2, haO'⟩, h3⟩)
    exact ⟨hSO.symm.subset ⟨interior_subset hz.2, hz.1.1⟩, hz.2, hz.1.2⟩
  have hF : ContinuousOn (fun a => fderivWithin ℝ f S a (1, 0) +
      CurveBootstrap.chartAlong b J σ (a, f a) (fderivWithin ℝ f S a (0, 1))) S :=
    (hd1 _).add (hco.clm_apply (hd1 _))
  have := (hF a ha).mono inter_subset_left |>.mem_closure_image hcl
  refine closure_minimal ?_ isClosed_singleton this
  rintro _ ⟨z, hz, rfl⟩
  exact hin z ⟨hz.1, hz.2.1⟩ (hstill' ⟨hz.2.2, hz.1⟩)

/-- **The equation at east infinity.**  Where the structures are split the reading in the chart at
the puncture is smooth up to the edges off east infinity, does not vanish and solves the
Cauchy-Riemann equation. -/
theorem endReading_equation :
    let π := fun a : ℝ × ℝ => c.invFun (Complex.equivRealProdCLM.symm a)
    let f := fun a => H.endChart (u (π a))
    let S := {a : ℝ × ℝ | Complex.equivRealProdCLM.symm a ∈ c.target ∧ π a ∉ E ∧
      u (π a) ∈ H.endChart.source}
    ContDiffOn ℝ ∞ f S ∧ UniqueDiffOn ℝ S ∧ (∀ a ∈ S, f a ≠ 0) ∧ ∀ a ∈ S, u (π a) ∈ V →
      fderivWithin ℝ f S a (1, 0) + Complex.I * fderivWithin ℝ f S a (0, 1) = 0 := by
  intro π f S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hba : H.endChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    H.endChart.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_endChart H.toAnalyticBorderedDiagram).1
      (contMDiffOn_endChart H.toAnalyticBorderedDiagram).2
  obtain ⟨hf, -, hud, heq⟩ := h.reading_equation hJ c hc hba
  refine ⟨hf, hud, fun a ha => FlatSystem.endChart_ne_zero ha.2.2 fun e =>
    ha.2.1 ((h.eq_puncture_iff _).1 e), fun a ha haV => ?_⟩
  set p := u (π a)
  set σ := fun a => (v (π a)).re
  have hp : H.endChart.symm (f a) = p := H.endChart.left_inv ha.2.2
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H.endChart p :=
    (H.endChart_spec.2.2.2.1 p ha.2.2).mdifferentiableAt (H.endChart.open_source.mem_nhds ha.2.2)
  have key : ∀ w : ℂ, CurveBootstrap.chartAlong H.endChart J σ (a, f a) w = Complex.I * w := by
    intro w
    set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart p with hM
    set M' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart.symm (f a)
    have hw : M (M' w) = w := by
      have h1 := FloerAnalysis.mfderiv_apply_mfderiv_symm hba (H.endChart.map_source ha.2.2) w
      rw [hp] at h1
      exact h1
    have hsplit : (J (σ a) p (M' w) : ℂ) = Complex.I * M' w :=
      (hJ.2 (σ a) (h.strip _ (disjoint_left.1 hc (c.map_target' ha.1)))).2 p haV _
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart (H.endChart.symm (f a)))
      (J (σ a) (H.endChart.symm (f a)) (M' w)) = _
    rw [hp]
    show M (J (σ a) p (M' w)) = _
    calc M (J (σ a) p (M' w)) = M (Complex.I * M' w) := congrArg M hsplit
      _ = Complex.I * M (M' w) :=
          HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hd (M' w)
      _ = _ := by rw [hw]
  rw [← key]
  refine heq a ha ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact H.twist.toFun_of_notMem _ _ (disjoint_right.1 H.twist.disjoint_support hz.2.2)

end BorderedFloer.Isotopy.IsSimpleCurve
