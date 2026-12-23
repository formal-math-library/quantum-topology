/-
The equation of a model at a twisted curve moved to its source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.LiftEquation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelCharts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.WeakEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelFamily

/-!
# The equation at a moved twisted curve

A twisted curve moved to an open part of a source by an injective continuous map over a deformed
projection solves there the equation of a twisted curve over that projection.  In the charts of a
model what the twist makes of a solution is smooth and solves the equation of a curve, so the
equation of the model vanishes almost everywhere at the sections that stand for a solution.

## Main results

* `BorderedFloer.Isotopy.IsCurveData.solvesAt_of_lift`: moved curves are solutions.
* `BorderedFloer.Isotopy.solvesAt_chart`, `BorderedFloer.Isotopy.reading_of_solvesAt`: solutions in
  the charts of a model.
* `BorderedFloer.Isotopy.CurveModel.ae_jetExpr_eq_zero_of_solvesAt`,
  `BorderedFloer.Isotopy.CurveModel.ae_jetExpr_eq_zero_of_solution`: sections of solutions.
* `BorderedFloer.Isotopy.CurveModel.ae_jetExpr_eq_zero_of_lift`: those of moved curves.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover EuclideanHalfSpace
open StableMappingClass.Moduli BorderedRiemannSurface DiscBranchedCover BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

section Lift

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {V : Set H.Surface} {v : X → ℂ} {Pm Pp : Set X} {ι κ : Type}
  [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : D.Parameter}
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {K : H.StructureFamily} {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set X'} {u' : X' → H.Surface}
  {v' : X' → ℂ} {Φ : X → X'}

/-- **Moved curves solve the equation.**  A curve moved to an open part of a source by an injective
continuous map over a regular deformed projection solves its equation there. -/
theorem IsCurveData.solvesAt_of_lift (h' : IsCurveData H K x' y' ρ' Pm' Pp' E' u' v')
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hv : IsStripMap v Pm Pp) (hreg : D.IsRegular b)
    (hadapt : let w := D.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    {Ω : Set X} (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω) (hinj : InjOn Φ Ω)
    (hside : ∀ r ∈ Ω, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hvΦ : ∀ r ∈ Ω, r ∉ Pm ∪ Pp → v' (Φ r) = D.deform b r) {q : X} (hq : q ∈ Ω) :
    SolvesAt H D K b (u' ∘ Φ) q := by
  have := h'.source.1
  have := h'.source.2
  obtain ⟨C, hC⟩ := hadapt
  let _ : ChartedSpace (EuclideanHalfSpace 2) X := cs
  intro e he z hz ht hzq
  have hint : ∀ a : ℂ, 0 < a.im → ofComplex a ∈ e.target → param e a ∉ (𝓡∂ 2).boundary X :=
    fun a ha ht h => by
      have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨ha.le, ht⟩)).2 h
      rw [coord_param e ⟨ha.le, ht⟩] at h1
      exact ha.ne' h1
  have hqb : q ∉ (𝓡∂ 2).boundary X := hzq ▸ hint z hz ht
  set e₁ := @chartAt (EuclideanHalfSpace 2) _ X _ C q
  have he₁ : e₁ ∈ C.atlas := @chart_mem_atlas (EuclideanHalfSpace 2) X _ _ C q
  have hqe₁ : q ∈ e₁.source := @mem_chart_source (EuclideanHalfSpace 2) X _ _ C q
  set e₂ := chartAt (EuclideanHalfSpace 2) (Φ q)
  have he₂ : e₂ ∈ atlas (EuclideanHalfSpace 2) X' := chart_mem_atlas _ _
  have hqe₂ : Φ q ∈ e₂.source := mem_chart_source _ _
  have hTt : ofComplex z ∈ (e.symm ≫ₕ e₁).source := ⟨ht, by
    show param e z ∈ e₁.source
    rw [hzq]
    exact hqe₁⟩
  -- the change to the adapted structure
  set g : ℂ → ℂ := fun a => coord e₁ (param e a)
  have hgd : ContDiffAt ℝ ∞ g z :=
    (contDiffOn_change (IsManifold.subset_maximalAtlas he) (hC.subset_maximalAtlas he₁)).contDiffAt
      ((isOpen_inner e e₁).mem_nhds ⟨hz, hTt⟩)
  have hgI : ∀ w, fderiv ℝ g z (pulledStructure (fun a => D.deform b (param e a)) z w) =
      Complex.I * fderiv ℝ g z w :=
    fun w => D.fderiv_change_pulledStructure hv hreg hC he he₁ hz hTt w
  -- the lift
  have hiff : ∀ r, r ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 2) X _ C ↔
      r ∈ (𝓡∂ 2).boundary X := fun r =>
    @BorderedRiemannSurface.IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC r
  set z₁ := coord e₁ q with hz₁_def
  have hz₁ : 0 < z₁.im := (coord_im_nonneg e₁ q).lt_of_ne fun h0 => hqb ((hiff q).1
    ((@coord_im_eq_zero_iff X _ C hC.surface.toIsManifold e₁ he₁ q hqe₁).1 h0.symm))
  have hin : ∀ r ∈ Ω, r ∉ (𝓡∂ 2).boundary X → Φ r ∉ (𝓡∂ 2).boundary X' ∧
      v' (Φ r) = D.deform b r := fun r hrΩ hr =>
    ⟨fun h => hr ((hside r hrΩ).1 h), hvΦ r hrΩ fun h => hr (hv.subset_boundary h)⟩
  have hq₁ : param e₁ z₁ = q := param_coord e₁ hqe₁
  have hgz : g z = z₁ := by
    show coord e₁ (param e z) = _
    rw [hzq]
  set Λ : ℂ → ℂ := fun a => coord e₂ (Φ (param e₁ a))
  have hΛ : ∀ a, 0 < a.im → ofComplex a ∈ e₁.target → param e₁ a ∈ Ω → Φ (param e₁ a) ∈ e₂.source →
      DifferentiableAt ℂ Λ a := fun a ha ha₁ haΩ ha₂ =>
    @IsStripMap.differentiableAt_lift X' _ _ _ _ v' Pm' Pp' X _ C hC.surface h'.isStripMap
      (D.deform b) hC.holomorphic Φ Ω hΩ hΦ hinj
      (fun r hrΩ hr => hin r hrΩ fun h => hr ((hiff r).2 h)) e₁ he₁ e₂ he₂ a ha ha₁ haΩ ha₂
  have hWo : IsOpen ({a : ℂ | 0 < a.im} ∩
      (ofComplex ⁻¹' e₁.target ∩ param e₁ ⁻¹' (Ω ∩ Φ ⁻¹' e₂.source))) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((continuousOn_param e₁).isOpen_inter_preimage (isOpen_preimage_target e₁)
        (hΦ.isOpen_inter_preimage hΩ e₂.open_source))
  have hW₁ : z₁ ∈ {a : ℂ | 0 < a.im} ∩
      (ofComplex ⁻¹' e₁.target ∩ param e₁ ⁻¹' (Ω ∩ Φ ⁻¹' e₂.source)) :=
    ⟨hz₁, (coord_mem_half e₁ hqe₁).2, by
      show param e₁ z₁ ∈ Ω ∩ Φ ⁻¹' e₂.source
      rw [hq₁]
      exact ⟨hq, hqe₂⟩⟩
  have hΛs : ContDiffAt ℝ ∞ Λ z₁ :=
    ((DifferentiableOn.contDiffOn (fun a ha => (hΛ a ha.1 ha.2.1 ha.2.2.1
      ha.2.2.2).differentiableWithinAt) hWo).contDiffAt (hWo.mem_nhds hW₁)).restrict_scalars ℝ
  -- the curve in its own chart
  have hz₂q : Λ (g z) = coord e₂ (Φ q) := by
    show coord e₂ (Φ (param e₁ (g z))) = _
    rw [hgz, hq₁]
  have hz₂ : 0 < (Λ (g z)).im ∧ ofComplex (Λ (g z)) ∈ e₂.target := by
    rw [hz₂q]
    exact ⟨(coord_im_nonneg e₂ _).lt_of_ne fun h0 =>
      (hin q hq hqb).1 ((coord_im_eq_zero_iff he₂ hqe₂).1 h0.symm), (coord_mem_half e₂ hqe₂).2⟩
  obtain ⟨hs₂, -, heq₂⟩ := h'.holomorphic e₂ he₂
  have hW : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (H.over v' u' ∘ param e₂) (Λ (g z)) :=
    hs₂.contMDiffAt (((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target e₂)).mem_nhds hz₂)
  have heqW := heq₂ _ hz₂
  have hψ : ContDiffAt ℝ ∞ (Λ ∘ g) z := ContDiffAt.comp z (by rwa [hgz]) hgd
  have hev : H.over (D.deform b) (u' ∘ Φ) ∘ param e =ᶠ[𝓝 z]
      (H.over v' u' ∘ param e₂) ∘ (Λ ∘ g) := by
    have hc : Tendsto (param e) (𝓝 z) (𝓝 q) :=
      hzq ▸ (continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds ht)
    filter_upwards [hc.eventually (((hΦ.isOpen_inter_preimage hΩ e₂.open_source).eventually_mem
      (show q ∈ Ω ∩ Φ ⁻¹' e₂.source from ⟨hq, hqe₂⟩)).and (e₁.open_source.eventually_mem hqe₁)),
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz,
      (isOpen_preimage_target e).mem_nhds ht] with a ⟨⟨h1, h2⟩, h3⟩ h4 h5
    show H.twist (D.deform b (param e a)) (u' (Φ (param e a))) =
      H.over v' u' (param e₂ (coord e₂ (Φ (param e₁ (coord e₁ (param e a))))))
    rw [param_coord e₁ h3, param_coord e₂ h2, ← (hin _ h1 (hint a h4 h5)).2]
  have hψI : ∀ w, fderiv ℝ (Λ ∘ g) z (pulledStructure (fun a => D.deform b (param e a)) z w) =
      Complex.I * fderiv ℝ (Λ ∘ g) z w := fun w => by
    have hΛd : ∀ w, fderiv ℝ Λ (g z) w = deriv Λ (g z) * w := fun w => by
      rw [((hgz ▸ hΛ z₁ hW₁.1 hW₁.2.1 hW₁.2.2.1 hW₁.2.2.2 : DifferentiableAt ℂ Λ (g z)
        ).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp [mul_comm]
    rw [fderiv_comp z ((hgz ▸ hΛs : ContDiffAt ℝ ∞ Λ (g z)).differentiableAt (by simp))
      (hgd.differentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, hΛd, hgI]
    ring
  have hfz : H.over (D.deform b) (u' ∘ Φ) (param e z) = H.over v' u' (param e₂ (Λ (g z))) :=
    hev.self_of_nhds
  have hvz : v' (param e₂ (Λ (g z))) = D.deform b (param e z) := by
    rw [hz₂q, param_coord e₂ hqe₂, hzq, (hin q hq hqb).2]
  have hs : (D.deform b (param e z)).re ∈ Icc (0 : ℝ) 1 := by
    rw [← hvz, hz₂q, param_coord e₂ hqe₂]
    exact h'.strip _ fun h => (hin q hq hqb).1 (h'.isStripMap.subset_boundary h)
  refine ⟨(hW.comp z hψ.contMDiffAt).congr_of_eventuallyEq hev, fun w => ?_⟩
  rw [hev.mfderiv_eq, hfz, mfderiv_comp z (hW.mdifferentiableAt (by simp))
    (hψ.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.over v' u' ∘ param e₂) (Λ (g z))
  set A : ℂ →L[ℝ] ℂ := K (D.deform b (param e z)).re (H.over v' u' (param e₂ (Λ (g z))))
  have hM : M Complex.I = A (M 1) := by
    have h2 : M Complex.I = (K (v' (param e₂ (Λ (g z)))).re
      (H.over v' u' (param e₂ (Λ (g z)))) : ℂ →L[ℝ] ℂ) (M 1) := heqW
    rwa [hvz] at h2
  have hA : ∀ a, A (A a) = -a := fun a => hK.1.1 _ hs _ a
  show M (fderiv ℝ (Λ ∘ g) z (pulledStructure (fun a => D.deform b (param e a)) z w)) =
    A (M (fderiv ℝ (Λ ∘ g) z w))
  rw [hψI]
  set a := fderiv ℝ (Λ ∘ g) z w
  have h1 : ∀ c : ℂ, M c = c.re • M 1 + c.im • M Complex.I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  rw [h1 (Complex.I * a), h1 a, map_add, map_smul, map_smul, hM, hA]
  simp
  ring

end Lift

variable {k : ℕ} {Z : PointedMatchedCircle k}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U₀ : Set P} {p₀ : P}
  {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

section Chart

variable {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface}
  (M : Strips.CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- **Solutions in a chart of the source.**  A map that solves the equation on a deformed source at
a point inside a chart of a model solves it in the coordinate of the chart. -/
theorem solvesAt_chart (hv : IsStripMap v Pm Pp) {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    {b : M.data.Parameter} {f : X → H.Surface} {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ M.offEast i)
    (h : Strips.SolvesAt H M.data K b f (chartPoint (M.cover.chart i) x)) :
    let g := f ∘ (M.cover.chart i).invFun
    let F := chartModel M.data M.disc M.scale i b
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (toC x) ∧ ∀ w : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (toC x) (pulledStructure F (toC x) w) : ℂ) =
        K (F (toC x)).re (g (toC x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (toC x) w) := by
  intro g F
  obtain ⟨hxs, hqi, hqE⟩ := M.of_mem_offEast hx
  set c₁ := M.cover.chart i
  set q := chartPoint c₁ x
  have hw : toC x ∈ c₁.region ∩ openStrip := by
    refine ⟨hxs.2, ?_⟩
    have := mem_interior_strip_iff.1 hx.1.1
    exact ⟨this.1, this.2⟩
  have hqb : q ∉ (𝓡∂ 2).boundary X := M.chartPoint_notMem_boundary hv hx
  set e := chartAt (EuclideanHalfSpace 2) q with he_def
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  set T : ℂ → ℂ := fun a => coord e (c₁.invFun a)
  have hT : DifferentiableAt ℂ T (toC x) := c₁.differentiableAt_coord_symm he hw hqe
  have hz : 0 < (T (toC x)).im := (coord_im_nonneg e q).lt_of_ne fun h0 =>
    hqb ((coord_im_eq_zero_iff he hqe).1 h0.symm)
  have hTt : ofComplex (T (toC x)) ∈ e.target := (coord_mem_half e hqe).2
  have hTq : param e (T (toC x)) = q := param_coord e hqe
  have hTev : ∀ᶠ a in 𝓝 (toC x), a ∈ c₁.target ∧ c₁.invFun a ∈ e.source ∧
      param e (T a) = c₁.invFun a := by
    have hct := (c₁.continuousOn_invFun.mono c₁.isOpen_inner.2).continuousAt
      (c₁.isOpen_inner.1.mem_nhds hw)
    filter_upwards [c₁.isOpen_inner.1.mem_nhds hw,
      hct.eventually (e.open_source.mem_nhds hqe)] with a ha hae
    exact ⟨c₁.isOpen_inner.2 ha, hae, param_coord e hae⟩
  have hTs : ContDiffAt ℝ ∞ T (toC x) := by
    have hWo : IsOpen (c₁.region ∩ openStrip ∩ c₁.invFun ⁻¹' e.source) :=
      (c₁.continuousOn_invFun.mono c₁.isOpen_inner.2).isOpen_inter_preimage c₁.isOpen_inner.1
        e.open_source
    refine ((DifferentiableOn.contDiffOn (fun a ha => ?_) hWo).contDiffAt
      (hWo.mem_nhds ⟨hw, hqe⟩)).restrict_scalars ℝ
    exact (c₁.differentiableAt_coord_symm he ha.1 ha.2).differentiableWithinAt
  -- the structures
  set d : ℂ → ℂ := fun a => M.data.deform b (param e a)
  have hFd : F =ᶠ[𝓝 (toC x)] d ∘ T := hTev.mono fun a ha => by
    rw [Function.comp_apply]
    show F a = M.data.deform b (param e (T a))
    rw [ha.2.2, ← M.model_coord b (c₁.map_target' ha.1), c₁.right_inv' ha.1]
  have hψ : DifferentiableAt ℂ (fun a => c₁.toFun (param e a)) (T (toC x)) :=
    c₁.holomorphic e he _ hz hTt (hTq.symm ▸ hqi)
  have hdd : DifferentiableAt ℝ d (T (toC x)) := by
    refine ((((M.contDiff_chartModel i b).differentiable (by simp)) _).comp _
      (hψ.restrictScalars ℝ)).congr_of_eventuallyEq ?_
    have hp : ∀ᶠ a in 𝓝 (T (toC x)), param e a ∈ c₁.source :=
      ((continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hTt)).eventually
        (c₁.open_source.mem_nhds (hTq.symm ▸ hqi))
    filter_upwards [hp] with a ha
    exact (M.model_coord b ha).symm
  have hST : ∀ w, deriv T (toC x) * pulledStructure F (toC x) w =
      pulledStructure d (T (toC x)) (deriv T (toC x) * w) := fun w => by
    rw [pulledStructure_congr hFd]
    rcases eq_or_ne (deriv T (toC x)) 0 with h0 | h0
    · simp [h0]
    · exact pulledStructure_comp hdd hT.hasDerivAt h0 w
  have hTd : ∀ w, fderiv ℝ T (toC x) w = deriv T (toC x) * w := fun w => by
    rw [(hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  obtain ⟨hs, heq⟩ := h e he _ hz hTt hTq
  have hev : g =ᶠ[𝓝 (toC x)] (f ∘ param e) ∘ T := hTev.mono fun a ha => by
    show f (c₁.invFun a) = f (param e (T a))
    rw [ha.2.2]
  refine ⟨(hs.comp _ hTs.contMDiffAt).congr_of_eventuallyEq hev, fun w => ?_⟩
  have hFx : F (toC x) = d (T (toC x)) := hFd.self_of_nhds
  have hgx : g (toC x) = f (param e (T (toC x))) := hev.self_of_nhds
  rw [hev.mfderiv_eq, hFx, hgx, mfderiv_comp _ (hs.mdifferentiableAt (by simp))
    (hTs.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e) (T (toC x))
    (fderiv ℝ T (toC x) (pulledStructure F (toC x) w)) : ℂ) = K (d (T (toC x))).re
      (f (param e (T (toC x)))) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ param e) (T (toC x))
        (fderiv ℝ T (toC x) w))
  rw [hTd, hTd, hST]
  exact heq _

/-- **Solutions in charts.**  In a chart of the surface at its value a solution solves the equation
of a curve over the model of the deformed projection. -/
theorem reading_of_solvesAt (hv : IsStripMap v Pm Pp) {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    {b : M.data.Parameter} {f : X → H.Surface} {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ M.offEast i)
    (h : Strips.SolvesAt H M.data K b f (chartPoint (M.cover.chart i) x))
    {c : OpenPartialHomeomorph H.Surface ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hmem : f (chartPoint (M.cover.chart i) x) ∈ c.source) :
    let U := fun a => c (f (chartPoint (M.cover.chart i) a))
    let F := chartModel M.data M.disc M.scale i b
    ContDiffAt ℝ ∞ U x ∧ ∀ w : ℂ,
      fderiv ℝ U x (Complex.equivRealProdCLM (pulledStructure F (toC x) w)) =
        chartCoeff c (fun _ => K (F (toC x)).re) (0, U x)
          (fderiv ℝ U x (Complex.equivRealProdCLM w)) := by
  intro U F
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨hs, heq⟩ := solvesAt_chart M hv hx h
  set g := f ∘ (M.cover.chart i).invFun
  have hcg : ContDiffAt ℝ ∞ (c ∘ g) (toC x) := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (toC x) (contMDiffAt_of_mem_maximalAtlas hc hmem) hs)
  have hUd : ∀ w : ℂ, fderiv ℝ U x (Complex.equivRealProdCLM w) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (g (toC x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (toC x) w) : ℂ) := by
    intro w
    show fderiv ℝ ((c ∘ g) ∘ toC) x _ = _
    rw [fderiv_comp x (hcg.differentiableAt (by simp)) toC.differentiableAt,
      ContinuousLinearEquiv.fderiv, ← mfderiv_eq_fderiv, mfderiv_comp (toC x)
        ((contMDiffAt_of_mem_maximalAtlas hc hmem).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))]
    simp
    rfl
  refine ⟨hcg.comp x toC.contDiff.contDiffAt, fun w => ?_⟩
  rw [hUd, hUd]
  exact (congrArg _ (heq w)).trans (chartCoeff_mfderiv hc hmem (K (F (toC x)).re) 0 _).symm

end Chart

namespace CurveModel

open Linear

variable {H : TwistedDiagram Z} {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface}
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Solutions are zeros.**  On an open part under a chart where the cut-off of the coefficients is
one, the equation of a small section that stands for a solution on a regular deformed source
vanishes almost everywhere. -/
theorem ae_jetExpr_eq_zero_of_solvesAt (hv : IsStripMap v Pm Pp) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2) {i : Fin M.cover.size}
    (ξ : TR.StripSections 1 p) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOi : O ⊆ M.offEast i)
    (hχ : ∀ x ∈ O, M.cutoff i x = 1)
    (hre : ∀ x ∈ O, (M.data.deform b.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    {f : X → H.Surface} (hξ : ∀ x ∈ O, ‖CR.rep ξ x‖ < M.radius ∧
      M.point i (chartPoint (M.cover.chart i) x) (CR.rep ξ x) = f (chartPoint (M.cover.chart i) x))
    (hs : ∀ x ∈ O, SolvesAt H M.data (J b.1) b.2 f (chartPoint (M.cover.chart i) x)) :
    ∀ᵐ x ∂volume.restrict O, TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet ξ x) = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let C := M.cover.chart i
  let F := chartModel M.data M.disc M.scale i b.2
  let W := fun x => H.over (M.data.deform b.2) f (chartPoint C x)
  have hF : ∀ x ∈ O, F (toC x) = M.data.deform b.2 (chartPoint C x) := fun x hx => by
    obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast (hOi hx)
    rw [← (M.chartPoint_mem hxs).2]
    exact M.model_coord b.2 hq
  have hval : ∀ x ∈ O, M.movedPoint b.2 i x (CR.rep ξ x) = W x := fun x hx => by
    show H.twist (F (toC x)) _ = _
    rw [hF x hx, (hξ x hx).2]
  have hWc : ContinuousOn W O := fun x hx =>
    ((solvesAt_chart M.toCurveModel hv (hOi hx) (hs x hx)).1.continuousAt.comp
      toC.continuous.continuousAt).continuousWithinAt
  rw [ae_restrict_iff' hO.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  have hx₀O : x₀ ∈ O := by
    by_contra h
    exact hx₀ fun h' => absurd h' h
  let ψ := chartAt ℂ (W x₀)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.chart_mem_maximalAtlas _
  let O' := O ∩ W ⁻¹' ψ.source
  have hO' : IsOpen O' := hWc.isOpen_inter_preimage hO ψ.open_source
  have hlift := fun x (hx : x ∈ O') =>
    reading_of_solvesAt M.toCurveModel hv (hOi hx.1) (hs x hx.1) hψ hx.2
  obtain ⟨-, gs, gt, hgs, hgt, hLp, hiff⟩ := M.weak_equation_of_section hψ hb ξ hO'
    (inter_subset_left.trans hOi) (fun x hx => hχ x hx.1) (fun x hx => hre x hx.1)
    (fun x hx => (hξ x hx.1).1) fun x hx => by
      rw [hval x hx.1]
      exact hx.2
  let U := fun x => ψ (W x)
  have hU : ContDiffOn ℝ 1 U O' := fun x hx =>
    ((hlift x hx).1.of_le (by simp)).contDiffWithinAt
  have hae : (fun x => ψ (M.movedPoint b.2 i x (CR.rep ξ x))) =ᵐ[volume.restrict O'] U :=
    (ae_restrict_mem hO'.measurableSet).mono fun x hx => congrArg ψ (hval x hx.1)
  have h1 := ae_eq_fderiv_of_hasWeakPartial hO' hU (hgs.congr hae EventuallyEq.rfl)
    fun S hS hSc => (hLp S hS hSc).1
  have h2 := ae_eq_fderiv_of_hasWeakPartial hO' hU (hgt.congr hae EventuallyEq.rfl)
    fun S hS hSc => (hLp S hS hSc).2
  have hzero : ∀ᵐ x ∂volume.restrict O',
      TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet ξ x) = 0 := by
    filter_upwards [hiff, h1, h2, ae_restrict_mem hO'.measurableSet] with x hx e1 e2 hxO
    refine hx.1 ?_
    obtain ⟨hS, hq⟩ := pulledStructure_facts (f := F) (z := toC x)
      ((M.regular_chartModel hreg i _).imp_right fun h => h.self_of_nhds)
    have hA : ∀ a, chartCoeff ψ (fun _ => J b.1 (F (toC x)).re) (0, U x)
        (chartCoeff ψ (fun _ => J b.1 (F (toC x)).re) (0, U x) a) = -a :=
      chartCoeff_sq hψ (ψ.map_source hxO.2) fun a =>
        (M.split _ hb.1).1.1 _ (hF x hxO.1 ▸ hre x hxO.1) _ a
    have key := (deformed_equation_iff
      (M := (fderiv ℝ U x).comp Complex.equivRealProdCLM.toContinuousLinearMap) hA hS hq.ne').1
        (hlift x hxO).2
    rw [e1, e2, hval x hxO.1]
    simpa using key
  rw [ae_restrict_iff' hO'.measurableSet, ae_iff] at hzero
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds ⟨hx₀O, mem_chart_source ℂ _⟩))
    self_mem_nhdsWithin, measure_mono_null (fun x hx => ?_) hzero⟩
  exact fun h => hx.2 fun _ => h hx.1

omit [BorderedRiemannSurface X] in
/-- Where the cut-off is one the coefficients of the model with a constant family are those of its
path. -/
theorem jetExpr_withFamily_eq {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hK : K ∈ H.structuresSplitOver V)
    (hKs : ∀ x₀, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => PathCoefficients.coefficients K x₀ q.2)
      ((univ : Set ℝ) ×ˢ PathSpace.chartDomain ℂ x₀))
    {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ strip ∩ chartPart (M.cover.chart i))
    (h1 : M.cutoff i x = 1) (b : M.data.Parameter) {j : TR.Jet 1}
    (hj : j.1 ∈ ball (0 : Fin 1 → ℂ) M.radius) :
    let M' := M.withFamily (J' := fun _ : ℝ => K) hKs isOpen_univ (mem_univ 0) fun _ _ => hK
    TR.jetExpr (M'.lead i) (M'.zero i) x (((0 : ℝ), b), j) =
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x (b, j) := by
  intro M'
  suffices h : M'.pathLead K i x (b, j.1) = M.pathLead K i x (b, j.1) ∧
      M'.pathZero K i x (b, j.1) = M.pathZero K i x (b, j.1) by
    have e1 := congrFun (congrFun (M'.lead_eq_pathLead i) x) (((0 : ℝ), b), j.1)
    have e2 := congrFun (congrFun (M'.zero_eq_pathZero i) x) (((0 : ℝ), b), j.1)
    simp only [TR.jetExpr, e1, e2, h.1, h.2]
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hi' : Disjoint (M'.cover.nbhd i) E := hi
    have e1 := ((M'.flatData hi').pullLead_facts hx hj).1
    have e2 := ((M.flatData hi).pullLead_facts hx hj).1
    simp only [pathLead, pathZero, if_pos hi, if_pos hi', chartLead, chartZero]
    let b₀ := pulledZero (M.cover.readingChart i)
      (fun L : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface => L) (chartModel M.data M.disc M.scale i)
      (M.expMap i) (M.map i) (chartPart (M.cover.chart i))
    exact ⟨(extend_of_one (b := b₀) h1 e1).1.trans (extend_of_one (b := b₀) h1 e2).1.symm, rfl⟩
  · have hi' : ¬ Disjoint (M'.cover.nbhd i) E := hi
    simp only [pathLead, pathZero, if_neg hi, if_neg hi']
    exact ⟨rfl, rfl⟩

variable {K : H.StructureFamily} {b : M.data.Parameter}

/-- **The equations of the model at a solution.**  At a family whose small readings in a chart stand
for a solution for the path `K` on the open part where the cut-off function is not zero, the
equation for that path vanishes there almost everywhere. -/
theorem ae_jetExpr_eq_zero_of_solution [CompactSpace X] (hv : IsStripMap v Pm Pp)
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hreg : M.data.IsRegular b) {Ω : Set X} (hΩ : IsOpen Ω) {f : X → H.Surface}
    (hf : ∀ q ∈ Ω, SolvesAt H M.data K b f q)
    (hre : ∀ q ∈ Ω, q ∉ Pm ∪ Pp → (M.data.deform b q).re ∈ Icc (0 : ℝ) 1)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hE : E.Finite) (hb : b ∈ M.params) (η : Fin M.cover.size → TR.StripSections 1 p)
    (i : Fin M.cover.size)
    (hη : ∀ x ∈ M.weightPart i, chartPoint (M.cover.chart i) x ∈ Ω →
      let r := combine (M.cover.reading hv (M.isFrame hbd hv)) p η i
      ‖CR.rep r x‖ < M.radius ∧ M.point i (chartPoint (M.cover.chart i) x) (CR.rep r x) =
        f (chartPoint (M.cover.chart i) x)) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      chartPoint (M.cover.chart i) x ∈ Ω →
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0 := by
  let r := combine (M.cover.reading hv (M.isFrame hbd hv)) p η i
  let O := M.weightPart i ∩ chartPoint (M.cover.chart i) ⁻¹' Ω
  have hO : IsOpen O := ((M.cover.chart i).continuousOn_invFun.comp toC.continuous.continuousOn
    fun x hx => mem_target_of_mem_chartPart _ (M.of_mem_offEast hx.1).1)
    |>.isOpen_inter_preimage (M.isOpen_weightPart i) hΩ
  let K' : H.structuresSplitOver V := ⟨K, hK⟩
  have hKs : ∀ x₀, ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℂ) =>
      PathCoefficients.coefficients (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x₀ q.2)
      ((univ : Set ℝ) ×ˢ PathSpace.chartDomain ℂ x₀) := fun x₀ =>
    ((contDiffOn_coefficients_structure K') x₀).comp contDiffOn_snd fun _ h => h.2
  let M' := M.withFamily (J' := fun _ : ℝ => (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)) hKs
    isOpen_univ (mem_univ 0) fun _ _ => hK
  have hcut : ∀ x ∈ O, M.cutoff i x = 1 := fun x hx =>
    (M.cutoff_eq_one (M.of_mem_offEast hx.1.1).1 hx.1.2).1
  have hzero : ∀ᵐ x ∂volume.restrict O,
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x (b, CR.jet r x) = 0 := by
    filter_upwards [M'.ae_jetExpr_eq_zero_of_solvesAt hv (b := ((0 : ℝ), b)) ⟨mem_univ _, hb⟩ hreg
      (i := i) r hO (inter_subset_left.trans inter_subset_left) hcut
      (fun x hx => hre _ hx.2
        (disjoint_left.1 (M.cover.disjoint_source i) (M.of_mem_offEast hx.1.1).2.1))
      (f := f) (fun x hx => hη x hx.1 hx.2) (fun x hx => hf _ hx.2),
      ae_restrict_mem hO.measurableSet,
      ae_mono (Measure.restrict_mono (fun x hx => (M.of_mem_offEast hx.1.1).1.1) le_rfl)
        (CR.rep_ae_eq r)] with x hx hxO hj
    rw [← M.jetExpr_withFamily_eq hK hKs (M.of_mem_offEast hxO.1.1).1 (hcut x hxO) b
      (by rw [mem_ball_zero_iff, hj]; exact (hη x hxO.1 hxO.2).1)]
    exact hx
  -- the edges and the punctures are null
  have hnull : ∀ᵐ x ∂volume.restrict strip,
      x ∉ Complex.equivRealProdCLM '' ((M.cover.chart i).toFun '' E) :=
    ae_restrict_of_ae
      (((hE.image _).image _).countable.ae_notMem volume)
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hO.measurableSet).1 hzero),
    ae_restrict_mem_interior, hnull] with x hx hxi hxE hxt hψ hxΩ
  refine hx ⟨⟨⟨⟨hxi, ((M.cover.chart i).target_eq.subset hxt).1⟩, fun hqE => hxE ?_⟩, hψ⟩, hxΩ⟩
  exact ⟨_, ⟨_, hqE, rfl⟩, by
    show Complex.equivRealProdCLM ((M.cover.chart i).toFun ((M.cover.chart i).invFun (toC x))) = x
    rw [(M.cover.chart i).right_inv' hxt, ContinuousLinearEquiv.apply_symm_apply]⟩

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set X'} {u' : X' → H.Surface}
  {v' : X' → ℂ} {Φ : X → X'}

/-- **The equations of the model at a moved curve.**  At a family whose small readings in a chart
stand for the moved curve on the open part where the cut-off function is not zero, the equation for
the path of the curve vanishes there almost everywhere. -/
theorem ae_jetExpr_eq_zero_of_lift [CompactSpace X] (hv : IsStripMap v Pm Pp)
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h' : IsSimpleCurve H K x' y' ρ' Pm' Pp' E' u' v') (hreg : M.data.IsRegular b)
    (hadapt : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    {Ω : Set X} (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω) (hinj : InjOn Φ Ω)
    (hends : ∀ r ∈ Ω, (Φ r ∈ Pm' ↔ r ∈ Pm) ∧ (Φ r ∈ Pp' ↔ r ∈ Pp))
    (hside : ∀ r ∈ Ω, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hvΦ : ∀ r ∈ Ω, r ∉ Pm ∪ Pp → v' (Φ r) = M.data.deform b r)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hE : E.Finite) (hb : b ∈ M.params) (η : Fin M.cover.size → TR.StripSections 1 p)
    (i : Fin M.cover.size)
    (hη : ∀ x ∈ M.weightPart i, chartPoint (M.cover.chart i) x ∈ Ω →
      let r := combine (M.cover.reading hv (M.isFrame hbd hv)) p η i
      ‖CR.rep r x‖ < M.radius ∧ M.point i (chartPoint (M.cover.chart i) x) (CR.rep r x) =
        u' (Φ (chartPoint (M.cover.chart i) x))) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      chartPoint (M.cover.chart i) x ∈ Ω →
      TR.jetExpr (M.pathLead K i) (M.pathZero K i) x
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0 :=
  M.ae_jetExpr_eq_zero_of_solution hv hK hreg hΩ
    (fun _ hq => h'.toIsCurveData.solvesAt_of_lift hK hv hreg hadapt hΩ hΦ hinj hside hvΦ hq)
    (fun q hqΩ hq => hvΦ q hqΩ hq ▸ h'.strip _ fun h =>
      hq (h.imp (hends q hqΩ).1.1 (hends q hqΩ).2.1)) hbd hE hb η i hη

end CurveModel

end BorderedFloer.Isotopy
