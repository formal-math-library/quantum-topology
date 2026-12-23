/-
The equation of a model at its twisted curve and its derivative in a direction, on the surface.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelCharts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.CurveCharts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelStructure
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelCovariance

/-!
# A model at its curve

Let a differentiable reading stand, in a chart of a model, for the surface projection of a simple
twisted curve.  The fibre derivative carries the equation of the reading to the equation of the
derivative of the curve with the drift, for the structure pulled back by the twist.  So the
equation vanishes at the structure of the curve, and its derivative in a direction `Y` of
perturbation is carried to `Y J - J Y` on the derivative of the moving map along the strip, carried
back by the twist.

## Main results

* `BorderedFloer.Isotopy.CurveModel.fderiv_fibre_jetExpr`: the equation on the surface.
* `BorderedFloer.Isotopy.CurveModel.ae_jetExpr_eq_zero`: the curve is a zero.
* `BorderedFloer.Isotopy.CurveModel.ae_directionExpr_eq`: the derivative in a direction.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface
open Complex (I)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The derivative of a function of a point of the plane along the two axes. -/
private theorem toC_axes : toC ((1, 0) : ℝ × ℝ) = 1 ∧ toC ((0, 1) : ℝ × ℝ) = I := by
  constructor <;> simp [Complex.equivRealProdCLM_symm_apply]

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  {Js : H.StructureFamily} {g₁ g₂ : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

omit [CompactSpace X] in
/-- In a chart both projections of a curve are differentiable at the points inside. -/
private theorem differentiableAt_curve (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.cover.chart i).invFun) (toC x) ∧
      DifferentiableAt ℝ (v ∘ (M.cover.chart i).invFun) (toC x) := by
  set c := M.cover.chart i
  have hz : toC x ∈ c.region ∩ StripCover.openStrip :=
    ⟨hx.1.2, by
      simpa [StripCover.openStrip, complexStrip, Complex.equivRealProdCLM_symm_apply] using
      mem_interior_strip_iff.1 hx.1.1⟩
  have hN : c.target ∈ 𝓝 (toC x) := mem_of_superset (c.isOpen_inner.1.mem_nhds hz) c.isOpen_inner.2
  have hE : ∀ᶠ z in 𝓝 (toC x), c.invFun z ∉ E :=
    (c.continuousOn_invFun.continuousAt hN).eventually
      ((h.punctures.1.subset subset_union_right).isClosed.isOpen_compl.mem_nhds hx.2)
  exact ⟨((h.contMDiffOn_surface_stripChart hJ c (M.cover.disjoint_source i)).contMDiffAt
      (inter_mem hN hE)).mdifferentiableAt (by simp),
    (contMDiffAt_iff_contDiffAt.1 ((h.contMDiffOn_projection_stripChart c
      (M.cover.disjoint_source i)).contMDiffAt hN)).differentiableAt (by simp)⟩

omit [CompactSpace X] in
/-- The derivative of the point of a reading that stands for the curve. -/
private theorem fderiv_fibre_curve (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    {i : Fin M.cover.size} {ξ : ℝ × ℝ → Fin 1 → ℂ} {x : ℝ × ℝ} (hx : x ∈ M.weightPart i)
    (hξ : DifferentiableAt ℝ ξ x) (hball : ‖ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (ξ y) =
      u (chartPoint (M.cover.chart i) y)) (e : ℝ × ℝ) :
    fderiv ℝ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) (x, ξ x)
        (e, fderiv ℝ ξ x e) =
      scalarEquiv.symm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i)
        (u (chartPoint (M.cover.chart i) x))
        (Twist.surfaceDeriv (u ∘ (M.cover.chart i).invFun) (toC x) (toC e)) : ℂ) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let b := M.cover.readingChart i
  let π := (M.cover.chart i).invFun
  have hΦ : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) (x, ξ x) :=
    ((M.fibre_facts i).1.contDiffAt (((M.isOpen_offEast i).prod isOpen_ball).mem_nhds
      ⟨hx.1, mem_ball_zero_iff.2 hball⟩)).differentiableAt (by simp)
  have h1 := (hΦ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hξ.hasFDerivAt)).fderiv
  have hev : (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.fibre i q.1 q.2) ∘ (fun y => (id y, ξ y))
      =ᶠ[𝓝 x] fun y => scalarEquiv.symm (((b : H.Surface → ℂ) ∘ (u ∘ π)) (toC y)) := by
    filter_upwards [(M.isOpen_weightPart i).mem_nhds hx] with y hy
    simp only [Function.comp_apply, Strips.CurveModel.fibre, id_eq, hcurve y hy]
    rfl
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ π) (toC x) :=
    (M.differentiableAt_curve hJ h hx.1).1
  have hq : u (π (toC x)) ∈ b.source :=
    M.cover.mapsTo_readingChart i (M.cover.mem_nbhd (M.of_mem_offEast hx.1).2.1)
  have hbd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b (u (π (toC x))) :=
    ((M.cover.contMDiffOn_readingChart i).1.contMDiffAt
      (b.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hbg : DifferentiableAt ℝ ((b : H.Surface → ℂ) ∘ (u ∘ π)) (toC x) :=
    mdifferentiableAt_iff_differentiableAt.1 (hbd.comp (toC x) hgd)
  have h2 := (scalarEquiv.symm.hasFDerivAt.comp x
    (hbg.hasFDerivAt.comp x toC.hasFDerivAt)).fderiv
  have h3 := DFunLike.congr_fun (h1.symm.trans (hev.fderiv_eq.trans h2)) e
  refine Eq.trans ?_ (h3.trans (congrArg scalarEquiv.symm ?_))
  · simp
  · simp only [← mfderiv_eq_fderiv, mfderiv_comp (toC x) hbd hgd]
    rfl

omit [CompactSpace X] in
/-- In a chart the derivative of the moving map is the twist of that of the curve with the drift,
and this solves the equation of the path pulled back. -/
private theorem twistedDeriv_facts (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i) :
    let q := chartPoint (M.cover.chart i) x
    let π := (M.cover.chart i).invFun
    let δ : ℂ →L[ℝ] ℂ := H.twist.twistedDeriv (u ∘ π) (v ∘ π) (toC x)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.moving Pm Pp u v ∘ π) (toC x) I : ℂ) =
        H.twist.deriv (v q) (u q) (δ I) ∧
      δ I = (H.twist.pull (v q) Js (v q).re (u q) (δ 1) : ℂ) := by
  intro q π δ
  obtain ⟨hud, hvd⟩ := M.differentiableAt_curve hJ h hx
  have hz : toC x ∈ (M.cover.chart i).region ∩ StripCover.openStrip :=
    ⟨hx.1.2, by
      simpa [StripCover.openStrip, complexStrip, Complex.equivRealProdCLM_symm_apply] using
      mem_interior_strip_iff.1 hx.1.1⟩
  have hev : H.moving Pm Pp u v ∘ π =ᶠ[𝓝 (toC x)] fun y => H.twist ((v ∘ π) y) ((u ∘ π) y) := by
    filter_upwards [(M.cover.chart i).isOpen_inner.1.mem_nhds hz] with y hy
    exact TwistedDiagram.moving_of_notMem (disjoint_left.1 (M.cover.disjoint_source i)
      ((M.cover.chart i).map_target' ((M.cover.chart i).isOpen_inner.2 hy)))
  have hd : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.moving Pm Pp u v ∘ π) (toC x) w : ℂ) =
      Twist.surfaceDeriv (fun y => H.twist ((v ∘ π) y) ((u ∘ π) y)) (toC x) w := fun w => by
    rw [hev.mfderiv_eq]
    rfl
  refine ⟨(hd I).trans (DFunLike.congr_fun (H.twist.surfaceDeriv_twisted hud hvd) I), ?_⟩
  refine (H.twist.twisted_equation_iff Js (v q).re hud hvd 1 I).1 ?_
  have heq := ((h.isInsideCurve hJ).isSurfaceCurveOn_stripChart (M.cover.chart i)).equation _ hz
  have hmove : ∀ p, p = H.twist (v q) (u q) → ∀ X : ℂ,
      (Js (v q).re p X : ℂ) = Js (v q).re (H.twist (v q) (u q)) X := by
    rintro p rfl X
    rfl
  refine (hd I).symm.trans (Eq.trans heq ((hmove _ hev.self_of_nhds _).trans ?_))
  exact congrArg (fun X : ℂ => (Js (v q).re (H.twist (v q) (u q)) X : ℂ)) (hd 1)

/-- The sum of the equations of two derivatives is that of the sum. -/
private theorem equation_add (L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (a b c d : Fin 1 → ℂ) :
    a + L b + (c + L d) = a + c + L (b + d) := by
  rw [map_add]
  abel

omit [CompactSpace X] in
/-- **The equation on the surface.**  Where a reading stands for the curve, the fibre derivative
carries the equation at a structure `J c` to that of the curve for `J c` pulled back by the twist,
read in the chart. -/
theorem fderiv_fibre_jetExpr (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    {i : Fin M.cover.size} {ξ : ℝ × ℝ → Fin 1 → ℂ} {x : ℝ × ℝ} (hx : x ∈ M.weightPart i)
    (hξ : DifferentiableAt ℝ ξ x) (hball : ‖ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (ξ y) =
      u (chartPoint (M.cover.chart i) y)) {c : P} (hc : c ∈ U₀) :
    let q := chartPoint (M.cover.chart i) x
    let π := (M.cover.chart i).invFun
    let δ : ℂ →L[ℝ] ℂ := H.twist.twistedDeriv (u ∘ π) (v ∘ π) (toC x)
    let db : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i) (u q)
    fderiv ℝ (M.fibre i x) (ξ x) (TR.jetExpr (M.lead i) (M.zero i) x
        ((c, 0), (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)))) =
      scalarEquiv.symm (db (δ 1) + db (H.twist.pull (v q) (J c) (v q).re (u q) (δ I))) := by
  intro q π δ db
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let b := M.cover.readingChart i
  let F := chartModel M.data M.disc M.scale i
  obtain ⟨hxs, hq, hqE⟩ := M.of_mem_offEast hx.1
  have hdom : ((c, 0) : P × M.data.Parameter) ∈ M.domain := ⟨hc, M.isOpen_params.2.2.2⟩
  have hre : (M.data.deform (0 : M.data.Parameter) q).re ∈ Icc (0 : ℝ) 1 := by
    rw [DeformationData.deform_zero]
    exact h.strip q (disjoint_left.1 (M.cover.disjoint_source i) hq)
  obtain ⟨hl, hz⟩ := M.lead_zero_eq (z := ((c, 0), ξ x)) hx.1 (M.cutoff_eq_one hxs hx.2).1 hdom
    hre (mem_ball_zero_iff.2 hball)
  let jl := equationLead b J F
  let a : TR.Jet 1 := (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1))
  have hinv := ((M.fibre_facts i).2 x hx.1 (ξ x) (mem_ball_zero_iff.2 hball)).1
  have hexpr : fderiv ℝ (M.fibre i x) (ξ x) (TR.jetExpr (M.lead i) (M.zero i) x ((c, 0), a)) =
      fderiv ℝ (M.fibre i x) (ξ x)
        (TR.jetExpr (pullLead (M.fibre i) jl) (pullZero (M.offEast i) (M.fibre i) jl) x
          ((c, 0), a)) + equationTerm b J F x ((c, 0), M.fibre i x (ξ x)) := by
    have h1 : TR.jetExpr (M.lead i) (M.zero i) x ((c, 0), a) =
        TR.jetExpr (pullLead (M.fibre i) jl) (pullZero (M.offEast i) (M.fibre i) jl) x
          ((c, 0), a) + pullTerm (M.fibre i) (equationTerm b J F) x ((c, 0), ξ x) := by
      simp only [TR.jetExpr, a, hl, hz, add_assoc]
      rfl
    rw [h1, map_add, pullTerm, hinv.self_apply_inverse]
  have key := fderiv_jetExpr (M.isOpen_offEast i) isOpen_ball (M.fibre_facts i).1
    (fun y hy w hw => ((M.fibre_facts i).2 y hy w hw).1) jl hx.1 (j := a)
    (mem_ball_zero_iff.2 hball) ((c, 0) : P × M.data.Parameter)
  refine hexpr.trans ?_
  rw [show fderiv ℝ (M.fibre i x) (ξ x) (TR.jetExpr (pullLead (M.fibre i) jl)
    (pullZero (M.offEast i) (M.fibre i) jl) x ((c, 0), a)) = _ from key.symm]
  simp only [a, M.fderiv_fibre_curve hJ h hx hξ hball hcurve, toC_axes]
  have hval : scalarEquiv (M.fibre i x (ξ x)) = b (u q) := by
    rw [M.scalarEquiv_fibre, hcurve x hx]
  have hbq : u q ∈ b.source := M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hq)
  have hev : F (0 : M.data.Parameter) =ᶠ[𝓝 (toC x)] v ∘ π := by
    filter_upwards [Complex.equivRealProdCLM.continuous.continuousAt.eventually
      ((M.isOpen_offEast i).mem_nhds (show Complex.equivRealProdCLM (toC x) ∈ M.offEast i by
        simpa using hx.1))] with z hz
    obtain ⟨hzs, hzq, -⟩ := M.of_mem_offEast hz
    have hz' := M.chartPoint_mem hzs
    rw [chartPoint, ContinuousLinearEquiv.symm_apply_apply] at hz'
    have hm := M.model_coord (0 : M.data.Parameter) hz'.1
    rw [DeformationData.deform_zero, hz'.2] at hm
    exact hm
  have hmod : F (0 : M.data.Parameter) (toC x) = v q := hev.self_of_nhds
  have hhol : wirtingerBar (F (0 : M.data.Parameter)) (toC x) = 0 := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    exacts [(M.flat_data i hi).holomorphic x hxs, (M.east_data i hi).holomorphic x hxs]
  -- the leading coefficient and the drift at images of vectors of the surface
  have hlead : ∀ X : ℂ, jl x ((c, 0), M.fibre i x (ξ x)) (scalarEquiv.symm (db X)) =
      scalarEquiv.symm (db (H.twist.pull (v q) (J c) (v q).re (u q) X)) := fun X => by
    show deformedCoeff b (H.twist.pull (F 0 (toC x)) (J c)) F x (0, M.fibre i x (ξ x)) _ = _
    rw [deformedCoeff_of_holomorphic b _ hhol, hmod]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hval,
      ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg scalarEquiv.symm (chartCoeff_mfderiv
      (b.mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
        (M.cover.contMDiffOn_readingChart i).2) hbq (H.twist.pull (v q) (J c) (v q).re) 0 X)
  have hdrift : ∀ w : ℂ, driftAlong H.twist b F x (0, M.fibre i x (ξ x)) w =
      scalarEquiv.symm (db (H.twist.drift (v q) (u q) (fderiv ℝ (v ∘ π) (toC x) w))) := fun w => by
    refine congrArg scalarEquiv.symm ?_
    show H.twist.driftCoeff b (F 0 (toC x), scalarEquiv (M.fibre i x (ξ x)))
      (fderiv ℝ (F 0) (toC x) w) = _
    rw [hval, hmod, hev.fderiv_eq]
    have hmove : ∀ p, p = u q → ∀ X : ℂ,
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b p (H.twist.drift (v q) p X) : ℂ) =
          db (H.twist.drift (v q) (u q) X) := by
      rintro p rfl X
      rfl
    exact hmove _ (b.left_inv hbq) _
  have hterm : equationTerm b J F x ((c, 0), M.fibre i x (ξ x)) =
      driftAlong H.twist b F x (0, M.fibre i x (ξ x)) 1 +
        jl x ((c, 0), M.fibre i x (ξ x))
          (driftAlong H.twist b F x (0, M.fibre i x (ξ x)) I) := rfl
  rw [hterm, hdrift, hdrift]
  refine (equation_add _ _ _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (map_add scalarEquiv.symm _ _).symm (congrArg _
    (map_add scalarEquiv.symm _ _).symm)).trans ?_
  refine (congrArg₂ (fun X Y : ℂ => scalarEquiv.symm X +
    jl x ((c, 0), M.fibre i x (ξ x)) (scalarEquiv.symm Y)) (map_add db _ _).symm
      (map_add db _ _).symm).trans ?_
  exact (congrArg (scalarEquiv.symm (db (δ 1)) + ·) (hlead (δ I))).trans
    (map_add scalarEquiv.symm _ _).symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The jet of a section that is of class `C¹` is classical at almost all points under a chart. -/
private theorem ae_jet_classical {ξ : TR.StripSections 1 p}
    (hξ : ContDiffOn ℝ 1 (CR.rep ξ) strip) (i : Fin M.cover.size) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart i → DifferentiableAt ℝ (CR.rep ξ) x ∧
      CR.jet ξ x =
        (CR.rep ξ x, fderiv ℝ (CR.rep ξ) x (1, 0), fderiv ℝ (CR.rep ξ) x (0, 1)) := by
  filter_upwards [TR.jet_ae_eq_fderiv (hξ.mono TR.openStrip_subset_strip)] with x hx hxw
  exact ⟨(hξ.contDiffAt (mem_interior_iff_mem_nhds.1 hxw.1.1.1)).differentiableAt one_ne_zero,
    hx⟩

omit [CompactSpace X] in
/-- **The curve is a zero.**  At the structure of the curve the equation of a reading that stands
for it vanishes almost everywhere where the cut-off function of the chart is not zero. -/
theorem ae_jetExpr_eq_zero (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    (hJp : J p₀ = Js) {i : Fin M.cover.size} {ξ : TR.StripSections 1 p}
    (hξ : ContDiffOn ℝ 1 (CR.rep ξ) strip) (hball : ∀ x, ‖CR.rep ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (CR.rep ξ y) =
      u (chartPoint (M.cover.chart i) y)) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart i →
      TR.jetExpr (M.lead i) (M.zero i) x (M.base, CR.jet ξ x) = 0 := by
  filter_upwards [M.ae_jet_classical hξ i] with x hx hxw
  obtain ⟨hd, hjet⟩ := hx hxw
  have key := M.fderiv_fibre_jetExpr hJ h hxw hd (hball x) hcurve M.isOpen_params.2.1
  obtain ⟨e, he⟩ := ((M.fibre_facts i).2 x hxw.1 _ (mem_ball_zero_iff.2 (hball x))).1
  refine (map_eq_zero_iff (fderiv ℝ (M.fibre i x) (CR.rep ξ x))
    (he ▸ e.injective)).1 ?_
  rw [hjet]
  refine key.trans ((map_eq_zero_iff _ scalarEquiv.symm.injective).2 ?_)
  let q := chartPoint (M.cover.chart i) x
  let T : ℂ →L[ℝ] ℂ := H.twist.pull (v q) (J p₀) (v q).re (u q)
  have hre : (v q).re ∈ Icc (0 : ℝ) 1 :=
    h.strip q (disjoint_left.1 (M.cover.disjoint_source i) (M.of_mem_offEast hxw.1).2.1)
  have hsq : ∀ w, T (T w) = -w := (H.twist.isAlmostComplexPath_pull (v q)
    (M.split p₀ M.isOpen_params.2.1)).1 _ hre (u q)
  have heq := (M.twistedDeriv_facts hJ h hxw.1).2
  rw [← hJp] at heq
  refine (map_add _ _ _).symm.trans ((congrArg _ ?_).trans (map_zero _))
  exact (congrArg (fun w : ℂ => _ + T w) heq).trans
    ((congrArg (_ + ·) (hsq _)).trans (add_neg_cancel _))

omit [CompactSpace X] in
/-- **The derivative in a direction.**  Where a reading stands for the curve the fibre derivative
carries the derivative in a direction `Y` to `Y K - K Y` on the derivative of the moving map along
the strip, carried back by the twist and read in the chart. -/
theorem ae_directionExpr_eq (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v)
    (K : H.structuresSplitOver V) (hK : K.1 = J p₀) (Y : DirectionOf H.1 V)
    {i : Fin M.cover.size} {ξ : TR.StripSections 1 p}
    (hξ : ContDiffOn ℝ 1 (CR.rep ξ) strip) (hball : ∀ x, ‖CR.rep ξ x‖ < M.radius)
    (hcurve : ∀ y ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) y) (CR.rep ξ y) =
      u (chartPoint (M.cover.chart i) y)) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ M.weightPart i →
      let q := chartPoint (M.cover.chart i) x
      let U := H.moving Pm Pp u v
      let dI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ (M.cover.chart i).invFun) (toC x) I
      fderiv ℝ (M.fibre i x) (CR.rep ξ x)
          (M.directionExpr Y K i x (0, CR.jet ξ x)) =
        scalarEquiv.symm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i) (u q)
          (H.twist.derivInv (v q) (u q) (Y.1 (v q).re (U q) (K.1 (v q).re (U q) dI) -
            K.1 (v q).re (U q) (Y.1 (v q).re (U q) dI))) : ℂ) := by
  filter_upwards [M.ae_jet_classical hξ i, ae_restrict_mem CR.measurableSet_strip]
    with x hx hxs hxw
  intro q U dI
  obtain ⟨hd, hjet⟩ := hx hxw
  obtain ⟨hU, h0, hK0, -, hsm, -, -⟩ := directionFamily_spec K ![Y]
  let M' := M.withFamily (J' := fun e => (directionFamily K ![Y] e).1) hsm hU h0
    fun e _ => (directionFamily K ![Y] e).2
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let D := fderiv ℝ (M.fibre i x) (CR.rep ξ x)
  let db : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i) (u q)
  let δ : ℂ →L[ℝ] ℂ := H.twist.twistedDeriv (u ∘ (M.cover.chart i).invFun)
    (v ∘ (M.cover.chart i).invFun) (toC x)
  have hqP := disjoint_left.1 (M.cover.disjoint_source i) (M.of_mem_offEast hxw.1).2.1
  have hs : (v q).re ∈ Icc (0 : ℝ) 1 := h.strip q hqP
  have hUq : U q = H.twist (v q) (u q) := TwistedDiagram.moving_of_notMem hqP
  have hdI : dI = H.twist.deriv (v q) (u q) (δ I) := (M.twistedDeriv_facts hJ h hxw.1).1
  -- the two derivatives of the equation of the family along the direction
  have h1 := M.hasDerivAt_jetExpr_direction K ![Y] e₁ i hxs
    (q := ((0 : M.data.Parameter), CR.jet ξ x)) M.isOpen_params.2.2.2
  have h2 := D.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hev : (fun t : ℝ => D (TR.jetExpr (M.pathLead (directionFamily K ![Y] (t • e₁)).1 i)
        (M.pathZero (directionFamily K ![Y] (t • e₁)).1 i) x (0, CR.jet ξ x))) =ᶠ[𝓝 0]
      fun t => scalarEquiv.symm (db (δ 1) + db (H.twist.derivInv (v q) (u q)
        ((directionFamily K ![Y] (t • e₁)).1 (v q).re (H.twist (v q) (u q)) dI))) := by
    filter_upwards [(continuous_id.smul continuous_const).continuousAt.eventually_mem
      (hU.mem_nhds (show (0 : ℝ) • e₁ ∈ directionDomain K ![Y] by rwa [zero_smul]))] with t ht
    refine Eq.trans ?_ ((M'.fderiv_fibre_jetExpr hJ h hxw hd (hball x) hcurve ht).trans ?_)
    · refine congrArg D ?_
      rw [← hjet]
      show _ = _ + M'.lead i x ((t • e₁, 0), (CR.jet ξ x).1) (CR.jet ξ x).2.2 +
        M'.zero i x ((t • e₁, 0), (CR.jet ξ x).1)
      rw [(M.withFamily_coeff K hK Y i).1, (M.withFamily_coeff K hK Y i).2]
      rfl
    · rw [hdI]
      rfl
  let Λ : (ℂ →L[ℝ] ℂ) →L[ℝ] (Fin 1 → ℂ) := scalarEquiv.symm.toContinuousLinearMap.comp
    ((db.comp (H.twist.derivInv (v q) (u q))).comp (ContinuousLinearMap.apply ℝ ℂ dI))
  have h3 : HasDerivAt (fun t : ℝ => scalarEquiv.symm (db (δ 1)) +
      Λ ((directionFamily K ![Y] (t • e₁)).1 (v q).re (H.twist (v q) (u q)))) _ 0 :=
    (Λ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Strips.CurveModel.hasDerivAt_directionFamily K ![Y] e₁
      hs (H.twist (v q) (u q)))).const_add _
  have h4 := (h2.congr_of_eventuallyEq hev.symm).unique
    (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => map_add scalarEquiv.symm _ _))
  refine Eq.trans (congrArg D ?_) (h4.trans ?_)
  · simp [directionExpr, e₁]
  · simp only [Fin.sum_univ_one, e₁, PiLp.single_apply, if_pos, one_smul, Matrix.cons_val_zero,
      commutatorPath]
    refine congrArg scalarEquiv.symm (congrArg db (congrArg (H.twist.derivInv (v q) (u q)) ?_))
    have hmove : ∀ a, a = H.twist (v q) (u q) →
        (Y.1 (v q).re (H.twist (v q) (u q)) (K.1 (v q).re (H.twist (v q) (u q)) dI) -
          K.1 (v q).re (H.twist (v q) (u q)) (Y.1 (v q).re (H.twist (v q) (u q)) dI) : ℂ) =
        Y.1 (v q).re a (K.1 (v q).re a dI) - K.1 (v q).re a (Y.1 (v q).re a dI) := by
      rintro a rfl
      rfl
    exact (DFunLike.congr_fun (add_sub_cancel_left (G := ℂ →L[ℝ] ℂ) _ _) dI).trans (hmove _ hUq)

end CurveModel

end BorderedFloer.Isotopy
