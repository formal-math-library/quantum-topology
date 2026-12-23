/-
The change of the equation of a twisted family between two charts of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelChange
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelFibre

/-!
# The equations of a twisted family in two charts

The drift of the twist along the projection is a one-form of the source with values in the tangent
spaces of the surface.  So on an overlap of two charts of a model the equations of a family with
small readings differ by the linear map known from the untwisted case.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.changeMap`: the linear map.

## Main results

* `BorderedFloer.Isotopy.Twist.driftCoeff_change`: the drift in two charts of the surface.
* `BorderedFloer.Isotopy.CurveModel.jetExpr_change_of_point`: the change.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **The drift in two charts** differs by the derivative of the change of charts. -/
theorem Twist.driftCoeff_change {H : AnalyticBorderedDiagram Z} (T : Twist H)
    {φ ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {a : H.Surface} (ha : a ∈ φ.source)
    (ha' : a ∈ ψ.source) {G : ℂ →L[ℝ] ℂ} (hG : HasFDerivAt (ψ ∘ φ.symm) G (φ a)) (w : ℂ) :
    T.driftCoeff ψ (w, ψ a) = G.comp (T.driftCoeff φ (w, φ a)) := by
  have h1 : ∀ e : ℂ, G (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a e : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ a e : ℂ) := fun e => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a :=
      (mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt ha
    have hc := mfderiv_comp a hG.differentiableAt.mdifferentiableAt hd
    rw [mfderiv_eq_fderiv, hG.fderiv] at hc
    have hev : ψ ∘ φ.symm ∘ φ =ᶠ[𝓝 a] ψ := by
      filter_upwards [φ.open_source.mem_nhds ha] with b hb
      simp [φ.left_inv hb]
    have he := (hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))).symm.trans hc
    exact (ContinuousLinearMap.ext_iff.1 he e).symm
  have h2 : ∀ {χ : OpenPartialHomeomorph H.Surface ℂ}, a ∈ χ.source →
      ∀ e, T.driftCoeff χ (w, χ a) e =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ a (T.drift w a e) : ℂ) := fun {χ} hχ e => by
    have key : ∀ b, b = a → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ b (T.drift w b e) : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ a (T.drift w a e) : ℂ) := by
      rintro b rfl
      rfl
    exact key _ (χ.left_inv hχ)
  refine ContinuousLinearMap.ext fun e => ?_
  rw [ContinuousLinearMap.comp_apply, h2 ha, h2 ha', h1]

variable {H : TwistedDiagram Z}

/-- The term of order zero of the equation is its value at the drift along the projection. -/
theorem equationTerm_eq {P B : Type*} (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) (x : ℝ × ℝ)
    (z : (P × B) × (Fin 1 → ℂ)) :
    equationTerm c J F x z = scalarEquiv.symm (deformedValue
      (chartCoeff c (fun _ => H.twist.pull (F z.1.2 (toC x)) (J z.1.1) (F z.1.2 (toC x)).re)
        (0, scalarEquiv z.2)) (pulledStructure (F z.1.2) (toC x))
      ((H.twist.driftCoeff c (F z.1.2 (toC x), scalarEquiv z.2)).comp
        (fderiv ℝ (F z.1.2) (toC x)))) := by
  simp [equationTerm, twistedTerm, driftAlong, twistedCoeff, deformedCoeff, deformedValue]

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

variable [BorderedRiemannSurface X]

/-- The linear map from the value of the equation in the chart `j` at `q` to that in the chart `i`,
for the parameter `b` and the value `w` in the chart `i`. -/
def changeMap (i j : Fin M.cover.size) (b : P × M.data.Parameter) (q : X) (w : Fin 1 → ℂ) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ((M.cover.changeDeriv i j q).re • ContinuousLinearMap.id ℝ _ -
    (M.cover.changeDeriv i j q).im •
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) (b, w)).comp
    (M.cover.frameChange M.centre i j q)

omit [BorderedRiemannSurface X] in
/-- A change of frame is not zero. -/
private theorem frameChange_ne_zero (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
    {i j : Fin M.cover.size} {q : X} (hi : q ∈ (M.cover.chart i).source)
    (hj : q ∈ (M.cover.chart j).source) : M.cover.frameChange M.centre i j q ≠ 0 := fun h0 => by
  have h := congrArg (fun T : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => T (fun _ => 1) 0)
    (M.cover.frame_comp hL hj hi hj)
  simp [h0] at h

variable [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The change of the equation at one jet. -/
private theorem jetExpr_change_at (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
    {δ : ℝ} (hδ : δ ≤ M.radius)
    (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
      ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
        M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2)
    (hre : ∀ q ∉ Pm ∪ Pp, (M.data.deform b.2 q).re ∈ Icc (0 : ℝ) 1)
    {i j : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i)
    (hψi : M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0)
    (hψj : M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0) {a : TR.Jet 1}
    (ha : ‖a.1‖ < δ)
    (ha' : ‖(M.cover.reading hv hL i j).mult x a.1‖ < δ) :
    TR.jetExpr (M.lead i) (M.zero i) x (b, (M.cover.reading hv hL i j).jetField x a) =
      M.changeMap i j b (chartPoint (M.cover.chart i) x) ((M.cover.reading hv hL i j).mult x a.1)
        (TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x) (b, a)) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set L := M.cover.frameChange M.centre
  set τ := M.cover.reading hv hL i j
  set q := chartPoint (M.cover.chart i) x
  obtain ⟨hxs, hqi, hqE⟩ := M.of_mem_offEast hx
  have hqj : q ∈ (M.cover.chart j).source :=
    M.cover.mem_source hqi (M.cover.psi_subset j (subset_tsupport _ hψj))
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = x := by
    rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply]
  have hmap : τ.map = M.cover.chartChange i j :=
    M.cover.transfer_map hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j
  have hT : holoMap τ.map x = Complex.equivRealProdCLM ((M.cover.chart j).toFun q) := by
    rw [← hxq]
    exact M.cover.holoMap_transfer hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau hqi hqj
  -- the open set where the field is the change of frame
  set O : Set (ℝ × ℝ) := M.offEast i ∩
    (fun y => chartPoint (M.cover.chart i) y) ⁻¹' ((M.cover.chart j).source ∩
      {y | ∀ᶠ z in 𝓝 y, M.cover.plateau i z = 1 ∧ M.cover.plateau j z = 1}) with hOdef
  have hcp : ContinuousOn (fun y => chartPoint (M.cover.chart i) y) (M.offEast i) :=
    (M.cover.chart i).continuousOn_invFun.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
      fun y hy => M.mem_target (M.of_mem_offEast hy).1
  have hO : IsOpen O :=
    hcp.isOpen_inter_preimage (M.isOpen_offEast i)
      ((M.cover.chart j).open_source.inter isOpen_setOfPred_eventually_nhds)
  have hxO : x ∈ O := ⟨hx, hqj,
    (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q (subset_tsupport _ hψi)).and
      (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one j) q (subset_tsupport _ hψj))⟩
  have hmult : ∀ y ∈ O, τ.mult y = L i j (chartPoint (M.cover.chart i) y) := fun y hy => by
    obtain ⟨h1, h2⟩ : M.cover.plateau i (chartPoint (M.cover.chart i) y) = 1 ∧
        M.cover.plateau j (chartPoint (M.cover.chart i) y) = 1 := hy.2.2.self_of_nhds
    show (M.cover.transfer hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j).mult y = _
    rw [M.cover.transfer_mult hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j
      (M.of_mem_offEast hy.1).1.1, chartField_of_mem _ _ (M.mem_target (M.of_mem_offEast hy.1).1)]
    show ((M.cover.plateau i) (chartPoint (M.cover.chart i) y) *
      (M.cover.plateau j) (chartPoint (M.cover.chart i) y)) •
        L i j (chartPoint (M.cover.chart i) y) = _
    rw [h1, h2, one_mul, one_smul]
  have hTy : ∀ y ∈ O, holoMap τ.map y =
      Complex.equivRealProdCLM ((M.cover.chart j).toFun (chartPoint (M.cover.chart i) y)) :=
    fun y hy => by
    obtain ⟨hys, hyi, -⟩ := M.of_mem_offEast hy.1
    conv_lhs => rw [← Complex.equivRealProdCLM.apply_symm_apply y, ← (M.chartPoint_mem hys).2]
    exact M.cover.holoMap_transfer hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau hyi
      hy.2.1
  have hTpt : ∀ y ∈ O,
      chartPoint (M.cover.chart j) (holoMap τ.map y) = chartPoint (M.cover.chart i) y :=
    fun y hy => by rw [hTy y hy]; exact M.chartPoint_coord hy.2.1
  have hTmem : ∀ y ∈ O, holoMap τ.map y ∈ M.offEast j := fun y hy => by
    obtain ⟨hys, hyi, hyE⟩ := M.of_mem_offEast hy.1
    have hyt : toC y ∈ τ.map.source := by
      rw [hmap, ← (M.chartPoint_mem hys).2]
      exact ((M.cover.chartChange_spec i j).2.2.1 _ ⟨hyi, hy.2.1⟩).1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
      exact (τ.mem_open_iff _ hyt).2 (mem_interior_strip_iff.1 hy.1.1.1)
    · rw [hTy y hy]
      exact (M.coord_mem hy.2.1).2
    · show chartPoint (M.cover.chart j) (holoMap τ.map y) ∉ E
      rw [hTpt y hy]
      exact hyE
  have hyj : holoMap τ.map x ∈ M.offEast j := hTmem x hxO
  have hxsrc : toC x ∈ τ.map.source := by
    rw [hmap, ← (M.chartPoint_mem hxs).2]
    exact ((M.cover.chartChange_spec i j).2.2.1 q ⟨hqi, hqj⟩).1
  have hc : deriv τ.map (toC x) = M.cover.changeDeriv i j q := by
    rw [hmap, SourceCover.changeDeriv, (M.chartPoint_mem hxs).2]
  -- the data of the target at the point
  set s := (M.data.deform b.2 q).re
  have hqP : q ∉ Pm ∪ Pp := disjoint_left.1 (M.cover.disjoint_source i) hqi
  have hs : s ∈ Icc (0 : ℝ) 1 := hre q hqP
  set φ := M.cover.readingChart j
  set ψ := M.cover.readingChart i
  have hmax : ∀ l, M.cover.readingChart l ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface := fun l =>
    (M.cover.readingChart l).mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart l).1
      (M.cover.contMDiffOn_readingChart l).2
  have hpt : M.point i q (τ.mult x a.1) = M.point j q a.1 := by
    rw [hmult x hxO]
    exact hchange j i q ⟨hqj, hqi⟩ hqE _ ha
  have hmj : M.point j q a.1 ∈ φ.source := M.point_mem hqj (ha.trans_le hδ)
  have hmi : M.point j q a.1 ∈ ψ.source := hpt ▸ M.point_mem hqi (ha'.trans_le hδ)
  have hz : φ (M.point j q a.1) ∈ (φ.symm.trans ψ).source :=
    ⟨φ.map_source hmj, show φ.symm (φ (M.point j q a.1)) ∈ ψ.source by
      rw [φ.left_inv hmj]; exact hmi⟩
  have hov : φ (M.point j q a.1) ∈ chartOverlap φ ψ :=
    ⟨φ.map_source hmj, by rw [mem_preimage, φ.left_inv hmj]; exact hmi⟩
  set G := fderiv ℝ (ψ ∘ φ.symm) (φ (M.point j q a.1))
  have hg : HasFDerivAt (ψ ∘ φ.symm) G (φ (M.point j q a.1)) :=
    (((FlatSystem.contDiffOn_change (M.cover.contMDiffOn_readingChart j).2
      (M.cover.contMDiffOn_readingChart i).1).differentiableOn (by simp) _ hz).differentiableAt
        ((φ.symm.trans ψ).open_source.mem_nhds hz)).hasFDerivAt
  have hFi : chartModel M.data M.disc M.scale i b.2 (toC x) = M.data.deform b.2 q := by
    rw [← (M.chartPoint_mem hxs).2]
    exact M.model_coord b.2 hqi
  have hFj : chartModel M.data M.disc M.scale j b.2 (toC (holoMap τ.map x)) =
      M.data.deform b.2 q := by
    rw [hT, show toC (Complex.equivRealProdCLM _) = _ from
      ContinuousLinearEquiv.symm_apply_apply _ _]
    exact M.model_coord b.2 hqj
  -- the models differ by the change of coordinates
  have hev : chartModel M.data M.disc M.scale i b.2 =ᶠ[𝓝 (toC x)]
      chartModel M.data M.disc M.scale j b.2 ∘ τ.map := by
    filter_upwards [(hO.preimage Complex.equivRealProdCLM.continuous).mem_nhds
      (show Complex.equivRealProdCLM (toC x) ∈ O by simpa using hxO)] with w hw
    obtain ⟨hws, hwi, -⟩ := M.of_mem_offEast hw.1
    have e1 := (M.chartPoint_mem hws).2
    rw [show toC (Complex.equivRealProdCLM w) = w from
      ContinuousLinearEquiv.symm_apply_apply _ _] at e1
    have e2 : τ.map w =
        (M.cover.chart j).toFun (chartPoint (M.cover.chart i) (Complex.equivRealProdCLM w)) := by
      apply Complex.equivRealProdCLM.injective
      rw [← hTy _ hw]
      simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [Function.comp_apply, e2, M.model_coord b.2 hw.2.1]
    conv_lhs => rw [← e1]
    exact M.model_coord b.2 hwi
  have hT' : toC (holoMap τ.map x) = τ.map (toC x) := Complex.equivRealProdCLM.symm_apply_apply _
  have hc0 : deriv τ.map (toC x) ≠ 0 := by
    rw [hc]
    exact M.cover.changeDeriv_ne_zero hqi hqj
  have hFd : Differentiable ℝ (chartModel M.data M.disc M.scale j b.2) :=
    (M.contDiff_chartModel j b.2).differentiable (by simp)
  have hτd : HasDerivAt τ.map (deriv τ.map (toC x)) (toC x) :=
    ((τ.differentiableOn _ hxsrc).differentiableAt (τ.map.open_source.mem_nhds hxsrc)).hasDerivAt
  have hSc : ∀ w, deriv τ.map (toC x) *
      pulledStructure (chartModel M.data M.disc M.scale i b.2) (toC x) w =
      pulledStructure (chartModel M.data M.disc M.scale j b.2) (toC (holoMap τ.map x))
        (deriv τ.map (toC x) * w) := fun w => by
    have hS : pulledStructure (chartModel M.data M.disc M.scale i b.2) (toC x) w =
        pulledStructure (chartModel M.data M.disc M.scale j b.2 ∘ τ.map) (toC x) w := by
      simp only [pulledStructure_apply, wirtinger, wirtingerBar, hev.fderiv_eq]
    rw [hS, hT']
    exact pulledStructure_comp (hFd _) hτd hc0 w
  -- the path pulled back by the twist at the point, and the drift along the projection
  set J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface := H.twist.pull (M.data.deform b.2 q) (J b.1)
  have hJ' : ∀ (p : H.Surface) w, J' s p (J' s p w) = -w := fun p w =>
    H.twist.pull_sq (fun w => (M.split _ hb.1).1.1 s hs _ w) w
  have hdrift : (H.twist.driftCoeff ψ (M.data.deform b.2 q, ψ (M.point j q a.1))).comp
      (fderiv ℝ (chartModel M.data M.disc M.scale i b.2) (toC x)) =
      G.comp (((H.twist.driftCoeff φ (M.data.deform b.2 q, φ (M.point j q a.1))).comp
        (fderiv ℝ (chartModel M.data M.disc M.scale j b.2) (toC (holoMap τ.map x)))).comp
          (deriv τ.map (toC x) • ContinuousLinearMap.id ℝ ℂ)) := by
    have h1 : fderiv ℝ (chartModel M.data M.disc M.scale i b.2) (toC x) =
        (fderiv ℝ (chartModel M.data M.disc M.scale j b.2) (toC (holoMap τ.map x))).comp
          (deriv τ.map (toC x) • ContinuousLinearMap.id ℝ ℂ) := by
      rw [hev.fderiv_eq, hT', ((hFd _).hasFDerivAt.comp _
        (hτd.hasFDerivAt.restrictScalars ℝ)).fderiv]
      congr 1
      ext w
      simp [mul_comm]
    rw [H.twist.driftCoeff_change (hmax j) hmj hmi hg, h1]
    rfl
  -- the change at every jet with the same value
  obtain ⟨F, hF⟩ : ∃ F : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ), ∀ a' : TR.Jet 1, a'.1 = a.1 →
      TR.jetExpr (M.lead i) (M.zero i) x (b, τ.jetField x a') =
        F (TR.jetExpr (M.lead j) (M.zero j) (holoMap τ.map x) (b, a')) := by
    refine ⟨pulledFactor (fderiv ℝ (M.fibre j (holoMap τ.map x)) a.1)
      (fderiv ℝ (M.fibre i x) (τ.mult x a.1))
      (valueFactor (chartCoeff φ (fun _ => J' s) (0, φ (M.point j q a.1)))
        (pulledStructure (chartModel M.data M.disc M.scale j b.2) (toC (holoMap τ.map x)))
        (deriv τ.map (toC x)) G), fun a' ha1 => ?_⟩
    obtain ⟨hji1, hji2⟩ := M.lead_zero_eq (z := (b, a.1)) hyj
      ((M.cutoff_eq_one (M.of_mem_offEast hyj).1 (by rw [hTpt x hxO]; exact hψj)).1) hb
      (by rw [hTpt x hxO]; exact hs) (mem_ball_zero_iff.2 (ha.trans_le hδ))
    obtain ⟨hjk1, hjk2⟩ := M.lead_zero_eq (z := (b, τ.mult x a.1)) hx
      (M.cutoff_eq_one hxs hψi).1 hb hs (mem_ball_zero_iff.2 (ha'.trans_le hδ))
    have hfj : scalarEquiv (M.fibre j (holoMap τ.map x) a.1) = φ (M.point j q a.1) := by
      rw [M.scalarEquiv_fibre, hTpt x hxO]
    have hfi : scalarEquiv (M.fibre i x (τ.mult x a.1)) = ψ (M.point j q a.1) := by
      rw [M.scalarEquiv_fibre, hpt]
    have hA : ∀ v, chartCoeff φ (fun _ => J' s) (0, φ (M.point j q a.1))
        (chartCoeff φ (fun _ => J' s) (0, φ (M.point j q a.1)) v) = -v :=
      chartCoeff_sq (hmax j) (φ.map_source hmj) fun w => hJ' _ w
    have hA' : ∀ v, chartCoeff ψ (fun _ => J' s) (0, ψ (M.point j q a.1))
        (chartCoeff ψ (fun _ => J' s) (0, ψ (M.point j q a.1)) v) = -v :=
      chartCoeff_sq (hmax i) (ψ.map_source hmi) fun w => hJ' _ w
    have hint : ∀ w, chartCoeff ψ (fun _ => J' s) (0, ψ (M.point j q a.1)) (G w) =
        G (chartCoeff φ (fun _ => J' s) (0, φ (M.point j q a.1)) w) := fun w => by
      have h := (chartCoeff_intertwine (hmax j) (hmax i) (fun _ => J' s) 0 hov).2 w
      rw [show (M.cover.readingChart j).symm (φ (M.point j q a.1)) = M.point j q a.1 from
        φ.left_inv hmj] at h
      exact h
    have hterm := pullTerm_change (Pi := M.fibre j) (Pk := M.fibre i)
      (bi := equationTerm φ J (chartModel M.data M.disc M.scale j))
      (bk := equationTerm ψ J (chartModel M.data M.disc M.scale i)) (x := x)
      (y := holoMap τ.map x) (vi := a.1) (vk := τ.mult x a.1) (qi := b) (qk := b)
      (S := pulledStructure (chartModel M.data M.disc M.scale j b.2) (toC (holoMap τ.map x)))
      (S' := pulledStructure (chartModel M.data M.disc M.scale i b.2) (toC x)) (G := G)
      (D := (H.twist.driftCoeff φ (M.data.deform b.2 q, φ (M.point j q a.1))).comp
        (fderiv ℝ (chartModel M.data M.disc M.scale j b.2) (toC (holoMap τ.map x))))
      hA hA' (M.pulledStructure_chartModel_sq hreg j _) hc0 hSc hint
      ((M.fibre_facts j).2 _ hyj _ (mem_ball_zero_iff.2 (ha.trans_le hδ))).1
      (by rw [equationTerm_eq, hfj, hFj]) (by rw [equationTerm_eq, hfi, hFi, hdrift])
    have key := jetExpr_jetField τ (M.isOpen_offEast j) (M.isOpen_offEast i)
      (isOpen_ball (x := (0 : Fin 1 → ℂ)) (ε := M.radius))
      (isOpen_ball (x := (0 : Fin 1 → ℂ)) (ε := M.radius)) (M.fibre_facts j).1 (M.fibre_facts i).1
      (fun y hy w hw => ((M.fibre_facts j).2 y hy w hw).1)
      (fun y hy w hw => ((M.fibre_facts i).2 y hy w hw).1)
      (ji := equationLead φ J (chartModel M.data M.disc M.scale j))
      (jk := equationLead ψ J (chartModel M.data M.disc M.scale i)) (bi := b) (bk := b) hx hxsrc
      hc0 hyj (j := a')
      (mem_ball_zero_iff.2 (by rw [ha1]; exact ha.trans_le hδ))
      (mem_ball_zero_iff.2 (by rw [ha1]; exact ha'.trans_le hδ)) (g := ψ ∘ φ.symm) (G := G)
      (by rw [ha1, hfj]; exact hg) ?_
      (A := chartCoeff φ (fun _ => J' s) (0, φ (M.point j q a.1)))
      (A' := chartCoeff ψ (fun _ => J' s) (0, ψ (M.point j q a.1)))
      (S := pulledStructure (chartModel M.data M.disc M.scale j b.2) (toC (holoMap τ.map x)))
      (S' := pulledStructure (chartModel M.data M.disc M.scale i b.2) (toC x))
      (by rw [ha1, equationLead, twistedCoeff, deformedCoeff, hfj, hFj]; rfl)
      (by rw [ha1, equationLead, twistedCoeff, deformedCoeff, hfi, hFi]; rfl)
      hA hA' (M.pulledStructure_chartModel_sq hreg j _) hSc hint
    · simp only [TR.jetExpr, τ.jetField_apply, ha1] at key ⊢
      rw [hjk1, hjk2, hji1, hji2, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        ← add_assoc, ← add_assoc]
      exact (congrArg₂ (· + ·) key hterm).trans (map_add _ _ _).symm
    · rw [ha1]
      have h1 : ∀ᶠ z in 𝓝 (x, a.1), z.1 ∈ O ∧ ‖z.2‖ < δ :=
        (continuous_fst.continuousAt.eventually_mem (hO.mem_nhds hxO)).and
          ((isOpen_lt (continuous_snd.norm) continuous_const).eventually_mem ha)
      filter_upwards [h1] with z hz
      obtain ⟨hzs, hzi, hzE⟩ := M.of_mem_offEast hz.1.1
      rw [M.scalarEquiv_fibre, M.scalarEquiv_fibre, hTpt _ hz.1, hmult _ hz.1, Function.comp_apply,
        φ.left_inv (M.point_mem hz.1.2.1 (hz.2.trans_le hδ)),
        hchange j i _ ⟨hz.1.2.1, hzi⟩ hzE _ hz.2]
  have hy0 : holoMap (M.cover.chartChange i j) x = holoMap τ.map x := by rw [hmap]
  rw [hy0, hF a rfl]
  suffices hFeq : ∀ e, F e = M.changeMap i j b q (τ.mult x a.1) e from hFeq _
  intro e
  have h1 := hF (a.1, e, 0) rfl
  have h0 := hF (a.1, 0, 0) rfl
  have h := congrArg₂ (· - ·) h1 h0
  beta_reduce at h
  simp only [TR.jetExpr, ← map_sub, τ.jetField_apply,
    show deriv τ.map (Complex.equivRealProdCLM.symm x) = _ from hc,
    smul_zero, add_zero, map_zero] at h
  simp only [add_sub_add_right_eq_sub, map_add, map_sub, map_smul] at h
  rw [changeMap, hxq, show M.cover.frameChange M.centre i j q = τ.mult x from (hmult x hxO).symm]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_zero, sub_zero] at h ⊢
  linear_combination (norm := module) -h

/-- **The change of the equation**, for readings so small that the changes of frame keep their
points. -/
theorem jetExpr_change_of_point (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)) (hp' : p ≠ ⊤)
    {δ : ℝ} (hδr : δ ≤ M.radius)
    (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
      ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
        M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2)
    (hre : ∀ q ∉ Pm ∪ Pp, (M.data.deform b.2 q).re ∈ Icc (0 : ℝ) 1)
    (η : Fin M.cover.size → TR.StripSections 1 p)
    (hη : ∀ i, ∀ x ∈ strip,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ < δ)
    {i j : Fin M.cover.size} (hij : i ≠ j) :
    ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
      M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
      TR.jetExpr (M.lead i) (M.zero i) x
          (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
        M.changeMap i j b (chartPoint (M.cover.chart i) x)
          (M.cover.patch (M.cover.frameChange M.centre) η i (chartPoint (M.cover.chart i) x))
          (TR.jetExpr (M.lead j) (M.zero j) (holoMap (M.cover.chartChange i j) x)
            (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j)
              (holoMap (M.cover.chartChange i j) x))) := by
  classical
  set hL := M.isFrame hbd hv
  set r := combine (M.cover.reading hv hL) p η
  set τ := M.cover.reading hv hL i j
  set O : Set (ℝ × ℝ) := M.offEast i ∩ (fun x => chartPoint (M.cover.chart i) x) ⁻¹'
    ((M.cover.chart j).source ∩ {q | M.cover.psi i q ≠ 0} ∩ {q | M.cover.psi j q ≠ 0}) with hOdef
  have hcp : ContinuousOn (fun y => chartPoint (M.cover.chart i) y) (M.offEast i) :=
    (M.cover.chart i).continuousOn_invFun.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
      fun y hy => M.mem_target (M.of_mem_offEast hy).1
  have hO : IsOpen O := hcp.isOpen_inter_preimage (M.isOpen_offEast i)
    (((M.cover.chart j).open_source.inter (isOpen_ne_fun (M.cover.psi i).contMDiff.continuous
      continuous_const)).inter (isOpen_ne_fun (M.cover.psi j).contMDiff.continuous
        continuous_const))
  have hOs : O ⊆ strip := fun x hx => (M.of_mem_offEast hx.1).1.1
  have hone : ∀ {l : Fin M.cover.size} {q : X}, M.cover.psi l q ≠ 0 →
      M.cover.plateau l q = 1 := fun {l q} h =>
    (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one l) q (subset_tsupport _ h)).self_of_nhds
  -- the values of the readings there
  have hpt : ∀ x ∈ O, ∀ q, q = chartPoint (M.cover.chart i) x →
      τ.mult x = M.cover.frameChange M.centre i j q ∧
      CR.rep (r i) x = M.cover.patch (M.cover.frameChange M.centre) η i q ∧
      CR.rep (r j) (holoMap τ.map x) = M.cover.patch (M.cover.frameChange M.centre) η j q ∧
      x ∈ τ.region := fun x hx q hq => by
    subst hq
    obtain ⟨hxs, hqi, -⟩ := M.of_mem_offEast hx.1
    obtain ⟨⟨hqj, hi⟩, hj⟩ := hx.2
    have hm : τ.mult x = M.cover.frameChange M.centre i j (chartPoint (M.cover.chart i) x) := by
      show (M.cover.transfer hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j).mult x = _
      rw [M.cover.transfer_mult hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j hxs.1,
        chartField_of_mem _ _ (M.mem_target hxs)]
      show ((M.cover.plateau i) (chartPoint (M.cover.chart i) x) *
        (M.cover.plateau j) (chartPoint (M.cover.chart i) x)) • M.cover.frameChange M.centre i j
          (chartPoint (M.cover.chart i) x) = _
      rw [hone (l := i) (q := chartPoint (M.cover.chart i) x) hi,
        hone (l := j) (q := chartPoint (M.cover.chart i) x) hj, one_mul, one_smul]
    have hco : Complex.equivRealProdCLM
        ((M.cover.chart i).toFun (chartPoint (M.cover.chart i) x)) = x := by
      rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨hm, ?_, ?_, τ.mem_region hx.1.1.1 (subset_tsupport _ ?_)⟩
    · conv_lhs => rw [← hco]
      rw [M.cover.rep_reading hv hL hp' η i hqi, hone hi, one_smul]
    · conv_lhs => rw [← hco]
      rw [M.cover.holoMap_transfer hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau hqi hqj,
        M.cover.rep_reading hv hL hp' η j hqj, hone hj, one_smul]
    · rw [Function.mem_support, hm]
      exact M.frameChange_ne_zero hL hqi hqj
  have hjets := τ.ae_jet_eq_jetField hp' (ξ := r j) (ζ := r i) hO hOs fun x hx => by
    obtain ⟨h1, h2, h3, -⟩ := hpt x hx _ rfl
    obtain ⟨-, hqi, -⟩ := M.of_mem_offEast hx.1
    rw [h1, h2, h3, M.cover.frame_patch hL η hqi hx.2.1.1]
  filter_upwards [(ae_restrict_iff' hO.measurableSet).1 hjets |> ae_restrict_of_ae,
    τ.ae_comp_of_mem_region (CR.rep_ae_eq (r j)), CR.rep_ae_eq (r i),
    ae_restrict_mem_interior] with x hjet hrep hrepi hxi hxt hψi hψj
  have hxs : x ∈ strip ∩ chartPart (M.cover.chart i) :=
    ⟨interior_subset hxi, ((M.cover.chart i).target_eq.subset hxt).1⟩
  obtain ⟨hqi, -⟩ := M.chartPoint_mem hxs
  have hqj : chartPoint (M.cover.chart i) x ∈ (M.cover.chart j).source :=
    M.cover.mem_source hqi (M.cover.psi_subset j (subset_tsupport _ hψj))
  have hxO : x ∈ O :=
    ⟨⟨⟨hxi, hxs.2⟩, M.cover.notMem_east hij (M.cover.mem_nbhd hqi) (M.cover.mem_nbhd hqj)⟩,
    ⟨hqj, hψi⟩, hψj⟩
  obtain ⟨h1, h2, h3, hxr⟩ := hpt x hxO _ rfl
  have hmap : τ.map = M.cover.chartChange i j :=
    M.cover.transfer_map hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j
  have hfst : (CR.jet (r j) (holoMap τ.map x)).1 = CR.rep (r j) (holoMap τ.map x) := hrep hxr
  have hval : τ.mult x (CR.jet (r j) (holoMap τ.map x)).1 =
      M.cover.patch (M.cover.frameChange M.centre) η i (chartPoint (M.cover.chart i) x) := by
    rw [hfst, h1, h3, M.cover.frame_patch hL η hqi hqj]
  rw [hjet hxO, ← hval, ← hmap]
  have h := M.jetExpr_change_at hv hL hδr hchange hb hreg hre hxO.1 hψi hψj
    (a := CR.jet (r j) (holoMap τ.map x))
    (by rw [hfst]; exact hη j _ (τ.holoMap_mem_strip hxs.1 (subset_tsupport _ (by
      rw [Function.mem_support, h1]
      exact M.frameChange_ne_zero hL hqi hqj))))
    (by rw [hval, ← h2]; exact hη i x hxs.1)
  rw [← hmap] at h
  exact h

end CurveModel

end BorderedFloer.Isotopy
