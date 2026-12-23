/-
The weak equation of a section that stands for a twisted map.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLift
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelFibre
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.MovingValue
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Perturbation

/-!
# The weak equation of a section

A small section in a chart of a model stands for a map of the source, of which the twist makes
another one over the deformed projection.  Read in a chart of the surface, on an open part inside
the strip and off east infinity where the cut-off of the coefficients is one, that map is
continuous and has weak derivatives.  These satisfy the equation of a curve on the deformed source
exactly where the equation of the section in the coordinates of the model vanishes.  So where that
vanishes the map solves the equation of a twisted curve.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.movedPoint`: what the twist makes of the point of a vector.

## Main results

* `BorderedFloer.Isotopy.CurveModel.weak_equation_of_section`: the weak equation.
* `BorderedFloer.Isotopy.CurveModel.solvesAt_of_section_equation`: local zeros are solutions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

namespace CurveModel

open Linear EuclideanHalfSpace DiscBranchedCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- What the twist makes of the point of a vector, over the deformed projection. -/
def movedPoint (b : M.data.Parameter) (i : Fin M.cover.size) (x : ℝ × ℝ) (w : Fin 1 → ℂ) :
    H.Surface :=
  H.twist (chartModel M.data M.disc M.scale i b (toC x))
    (M.point i (chartPoint (M.cover.chart i) x) w)

/-- Off east infinity the reading chart carries the coordinate of a small vector to its point. -/
theorem symm_fibre {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i) {w : Fin 1 → ℂ}
    (hw : ‖w‖ < M.radius) : (M.cover.readingChart i).symm (scalarEquiv (M.fibre i x w)) =
      M.point i (chartPoint (M.cover.chart i) x) w := by
  rw [M.scalarEquiv_fibre]
  exact (M.cover.readingChart i).left_inv (M.point_mem (M.of_mem_offEast hx).2.1 hw)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Off east infinity what the twist makes of the point of a small section is continuous. -/
theorem continuousOn_movedPoint (b : M.data.Parameter) {i : Fin M.cover.size}
    (ξ : TR.StripSections 1 p) {O : Set (ℝ × ℝ)} (hOi : O ⊆ M.offEast i)
    (hξ : ∀ x ∈ O, ‖CR.rep ξ x‖ < M.radius) :
    ContinuousOn (fun x => M.movedPoint b i x (CR.rep ξ x)) O := by
  have hball : MapsTo (fun x => (x, CR.rep ξ x)) O (M.offEast i ×ˢ ball 0 M.radius) :=
    fun x hx => ⟨hOi hx, mem_ball_zero_iff.2 (hξ x hx)⟩
  have h : ContinuousOn
      (fun x => M.point i (chartPoint (M.cover.chart i) x) (CR.rep ξ x)) O :=
    ((M.cover.readingChart i).continuousOn_symm.comp (scalarEquiv.continuous.comp_continuousOn
      ((M.fibre_facts i).1.continuousOn.comp (continuousOn_id.prodMk ((CR.continuousOn_rep ξ).mono
        fun x hx => (M.of_mem_offEast (hOi hx)).1.1)) hball)) fun x hx =>
          ((M.fibre_facts i).2 x (hOi hx) _ (hball hx).2).2).congr fun x hx =>
            (M.symm_fibre (hOi hx) (hξ x hx)).symm
  exact H.twist.contMDiff_toFun.continuous.comp_continuousOn
    ((((M.contDiff_chartModel i b).continuous.comp toC.continuous).continuousOn).prodMk h)

/-- **The weak equation of a section.**  On an open part under a chart where the cut-off of the
coefficients is one, in a chart of the surface what the twist makes of the point of a small section
is continuous with weak derivatives, which solve the equation of a curve exactly where that of the
section vanishes. -/
theorem weak_equation_of_section {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) {i : Fin M.cover.size} (ξ : TR.StripSections 1 p) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hOi : O ⊆ M.offEast i) (hχ : ∀ x ∈ O, M.cutoff i x = 1)
    (hre : ∀ x ∈ O, (M.data.deform b.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hξ : ∀ x ∈ O, ‖CR.rep ξ x‖ < M.radius)
    (hmem : ∀ x ∈ O, M.movedPoint b.2 i x (CR.rep ξ x) ∈ ψ.source) :
    let U := fun x => ψ (M.movedPoint b.2 i x (CR.rep ξ x))
    let F := chartModel M.data M.disc M.scale i b.2
    ContinuousOn U O ∧
      ∃ gs gt : ℝ × ℝ → ℂ, HasWeakPartial O (1, 0) U gs ∧ HasWeakPartial O (0, 1) U gt ∧
        (∀ K ⊆ O, IsCompact K →
          MemLp gs p (volume.restrict K) ∧ MemLp gt p (volume.restrict K)) ∧
        ∀ᵐ x ∂volume.restrict O,
          (gs x + deformedLead (chartCoeff ψ (fun _ => J b.1 (F (toC x)).re) (0, U x))
              (pulledStructure F (toC x)) (gt x) = 0 ↔
            TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet ξ x) = 0) := by
  intro U F
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let c := M.cover.readingChart i
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    c.mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  let P₀ : (ℝ × ℝ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z => M.fibre i z.1 z.2
  let Q : (ℝ × ℝ) × (Fin 1 → ℂ) → ℂ × ℂ := fun z => (F (toC z.1), scalarEquiv (P₀ z))
  let Φ : (ℝ × ℝ) × (Fin 1 → ℂ) → ℂ := fun z => H.twist.reading c ψ (Q z)
  have hOs : O ⊆ strip := fun x hx => (M.of_mem_offEast (hOi hx)).1.1
  have hball : ∀ x ∈ O, CR.rep ξ x ∈ ball (0 : Fin 1 → ℂ) M.radius := fun x hx =>
    mem_ball_zero_iff.2 (hξ x hx)
  have hopen := (M.isOpen_offEast i).prod (isOpen_ball (x := (0 : Fin 1 → ℂ)) (ε := M.radius))
  have hP : ContDiffOn ℝ ∞ P₀ (M.offEast i ×ˢ ball 0 M.radius) := (M.fibre_facts i).1
  have hQ : ContDiffOn ℝ ∞ Q (M.offEast i ×ˢ ball 0 M.radius) :=
    ((M.contDiff_chartModel i b.2).comp (toC.contDiff.comp contDiff_fst)).contDiffOn.prodMk
      (scalarEquiv.contDiff.comp_contDiffOn hP)
  have hD := hQ.continuousOn.isOpen_inter_preimage hopen (H.twist.isOpen_readingDomain c ψ)
  have hval : ∀ x ∈ O, c.symm (Q (x, CR.rep ξ x)).2 =
      M.point i (chartPoint (M.cover.chart i) x) (CR.rep ξ x) := fun x hx =>
    M.symm_fibre (hOi hx) (hξ x hx)
  have hdom : ∀ x ∈ O, (x, CR.rep ξ x) ∈
      (M.offEast i ×ˢ ball 0 M.radius) ∩ Q ⁻¹' H.twist.readingDomain c ψ := fun x hx =>
    ⟨⟨hOi hx, hball x hx⟩, ((M.fibre_facts i).2 x (hOi hx) _ (hball x hx)).2, by
      rw [hval x hx]
      exact hmem x hx⟩
  have hΦ : ContDiffOn ℝ 1 Φ
      ((M.offEast i ×ˢ ball 0 M.radius) ∩ Q ⁻¹' H.twist.readingDomain c ψ) :=
    ((H.twist.contDiffOn_reading hc hψ).comp (hQ.mono inter_subset_left)
      fun z hz => hz.2).of_le (by simp)
  have hU : EqOn (fun x => Φ (x, CR.rep ξ x)) U O := fun x hx => by
    show ψ (H.twist _ (c.symm (Q (x, CR.rep ξ x)).2)) = _
    rw [hval x hx]
    rfl
  obtain ⟨hcont, ⟨hs, ht⟩, hLp⟩ := hasWeakPartial_comp_section ξ hO hOs hD hΦ hdom
  have hae : (fun x => Φ (x, CR.rep ξ x)) =ᵐ[volume.restrict O] U :=
    (ae_restrict_mem hO.measurableSet).mono hU
  refine ⟨hcont.congr hU.symm, _, _, hs.congr hae EventuallyEq.rfl, ht.congr hae EventuallyEq.rfl,
    hLp, ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono hOs le_rfl) (CR.rep_ae_eq ξ),
    ae_restrict_mem hO.measurableSet] with x hj hx
  set j := CR.jet ξ x
  have hv₀ : j.1 ∈ ball (0 : Fin 1 → ℂ) M.radius := hj ▸ hball x hx
  have hq : Q (x, j.1) ∈ H.twist.readingDomain c ψ := by
    rw [hj]
    exact (hdom x hx).2
  -- the derivatives of the reading
  have hmem' := (hopen.mem_nhds (show (x, j.1) ∈ M.offEast i ×ˢ ball 0 M.radius from
    ⟨hOi hx, hv₀⟩))
  have hQd := HasFDerivAt.prodMk
    ((((M.contDiff_chartModel i b.2).differentiable (by simp)) (toC x)).hasFDerivAt.comp (x, j.1)
      (toC.hasFDerivAt.comp (x, j.1) hasFDerivAt_fst))
    (scalarEquiv.hasFDerivAt.comp (x, j.1)
      ((hP.contDiffAt hmem').differentiableAt (by simp)).hasFDerivAt)
  have hR := (((H.twist.contDiffOn_reading hc hψ).contDiffAt
    ((H.twist.isOpen_readingDomain c ψ).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ (e : ℝ × ℝ) (a : Fin 1 → ℂ), fderiv ℝ Φ (x, j.1) (e, a) =
      (H.twist.readingBase c ψ (Q (x, j.1))).comp (fderiv ℝ F (toC x)) (toC e) +
        H.twist.readingFibre c ψ (Q (x, j.1)) (scalarEquiv (fderiv ℝ P₀ (x, j.1) (e, a))) := by
    intro e a
    have hΦd : HasFDerivAt Φ _ (x, j.1) := hR.comp (x, j.1) hQd
    rw [hΦd.fderiv]
    simp only [Twist.readingBase, Twist.readingFibre, ContinuousLinearMap.comp_apply, ← map_add]
    simp [F]
  -- the equation in the coordinates of the model
  obtain ⟨h1, h2⟩ := M.lead_zero_eq (z := (b, j.1)) (hOi hx) (hχ x hx) hb (hre x hx) hv₀
  let jl := equationLead c J (chartModel M.data M.disc M.scale i)
  let jb := equationTerm c J (chartModel M.data M.disc M.scale i)
  have hexpr : TR.jetExpr (M.lead i) (M.zero i) x (b, j) =
      TR.jetExpr (pullLead (M.fibre i) jl) (pullZero (M.offEast i) (M.fibre i) jl) x (b, j) +
        pullTerm (M.fibre i) jb x (b, j.1) := by
    rw [← jetExpr_add]
    simp only [TR.jetExpr, jl, jb, h1, h2, c]
  have hinv := ((M.fibre_facts i).2 x (hOi hx) _ hv₀).1
  have hinj : Function.Injective (fderiv ℝ (M.fibre i x) j.1) := by
    obtain ⟨e, he⟩ := hinv
    rw [← he]
    exact e.injective
  have key := fderiv_jetExpr (M.isOpen_offEast i) isOpen_ball hP
    (fun y hy w hw => ((M.fibre_facts i).2 y hy w hw).1) jl (hOi hx) hv₀ b
  rw [hexpr, ← map_eq_zero_iff _ hinj, map_add, ← key, pullTerm, hinv.self_apply_inverse,
    ← map_eq_zero_iff _ scalarEquiv.injective, ← hj, hd, hd]
  have h10 : toC ((1 : ℝ), (0 : ℝ)) = 1 := by simp [Complex.ext_iff]
  have h01 : toC ((0 : ℝ), (1 : ℝ)) = Complex.I := by simp [Complex.ext_iff]
  have hUx : U x = H.twist.reading c ψ (Q (x, j.1)) := by
    rw [hj]
    exact (hU hx).symm
  rw [h10, h01, hUx, H.twist.reading_equation hc hψ hq (J b.1),
    map_eq_zero_iff _ (H.twist.injective_readingFibre hc hψ hq)]
  refine Eq.congr_left ?_
  simp only [jl, jb, equationLead, equationTerm, twistedTerm, twistedCoeff, deformedCoeff,
    driftAlong, ContinuousLinearMap.comp_apply, map_add, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact add_add_add_comm _ _ _ _

/-- **Zeros of the local equation solve the equation of a curve.**  For a regular deformation whose
projection is inside the strip on an open part under a chart where the cut-off of the coefficients
is one and the equation of a small section vanishes, a map that is there the point of the section
solves the equation of a twisted curve. -/
theorem solvesAt_of_section_equation (hp : 2 < p) (hp' : p ≠ ⊤) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2) {i : Fin M.cover.size}
    (ξ : TR.StripSections 1 p) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOi : O ⊆ M.offEast i)
    (hχ : ∀ x ∈ O, M.cutoff i x = 1)
    (hre : ∀ x ∈ O, (M.data.deform b.2 (chartPoint (M.cover.chart i) x)).re ∈ Ioo (0 : ℝ) 1)
    (hξ : ∀ x ∈ O, ‖CR.rep ξ x‖ < M.radius)
    (heq : ∀ᵐ x ∂volume.restrict O, TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet ξ x) = 0)
    {f : X → H.Surface} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hqO : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) ∈ O)
    (hf : ∀ᶠ r in 𝓝 q, f r =
      M.point i r (CR.rep ξ (Complex.equivRealProdCLM ((M.cover.chart i).toFun r)))) :
    SolvesAt H M.data (J b.1) b.2 f q := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let C := M.cover.chart i
  let F := chartModel M.data M.disc M.scale i b.2
  let W := fun x => M.movedPoint b.2 i x (CR.rep ξ x)
  set x₀ := Complex.equivRealProdCLM (C.toFun q)
  let ψ := chartAt ℂ (W x₀)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.chart_mem_maximalAtlas _
  have hJ := (M.split _ hb.1).1
  have hF : ∀ r ∈ C.source, F (C.toFun r) = M.data.deform b.2 r := fun r hr =>
    M.model_coord b.2 hr
  have hpt : ∀ x ∈ O, chartPoint C x ∈ C.source ∧ C.toFun (chartPoint C x) = toC x := fun x hx =>
    M.chartPoint_mem (M.of_mem_offEast (hOi hx)).1
  -- where the values lie in the chart
  let O' := O ∩ W ⁻¹' ψ.source
  have hO' : IsOpen O' :=
    (M.continuousOn_movedPoint b.2 ξ hOi hξ).isOpen_inter_preimage hO ψ.open_source
  have hx₀ : x₀ ∈ O' := ⟨hqO, mem_chart_source ℂ _⟩
  obtain ⟨hc, gs, gt, hs, ht, hLp, hiff⟩ := M.weak_equation_of_section hψ hb ξ hO'
    (inter_subset_left.trans hOi) (fun x hx => hχ x hx.1)
    (fun x hx => Ioo_subset_Icc_self (hre x hx.1)) (fun x hx => hξ x hx.1) fun x hx => hx.2
  obtain ⟨hsm, he⟩ := contDiffOn_of_deformed_equation hp hp' (v := F)
    (A := fun q : ℝ × ℂ => chartCoeff ψ (fun _ => J b.1 q.1) (0, q.2))
    (W := Ioo (0 : ℝ) 1 ×ˢ ψ.target) (isOpen_Ioo.prod ψ.open_target)
    ((CurveBootstrap.contDiffOn_chartPath hψ hJ).mono
      (prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun q hq => chartCoeff_sq hψ hq.2 fun w => hJ.1 q.1 (Ioo_subset_Icc_self hq.1) _ w)
    hO' (fun x _ => (M.contDiff_chartModel i b.2).contDiffAt)
    (fun x _ => M.regular_chartModel hreg i _) hc
    (fun x hx => ⟨by
      rw [← (hpt x hx.1).2, hF _ (hpt x hx.1).1]
      exact hre x hx.1, ψ.map_source hx.2⟩)
    (fun K hK hKc => (hLp K hK hKc).1) (fun K hK hKc => (hLp K hK hKc).2) hs ht (by
      filter_upwards [hiff, ae_restrict_of_ae_restrict_of_subset inter_subset_left heq]
        with x h1 h2
      exact h1.2 h2)
  intro e he' a₀ ha₀ ht' hpe
  subst hpe
  refine M.toCurveModel.equation_param_of_reading hψ he' ha₀ ht' hq b.2
    (U := fun x => ψ (W x)) ?_ (hsm.contDiffAt (hO'.mem_nhds hx₀)) (ψ.map_source hx₀.2)
    (he _ hx₀)
  have hcont : ContinuousAt (fun r => Complex.equivRealProdCLM (C.toFun r)) (param e a₀) :=
    Complex.equivRealProdCLM.continuous.continuousAt.comp
      (C.continuousOn_toFun.continuousAt (C.open_source.mem_nhds hq))
  filter_upwards [hf, C.open_source.mem_nhds hq, hcont.eventually (hO'.mem_nhds hx₀)]
    with r hr hrC hrO
  rw [ψ.left_inv hrO.2, TwistedDiagram.over, hr]
  show _ = H.twist _ (M.point i (chartPoint C _) _)
  rw [M.chartPoint_coord hrC, ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun z => H.twist z _) (hF r hrC).symm

end CurveModel

end BorderedFloer.Isotopy
