/-
The angular form of family data and its variation in the parameter.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.FamilyInterface
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Polar
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Canon.Lemmas.Manifold.Propagator.Retraction
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus

/-!
# The angular form of family data

Family data `τ`, `α` give on the parameters, the points and the nonzero vectors in the framing
`τ 0` one closed two-form, whose pull-backs to the polar coordinates are the angular forms.  It
differs from its slice at the parameter zero by the derivative of a one-form, invariant under
positive multiples of the vector and zero on that slice.

## Main definitions and results

* `Gauge.AxelrodSinger.angularData`: the two-form.
* `Gauge.AxelrodSinger.pullback_faceMap_angularData`: its pull-back to polar coordinates.
* `Gauge.AxelrodSinger.exists_angularPrimitive`: the one-form.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Module
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel anomalyConstant)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Normed

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

/-- Angular forms commute with linear changes of the parameters. -/
theorem angularForm_comp_linear (π : P' →L[ℝ] P) {G : P → EuclideanSpace ℝ (Fin 3)}
    {α : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)} {q : P'} (hG : DifferentiableAt ℝ G (π q))
    (h0 : G (π q) ≠ 0) (hα : DifferentiableAt ℝ α (π q)) :
    angularForm (fun y => G (π y)) (fun y => (α (π y)).comp π) q =
      (angularForm G α (π q)).compContinuousLinearMap π := by
  set θ : P → P [⋀^Fin 1]→L[ℝ] ℝ := fun y => ContinuousAlternatingMap.ofSubsingleton ℝ P ℝ
    (0 : Fin 1) ((innerSL ℝ (‖G y‖⁻¹ • G y)).comp (α y)) with hθ
  have hθd : DifferentiableAt ℝ θ (π q) :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt).comp (π q)
        (((innerSL ℝ).differentiableAt.comp (π q) ((((hG.norm ℝ h0).inv
          (norm_ne_zero_iff.2 h0))).smul hG)).clm_comp hα)
  have hd := _root_.extDeriv_pullback (f := π) (x := q) (r := ∞) hθd π.contDiff.contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  simp only [π.fderiv] at hd
  have hfd : fderiv ℝ (fun y => G (π y)) q = (fderiv ℝ G (π q)).comp π :=
    (hG.hasFDerivAt.comp q π.hasFDerivAt).fderiv
  have heq : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ P' ℝ (0 : Fin 1)
      ((innerSL ℝ (‖G (π y)‖⁻¹ • G (π y))).comp ((α (π y)).comp π))) =
        fun y => (θ (π y)).compContinuousLinearMap π := by
    funext y
    ext v
    rfl
  simp only [angularForm]
  rw [hfd, heq, hd]
  ext v
  rfl

end Normed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))

/-- The coordinates in the framing of the parameter of a vector given in the first framing. -/
def framingTransition (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) :=
  (τ q.1 q.2.1).symm (τ 0 q.2.1 q.2.2)

/-- The component of the one-form along the direction. -/
def transgressionData :
    (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ :=
  fun q => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × (E₃ × E₃)) ℝ (0 : Fin 1)
    ((innerSL ℝ (‖framingTransition τ q‖⁻¹ • framingTransition τ q)).comp
      ((α (q.1, q.2.1)).comp ((ContinuousLinearMap.fst ℝ ℝ (E₃ × E₃)).prod
        ((ContinuousLinearMap.fst ℝ E₃ E₃).comp (ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃))))))

/-- **The angular form of the data**: the solid angle of the direction plus the derivative of the
component of the one-form along it. -/
def angularData :
    (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
  directionAngle familyModel (framingTransition τ) +
    anomalyConstant • Manifold.extDeriv familyModel (transgressionData τ α)

variable (M) in
/-- The nonzero vectors, with parameter and point. -/
def vectorSet : Set (ℝ × (M × EuclideanSpace ℝ (Fin 3))) :=
  {q | q.2.2 ≠ 0}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isOpen_vectorSet : IsOpen (vectorSet M) :=
  isOpen_ne.preimage (continuous_snd.comp continuous_snd)

/-- The point and framed direction, with parameter, of polar coordinates in the chart at `x₀`. -/
def faceMap (x₀ : M) (q : ℝ × PolarSpace) : ℝ × (M × EuclideanSpace ℝ (Fin 3)) :=
  (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1, framedDirection x₀ (τ 0) (q.2.1, q.2.2.2))

variable {τ α} {o : Manifold.Orientation (𝓡 3) M}

/-- The inverse of the framing of the parameter is smooth. -/
theorem contMDiffAt_framingTransition (hd : IsFamilyData o τ α)
    (q₀ : ℝ × (M × EuclideanSpace ℝ (Fin 3))) :
    ContMDiffAt familyModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (framingTransition τ) q₀ := by
  set x₀ := q₀.2.1
  set c : Fin 3 → ℝ × M → E₃ := fun i p =>
    tangentCoordChange (𝓡 3) p.2 x₀ p.2 (τ p.1 p.2 (EuclideanSpace.single i 1))
  have hc : ∀ i (t : ℝ), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ (c i) (t, x₀) :=
    fun i t => ((Bundle.contMDiffAt_totalSpace).1 (hd.smooth_framing i (t, x₀))).2
  set L : ℝ × M → E₃ →L[ℝ] E₃ := fun p => ∑ i : Fin 3,
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (c i p) with hL
  have hLs : ∀ t : ℝ, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E₃ →L[ℝ] E₃) ∞ L (t, x₀) := fun t =>
    ContMDiffAt.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ E₃ E₃
      (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff.comp_contMDiffAt (hc i t)
  have hLe : ∀ p v, L p v = tangentCoordChange (𝓡 3) p.2 x₀ p.2 (τ p.1 p.2 v) := by
    intro p v
    let A : E₃ →ₗ[ℝ] E₃ := (tangentCoordChange (𝓡 3) p.2 x₀ p.2).toLinearMap.comp
      (τ p.1 p.2).toLinearMap
    have hA : ((L p : E₃ →L[ℝ] E₃) : E₃ →ₗ[ℝ] E₃) = A := by
      refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      show L p (EuclideanSpace.single j 1) = c j p
      simp [hL, PiLp.single_apply, ite_smul]
    exact congrArg (fun T : E₃ →ₗ[ℝ] E₃ => T v) hA
  have hunit : ∀ p : ℝ × M, p.2 ∈ (extChartAt (𝓡 3) x₀).source → IsUnit (L p) := fun p hp => by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hi : Function.Injective (L p).toLinearMap := LinearMap.ker_eq_bot.1
      (LinearMap.ker_eq_bot'.2 fun v hv => by
        have hv' : tangentCoordChange (𝓡 3) p.2 x₀ p.2 (τ p.1 p.2 v) = 0 := (hLe p v).symm.trans hv
        have h1 := tangentCoordChange_comp (I := 𝓡 3) (w := p.2) (x := x₀) (y := p.2) (z := p.2)
          (v := τ p.1 p.2 v) ⟨⟨mem_extChartAt_source _, hp⟩, mem_extChartAt_source _⟩
        have h3 : tangentCoordChange (𝓡 3) x₀ p.2 p.2 (tangentCoordChange (𝓡 3) p.2 x₀ p.2
            (τ p.1 p.2 v)) = 0 := (congrArg _ hv').trans (map_zero _)
        have h4 := tangentCoordChange_self (I := 𝓡 3) (x := p.2) (z := p.2) (v := τ p.1 p.2 v)
          (mem_extChartAt_source _)
        exact (LinearEquiv.map_eq_zero_iff _).1 (h4.symm.trans (h1.symm.trans h3)))
    exact ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hp : ∀ᶠ q in 𝓝 q₀, q.2.1 ∈ (extChartAt (𝓡 3) x₀).source :=
    (continuous_snd.fst.tendsto q₀).eventually (extChartAt_source_mem_nhds x₀)
  have hf : ContMDiff familyModel (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × (M × E₃) => (q.1, q.2.1) :=
    contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
  have hf0 : ContMDiff familyModel (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × (M × E₃) => ((0 : ℝ), q.2.1) :=
    contMDiff_const.prodMk (contMDiff_fst.comp contMDiff_snd)
  have hinv : ContMDiffAt familyModel 𝓘(ℝ, E₃ →L[ℝ] E₃) ∞
      (fun q : ℝ × (M × E₃) => Ring.inverse (L (q.1, q.2.1))) q₀ := by
    obtain ⟨u, hu⟩ := hunit (q₀.1, x₀) (mem_extChartAt_source x₀)
    have hr : ContDiffAt ℝ ∞ (Ring.inverse : (E₃ →L[ℝ] E₃) → E₃ →L[ℝ] E₃) (L (q₀.1, x₀)) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hr.comp_contMDiffAt (f := fun q : ℝ × (M × E₃) => L (q.1, q.2.1))
      (ContMDiffAt.comp (g := L) q₀ (hLs q₀.1) (hf q₀))
  refine ((hinv.clm_apply ((ContMDiffAt.comp (g := L) q₀ (hLs 0) (hf0 q₀)).clm_apply
    (contMDiff_snd.comp contMDiff_snd q₀)))).congr_of_eventuallyEq ?_
  filter_upwards [hp] with q hq
  show framingTransition τ q = Ring.inverse (L (q.1, q.2.1)) (L (0, q.2.1) q.2.2)
  have h1 : L (0, q.2.1) q.2.2 = L (q.1, q.2.1) (framingTransition τ q) := by
    rw [hLe, hLe, framingTransition, LinearEquiv.apply_symm_apply]
  rw [h1]
  exact (congrArg (fun T : E₃ →L[ℝ] E₃ => T (framingTransition τ q))
    (Ring.inverse_mul_cancel _ (hunit (q.1, q.2.1) hq))).symm

omit [IsManifold (𝓡 3) ∞ M] in
theorem framingTransition_ne_zero {q : ℝ × (M × EuclideanSpace ℝ (Fin 3))}
    (hq : q ∈ vectorSet M) : framingTransition τ q ≠ 0 :=
  fun h => hq ((LinearEquiv.map_eq_zero_iff _).1 ((LinearEquiv.map_eq_zero_iff _).1 h))

/-- The component of the one-form along the direction is smooth. -/
theorem isSmoothFormOn_transgressionData (hd : IsFamilyData o τ α) :
    Manifold.IsSmoothFormOn familyModel (vectorSet M) (transgressionData τ α) := by
  intro q₀ hq₀
  set x₀ := q₀.2.1
  set φ := extChartAt (𝓡 3) x₀
  set ψ : ℝ × (E₃ × E₃) → ℝ × (M × E₃) := fun w => (w.1, φ.symm w.2.1, w.2.2)
  have hsymm : ∀ w, (extChartAt familyModel q₀).symm w = ψ w := fun w => by
    rw [extChartAt_prod, extChartAt_prod]
    simp [ψ, φ, x₀, chartAt_self_eq]
  have hpt : ψ (extChartAt familyModel q₀ q₀) = q₀ := by rw [← hsymm, extChartAt_to_inv]
  have hz : (extChartAt familyModel q₀ q₀).2.1 ∈ φ.target := by
    rw [extChartAt_prod, extChartAt_prod]
    exact φ.map_source (mem_extChartAt_source x₀)
  set w₀ := extChartAt familyModel q₀ q₀
  have hGw : ContDiffAt ℝ ∞ (fun w => framingTransition τ (ψ w)) w₀ := by
    have h := (contMDiffAt_iff.1 (contMDiffAt_framingTransition hd q₀)).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [← hsymm, chartAt_self_eq]
  have h0 : framingTransition τ (ψ w₀) ≠ 0 := by
    rw [hpt]
    exact framingTransition_ne_zero hq₀
  set N : ℝ × (E₃ × E₃) →L[ℝ] ℝ × E₃ := (ContinuousLinearMap.fst ℝ ℝ (E₃ × E₃)).prod
    ((ContinuousLinearMap.fst ℝ E₃ E₃).comp (ContinuousLinearMap.snd ℝ ℝ (E₃ × E₃)))
  set a : ℝ × (E₃ × E₃) → ℝ × E₃ →L[ℝ] E₃ := fun w => (α (w.1, φ.symm w.2.1)).comp
    ((ContinuousLinearMap.fst ℝ ℝ E₃).prod ((tangentCoordChange (𝓡 3) x₀ (φ.symm w.2.1)
      (φ.symm w.2.1)).comp (ContinuousLinearMap.snd ℝ ℝ E₃)))
  have ha : ContDiffAt ℝ ∞ a w₀ :=
    ((hd.smooth_form x₀).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds
      (show (w₀.1, w₀.2.1) ∈ univ ×ˢ φ.target from ⟨mem_univ _, hz⟩))).comp w₀
        (contDiffAt_fst.prodMk (contDiffAt_fst.comp w₀ contDiffAt_snd))
  have hmain : ContDiffAt ℝ ∞ (fun w => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × (E₃ × E₃)) ℝ
      (0 : Fin 1) ((innerSL ℝ (‖framingTransition τ (ψ w)‖⁻¹ • framingTransition τ (ψ w))).comp
        ((a w).comp N))) w₀ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × (E₃ × E₃)) (F := ℝ)
      (0 : Fin 1)).contDiff.contDiffAt.comp w₀
      (((innerSL ℝ).contDiff.contDiffAt.comp w₀ (((hGw.norm ℝ h0).inv
        (norm_ne_zero_iff.2 h0)).smul hGw)).clm_comp (ha.clm_comp contDiffAt_const))
  refine hmain.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  have hev : ∀ᶠ w in 𝓝[range familyModel] w₀, w.2.1 ∈ φ.target :=
    (continuous_snd.fst.continuousWithinAt).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  filter_upwards [hev] with w hw
  have ht : ∀ v : ℝ × (E₃ × E₃),
      (tangentCoordChange familyModel q₀ (ψ w) (ψ w) v : ℝ × (E₃ × E₃)) =
        (v.1, tangentCoordChange (𝓡 3) x₀ (φ.symm w.2.1) (φ.symm w.2.1) v.2.1, v.2.2) := fun v => by
    have hs : φ.symm w.2.1 ∈ φ.source := φ.map_target hw
    have h1 := tangentCoordChange_prod (I := 𝓘(ℝ, ℝ)) (J := (𝓡 3).prod (𝓡 3)) (p := q₀)
      (q := ψ w) (z := ψ w) ⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq]⟩ ⟨by
        rw [extChartAt_prod]
        exact ⟨hs, by simp [chartAt_self_eq]⟩, mem_extChartAt_source _⟩
    have h2 := tangentCoordChange_prod (I := 𝓡 3) (J := 𝓡 3) (p := q₀.2)
      (q := (ψ w).2) (z := (ψ w).2) ⟨hs, mem_extChartAt_source _⟩
      ⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq]⟩
    rw [h1]
    show ((tangentCoordChange 𝓘(ℝ, ℝ) q₀.1 w.1 w.1 v.1 : ℝ),
      (tangentCoordChange ((𝓡 3).prod (𝓡 3)) q₀.2 (ψ w).2 (ψ w).2 v.2 : E₃ × E₃)) = _
    rw [h2, tangentCoordChange_modelSpace_eq_id]
    show _ = ((v.1, (tangentCoordChange (𝓡 3) x₀ (φ.symm w.2.1) (φ.symm w.2.1) v.2.1, v.2.2)) :
      ℝ × (E₃ × E₃))
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show tangentCoordChange (𝓡 3) q₀.2.2 w.2.2 w.2.2 v.2.2 = v.2.2
    rw [tangentCoordChange_modelSpace_eq_id]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  show formInChartB familyModel q₀ (transgressionData τ α) w v = _
  rw [formInChart_apply, hsymm]
  show inner ℝ (‖framingTransition τ (ψ w)‖⁻¹ • framingTransition τ (ψ w))
      (α (w.1, φ.symm w.2.1) (_, _)) =
    inner ℝ (‖framingTransition τ (ψ w)‖⁻¹ • framingTransition τ (ψ w)) (a w (N (v 0)))
  exact congrArg (fun u : ℝ × (E₃ × E₃) => inner ℝ (‖framingTransition τ (ψ w)‖⁻¹ •
    framingTransition τ (ψ w)) (α (w.1, φ.symm w.2.1) (u.1, u.2.1))) (ht (v 0))

/-- The angular form of the data is smooth. -/
theorem isSmoothFormOn_angularData (hd : IsFamilyData o τ α) :
    Manifold.IsSmoothFormOn familyModel (vectorSet M) (angularData τ α) :=
  (isSmoothFormOn_directionAngle isOpen_vectorSet (fun q _ => contMDiffAt_framingTransition hd q)
    fun _ hq => framingTransition_ne_zero hq).add
      (((isSmoothFormOn_transgressionData hd).extDeriv isOpen_vectorSet).smul _)

/-- The angular form of the data is closed. -/
theorem extDeriv_angularData (hd : IsFamilyData o τ α)
    {q : ℝ × (M × EuclideanSpace ℝ (Fin 3))} (hq : q ∈ vectorSet M) :
    Manifold.extDeriv familyModel (angularData τ α) q = 0 := by
  rw [angularData, (isSmoothFormOn_directionAngle isOpen_vectorSet
    (fun q _ => contMDiffAt_framingTransition hd q) fun _ hq => framingTransition_ne_zero hq
    ).extDeriv_add (((isSmoothFormOn_transgressionData hd).extDeriv isOpen_vectorSet).smul _) hq,
    extDeriv_directionAngle isOpen_vectorSet (fun q _ => contMDiffAt_framingTransition hd q)
      (fun _ hq => framingTransition_ne_zero hq) hq, Manifold.extDeriv_smul, Pi.smul_apply,
    extDeriv_extDeriv_apply isOpen_vectorSet (isSmoothFormOn_transgressionData hd) hq]
  simp

/-- The vector of unit length on the ray. -/
def unitVector (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) : ℝ × (M × EuclideanSpace ℝ (Fin 3)) :=
  (q.1, q.2.1, ‖q.2.2‖⁻¹ • q.2.2)

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiffAt_unitVector {q : ℝ × (M × EuclideanSpace ℝ (Fin 3))} (hq : q ∈ vectorSet M) :
    ContMDiffAt familyModel familyModel ∞ unitVector q :=
  contMDiffAt_fst.prodMk (((contMDiff_fst.comp contMDiff_snd) q).prodMk
    (ContDiffAt.comp_contMDiffAt (g := fun v : E₃ => ‖v‖⁻¹ • v)
      (f := fun q : ℝ × (M × E₃) => q.2.2) (x := q)
      (((contDiffAt_id.norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_id)
      ((contMDiff_snd.comp contMDiff_snd) q)))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem unitVector_mem {q : ℝ × (M × EuclideanSpace ℝ (Fin 3))} (hq : q ∈ vectorSet M) :
    unitVector q ∈ vectorSet M :=
  smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hq)) hq

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem unitVector_unitVector {q : ℝ × (M × EuclideanSpace ℝ (Fin 3))} (hq : q ∈ vectorSet M) :
    unitVector (unitVector q) = unitVector q := by
  have hn : ‖‖q.2.2‖⁻¹ • q.2.2‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  simp [unitVector, hn]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the change of length keeps the parameter and the point. -/
theorem mfderiv_unitVector_apply {q : ℝ × (M × EuclideanSpace ℝ (Fin 3))} (hq : q ∈ vectorSet M)
    (v : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    ((mfderiv familyModel familyModel unitVector q v : ℝ × (E₃ × E₃)).1,
      (mfderiv familyModel familyModel unitVector q v : ℝ × (E₃ × E₃)).2.1) = (v.1, v.2.1) := by
  have hN : MDifferentiableAt familyModel 𝓘(ℝ, E₃)
      (fun q : ℝ × (M × E₃) => ‖q.2.2‖⁻¹ • q.2.2) q :=
    ((((differentiableAt_id.norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).smul
      differentiableAt_id).mdifferentiableAt (x := q.2.2)).comp q
        (f := fun q : ℝ × (M × E₃) => q.2.2)
          (mdifferentiableAt_snd.comp q mdifferentiableAt_snd)
  have hd : HasMFDerivAt familyModel familyModel (unitVector (M := M)) q _ :=
    (hasMFDerivAt_fst q).prodMk
      (((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) q.2).comp q (hasMFDerivAt_snd q)).prodMk
        hN.hasMFDerivAt)
  rw [hd.mfderiv]
  rfl

/-- The angular form does not see the length of the vector. -/
theorem pullback_unitVector_angularData (hd : IsFamilyData o τ α)
    {q : ℝ × (M × EuclideanSpace ℝ (Fin 3))} (hq : q ∈ vectorSet M) :
    Manifold.pullback familyModel familyModel unitVector (angularData τ α) q =
      angularData τ α q := by
  have hN : ∀ y : E₃, y ≠ 0 → ContDiffAt ℝ ∞ (fun v : E₃ => ‖v‖⁻¹ • v) y := fun y hy =>
    ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  have hnorm : ∀ {G : ℝ × (M × E₃) → E₃} {x : ℝ × (M × E₃)},
      MDifferentiableAt familyModel 𝓘(ℝ, E₃) G x → G x ≠ 0 →
      directionAngle familyModel (fun y => ‖G y‖⁻¹ • G y) x = directionAngle familyModel G x := by
    intro G x hG h0
    have h1 := pullback_directionAngle_apply (G := fun v : E₃ => ‖v‖⁻¹ • v)
      ((hN _ h0).differentiableAt (by simp)).mdifferentiableAt hG
    have h2 := pullback_directionAngle_apply (G := fun v : E₃ => v)
      mdifferentiableAt_id hG
    refine h1.symm.trans (Eq.trans ?_ h2)
    ext v
    rw [pullback_apply, pullback_apply]
    exact congrArg (fun F : E₃ [⋀^Fin 2]→L[ℝ] ℝ =>
        F fun i => (mfderiv familyModel 𝓘(ℝ, E₃) G x (v i) : E₃))
      (directionAngle_smul (P := E₃) (G := fun v : E₃ => v) (c := fun v : E₃ => ‖v‖⁻¹)
        differentiableAt_id ((differentiableAt_id.norm ℝ h0).inv (norm_ne_zero_iff.2 h0))
        (inv_pos.2 (norm_pos_iff.2 h0)))
  have hGu : ∀ y ∈ vectorSet M, framingTransition τ (unitVector y) =
      ‖y.2.2‖⁻¹ • framingTransition τ y := fun y _ => by
    show (τ y.1 y.2.1).symm (τ 0 y.2.1 (‖y.2.2‖⁻¹ • y.2.2)) = _
    rw [map_smul, map_smul]
    rfl
  have hunit : ∀ y ∈ vectorSet M,
      ‖framingTransition τ (unitVector y)‖⁻¹ • framingTransition τ (unitVector y) =
        ‖framingTransition τ y‖⁻¹ • framingTransition τ y := fun y hy => by
    rw [hGu y hy, norm_smul, norm_inv, norm_norm, mul_inv, inv_inv, smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.2 (show y.2.2 ≠ 0 from hy)]
  have hT := contMDiffAt_framingTransition hd
  have hA : ∀ y ∈ vectorSet M, Manifold.pullback familyModel familyModel unitVector
      (transgressionData τ α) y = transgressionData τ α y := fun y hy => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    show inner ℝ (‖framingTransition τ (unitVector y)‖⁻¹ • framingTransition τ (unitVector y))
      (α (y.1, y.2.1) ((mfderiv familyModel familyModel unitVector y (v 0) : ℝ × (E₃ × E₃)).1,
        (mfderiv familyModel familyModel unitVector y (v 0) : ℝ × (E₃ × E₃)).2.1)) =
      inner ℝ (‖framingTransition τ y‖⁻¹ • framingTransition τ y)
        (α (y.1, y.2.1) ((v 0 : ℝ × (E₃ × E₃)).1, (v 0 : ℝ × (E₃ × E₃)).2.1))
    rw [hunit y hy]
    exact congrArg (fun u : ℝ × E₃ => inner ℝ (‖framingTransition τ y‖⁻¹ • framingTransition τ y)
      (α (y.1, y.2.1) u)) (mfderiv_unitVector_apply hy (v 0))
  have hd1 : Manifold.pullback familyModel familyModel unitVector
      (Manifold.extDeriv familyModel (transgressionData τ α)) q =
        Manifold.extDeriv familyModel (transgressionData τ α) q :=
    ((isSmoothFormOn_transgressionData hd).extDeriv_pullback isOpen_vectorSet
      (fun y hy => contMDiffAt_unitVector hy) (fun y hy => unitVector_mem hy) hq).symm.trans
        (extDeriv_congr_of_eqOn isOpen_vectorSet hA hq)
  have hd2 : Manifold.pullback familyModel familyModel unitVector
      (directionAngle familyModel (framingTransition τ)) q =
        directionAngle familyModel (framingTransition τ) q := by
    rw [pullback_directionAngle_apply ((hT _).mdifferentiableAt (by simp))
        ((contMDiffAt_unitVector hq).mdifferentiableAt (by simp)),
      ← hnorm (((hT _).comp q (contMDiffAt_unitVector hq)).mdifferentiableAt (by simp))
        (framingTransition_ne_zero (unitVector_mem hq)),
      ← hnorm ((hT q).mdifferentiableAt (by simp)) (framingTransition_ne_zero hq)]
    exact directionAngle_congr (eventually_of_mem (isOpen_vectorSet.mem_nhds hq) hunit)
  rw [angularData, Manifold.pullback_add, Manifold.pullback_smul, Pi.add_apply, Pi.smul_apply,
    hd1, hd2]
  rfl

/-- The same vector at the parameter zero. -/
def zeroTime (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) : ℝ × (M × EuclideanSpace ℝ (Fin 3)) :=
  (0, q.2)

/-- **The variation of the angular form** in the parameter is the derivative of a one-form that is
invariant under positive multiples of the vector and zero on the slice at zero. -/
theorem exists_angularPrimitive (hd : IsFamilyData o τ α) :
    ∃ ζ : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothFormOn familyModel (vectorSet M) ζ ∧
      (∀ q ∈ vectorSet M, Manifold.extDeriv familyModel ζ q =
        angularData τ α q -
        Manifold.pullback familyModel familyModel zeroTime (angularData τ α) q) ∧
      (∀ q ∈ vectorSet M, Manifold.pullback familyModel familyModel unitVector ζ q = ζ q) ∧
      ∀ q ∈ vectorSet M, Manifold.pullback familyModel familyModel zeroTime ζ q = 0 := by
  set Z := zeroTime (M := M)
  have hZ : ContMDiff familyModel familyModel ∞ Z := contMDiff_const.prodMk contMDiff_snd
  have hZO : MapsTo Z (vectorSet M) (vectorSet M) := fun q hq => hq
  have hω := isSmoothFormOn_angularData hd
  obtain ⟨ζ₀, hζ₀, hζ₀d⟩ := exists_extDeriv_eq_sub_pullback (I := familyModel) (q := 1)
    (O := vectorSet M) (G := fun p => (p.2 * p.1.1, p.1.2)) isOpen_vectorSet
    (fun x hx t => ⟨hx, ((contMDiff_snd.mul (contMDiff_fst.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_fst)).contMDiffAt⟩)
    (fun x _ => by simp) hω fun x hx => extDeriv_angularData hd hx
  have hG0 : (fun y : ℝ × (M × E₃) => (((0 : ℝ) * y.1, y.2) : ℝ × (M × E₃))) = Z :=
    funext fun y => by simp [Z, zeroTime]
  simp only [hG0] at hζ₀d
  have hpp : ∀ {k : ℕ} (θ : (y : ℝ × (M × E₃)) → TangentSpace familyModel y [⋀^Fin k]→L[ℝ] ℝ)
      (f g : ℝ × (M × E₃) → ℝ × (M × E₃)) (x : ℝ × (M × E₃)),
      MDifferentiableAt familyModel familyModel f (g x) →
      MDifferentiableAt familyModel familyModel g x →
      Manifold.pullback familyModel familyModel g
        (Manifold.pullback familyModel familyModel f θ) x =
        Manifold.pullback familyModel familyModel (fun y => f (g y)) θ x :=
    fun θ f g x hf hg => pullback_pullback_at hf hg θ
  set ζ₁ := ζ₀ - Manifold.pullback familyModel familyModel Z ζ₀
  have hζ₁ : Manifold.IsSmoothFormOn familyModel (vectorSet M) ζ₁ :=
    hζ₀.sub (hζ₀.pullback isOpen_vectorSet (fun x _ => hZ x) hZO)
  have hZ₁ : ∀ q ∈ vectorSet M, Manifold.pullback familyModel familyModel Z ζ₁ q = 0 :=
    fun q _ => by
    rw [Manifold.pullback_sub, Pi.sub_apply,
      hpp ζ₀ Z Z q ((hZ _).mdifferentiableAt (by simp)) ((hZ q).mdifferentiableAt (by simp))]
    exact sub_self _
  have hζ₁d : ∀ q ∈ vectorSet M, Manifold.extDeriv familyModel ζ₁ q =
      angularData τ α q - Manifold.pullback familyModel familyModel Z (angularData τ α) q := by
    intro q hq
    rw [hζ₀.extDeriv_sub (hζ₀.pullback isOpen_vectorSet (fun x _ => hZ x) hZO) hq,
      hζ₀.extDeriv_pullback isOpen_vectorSet (fun x _ => hZ x) hZO hq, hζ₀d q hq]
    refine (sub_eq_self).2 ?_
    have h1 : Manifold.pullback familyModel familyModel Z (Manifold.extDeriv familyModel ζ₀) q =
        Manifold.pullback familyModel familyModel Z (angularData τ α -
          Manifold.pullback familyModel familyModel Z (angularData τ α)) q := by
      ext v
      rw [pullback_apply, pullback_apply, hζ₀d _ (hZO hq)]
      rfl
    rw [h1, Manifold.pullback_sub, Pi.sub_apply,
      hpp (angularData τ α) Z Z q ((hZ _).mdifferentiableAt (by simp))
        ((hZ q).mdifferentiableAt (by simp))]
    exact sub_self _
  have hU : ∀ q ∈ vectorSet M, MDifferentiableAt familyModel familyModel unitVector q :=
    fun q hq => (contMDiffAt_unitVector hq).mdifferentiableAt (by simp)
  refine ⟨Manifold.pullback familyModel familyModel unitVector ζ₁,
    hζ₁.pullback isOpen_vectorSet (fun x hx => contMDiffAt_unitVector hx)
      (fun x hx => unitVector_mem hx), fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hζ₁.extDeriv_pullback isOpen_vectorSet (fun x hx => contMDiffAt_unitVector hx)
      (fun x hx => unitVector_mem hx) hq]
    have h1 : Manifold.pullback familyModel familyModel unitVector
        (Manifold.extDeriv familyModel ζ₁) q = Manifold.pullback familyModel familyModel unitVector
          (angularData τ α - Manifold.pullback familyModel familyModel Z (angularData τ α)) q := by
      ext v
      rw [pullback_apply, pullback_apply, hζ₁d _ (unitVector_mem hq)]
      rfl
    rw [h1, Manifold.pullback_sub, Pi.sub_apply, pullback_unitVector_angularData hd hq]
    refine congrArg (angularData τ α q - ·) ?_
    rw [hpp (angularData τ α) Z unitVector q ((hZ _).mdifferentiableAt (by simp)) (hU q hq)]
    refine (hpp (angularData τ α) unitVector Z q (hU _ (hZO hq))
      ((hZ q).mdifferentiableAt (by simp))).symm.trans ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, pullback_apply]
    exact congrArg (fun F : (ℝ × (E₃ × E₃)) [⋀^Fin 2]→L[ℝ] ℝ =>
        F fun i => (mfderiv familyModel familyModel Z q (v i) : ℝ × (E₃ × E₃)))
      (pullback_unitVector_angularData hd (hZO hq))
  · rw [hpp ζ₁ unitVector unitVector q (hU _ (unitVector_mem hq)) (hU q hq)]
    have hev : (fun y => unitVector (unitVector y)) =ᶠ[𝓝 q] unitVector (M := M) :=
      eventually_of_mem (isOpen_vectorSet.mem_nhds hq) fun y hy => unitVector_unitVector hy
    ext v
    rw [pullback_apply, pullback_apply, hev.mfderiv_eq, unitVector_unitVector hq]
  · rw [hpp ζ₁ unitVector Z q (hU _ (hZO hq)) ((hZ q).mdifferentiableAt (by simp))]
    refine (hpp ζ₁ Z unitVector q ((hZ _).mdifferentiableAt (by simp)) (hU q hq)).symm.trans ?_
    ext v
    rw [pullback_apply, hZ₁ _ (unitVector_mem hq)]
    rfl

/-- The differential of the face map on the parameter and the point. -/
theorem pullback_faceMap_transgressionData (x₀ : M) {q : ℝ × PolarSpace}
    (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hs : ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ (faceMap τ x₀) q) :
    Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀) (transgressionData τ α) q =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × PolarSpace) ℝ (0 : Fin 1)
        ((innerSL ℝ (‖framingTransition τ (faceMap τ x₀ q)‖⁻¹ •
          framingTransition τ (faceMap τ x₀ q))).comp (familyConnection α x₀ q)) := by
  set φ := extChartAt (𝓡 3) x₀
  have hψ : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡 3) φ.symm q.2.1 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq)).mdifferentiableAt (by simp)
  have hpl : HasMFDerivAt 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℝ × PolarSpace => (y.1, φ.symm y.2.1)) q (placeDifferential x₀ q) := by
    have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
      (show φ.symm q.2.1 ∈ (chartAt E₃ x₀).source by
        rw [← extChartAt_source (𝓡 3)]; exact φ.map_target hq)
    rw [show φ (φ.symm q.2.1) = q.2.1 from φ.right_inv hq,
      ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1
    have h2 := hψ.hasMFDerivAt
    rw [h1] at h2
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).hasMFDerivAt).prodMk
      (h2.comp q ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).hasMFDerivAt)
  have hpr : HasMFDerivAt familyModel (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℝ × (M × E₃) => (y.1, y.2.1)) (faceMap τ x₀ q) _ :=
    (hasMFDerivAt_fst _).prodMk ((hasMFDerivAt_fst _).comp _ (hasMFDerivAt_snd _))
  have hcomp := hasMFDerivAt_unique
    (hpr.comp q (hs.mdifferentiableAt (by simp)).hasMFDerivAt) hpl
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  show inner ℝ _ (α _ ((mfderiv 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀) q (v 0) :
      ℝ × (E₃ × E₃)).1, (mfderiv 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀) q (v 0) :
      ℝ × (E₃ × E₃)).2.1)) = inner ℝ _ (α _ (placeDifferential x₀ q (v 0)))
  refine congrArg (fun w => inner ℝ _ (α _ w)) ?_
  exact congrArg (fun L : ℝ × PolarSpace →L[ℝ] ℝ × E₃ => L (v 0)) hcomp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The framed directions of nonzero vectors do not vanish. -/
theorem framedDirection_ne_zero [IsManifold (𝓡 3) ∞ M]
    (σ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x₀ : M)
    {z u : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (hu : u ≠ 0) :
    framedDirection x₀ σ (z, u) ≠ 0 := by
  intro h
  set p := (extChartAt (𝓡 3) x₀).symm z
  have h1 : tangentCoordChange (𝓡 3) x₀ p p u = 0 :=
    (LinearEquiv.map_eq_zero_iff (σ p).symm).1 h
  have hx := (extChartAt (𝓡 3) x₀).map_target hz
  have h2 := tangentCoordChange_comp (I := 𝓡 3) (w := x₀) (x := p) (y := x₀) (z := p) (v := u)
    ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩
  rw [h1, map_zero, tangentCoordChange_self hx] at h2
  exact hu h2.symm

theorem faceMap_mem (x₀ : M) {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hu : q.2.2.2 ≠ 0) : faceMap τ x₀ q ∈ vectorSet M :=
  framedDirection_ne_zero _ x₀ hq hu

theorem framingTransition_faceMap (x₀ : M) (q : ℝ × PolarSpace) :
    framingTransition τ (faceMap τ x₀ q) = framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2) :=
  congrArg (τ q.1 _).symm (LinearEquiv.apply_symm_apply _ _)

/-- The face map is smooth. -/
theorem contMDiffAt_faceMap
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (x₀ : M) {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ (faceMap τ x₀) q :=
  contDiffAt_fst.contMDiffAt.prodMk
    ((((contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hq)
      ).comp q (f := fun q : ℝ × PolarSpace => q.2.1)
        (contDiffAt_fst.comp q contDiffAt_snd).contMDiffAt).prodMk
    ((Manifold.contDiffAt_framedDirection isOpen_univ hτ x₀ (w := (q.2.1, q.2.2.2)) hq
      (mem_univ _)).comp q (f := fun q : ℝ × PolarSpace => (q.2.1, q.2.2.2))
        ((contDiffAt_fst.comp q contDiffAt_snd).prodMk
          (contDiffAt_snd.comp q (contDiffAt_snd.comp q contDiffAt_snd)))).contMDiffAt)

/-- **In polar coordinates the angular form of the data is the angular form** of the direction in
the framing of the parameter. -/
theorem pullback_faceMap_angularData (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (x₀ : M) {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hu : q.2.2.2 ≠ 0) :
    Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀) (angularData τ α) q =
      angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
        (familyConnection α x₀) q := by
  set O : Set (ℝ × PolarSpace) :=
    {y | y.2.1 ∈ (extChartAt (𝓡 3) x₀).target ∧ y.2.2.2 ≠ 0}
  have hO : IsOpen O := ((isOpen_extChartAt_target x₀).preimage continuous_snd.fst).inter
    (isOpen_ne.preimage continuous_snd.snd.snd)
  have hΦ : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ, ℝ × PolarSpace) familyModel ∞ (faceMap τ x₀) y :=
    fun y hy => contMDiffAt_faceMap hτ x₀ hy.1
  have hΦO : MapsTo (faceMap τ x₀) O (vectorSet M) := fun y hy => faceMap_mem x₀ hy.1 hy.2
  have hG : ∀ y, framingTransition τ (faceMap τ x₀ y) =
      framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2) := framingTransition_faceMap x₀
  have h1 : Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀)
      (directionAngle familyModel (framingTransition τ)) q =
        (solidAngleForm (framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))).compContinuousLinearMap
          (fderiv ℝ (fun q : ℝ × PolarSpace =>
            framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2)) q) := by
    rw [pullback_directionAngle_apply
        ((contMDiffAt_framingTransition hd _).mdifferentiableAt (by simp))
        ((hΦ q ⟨hq, hu⟩).mdifferentiableAt (by simp)),
      show framingTransition τ ∘ faceMap τ x₀ =
        fun y => framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2) from funext hG,
      directionAngle_self]
  have h2 : Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀)
      (Manifold.extDeriv familyModel (transgressionData τ α)) q =
        _root_.extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × PolarSpace) ℝ
          (0 : Fin 1) ((innerSL ℝ (‖framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2)‖⁻¹ •
            framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2))).comp (familyConnection α x₀ y))) q := by
    rw [← (isSmoothFormOn_transgressionData hd).extDeriv_pullback hO hΦ hΦO ⟨hq, hu⟩]
    refine (congrFun (extDeriv_self (E := ℝ × PolarSpace) (fun y =>
      (show (ℝ × PolarSpace) [⋀^Fin 1]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel
        (faceMap τ x₀) (transgressionData τ α) y))) q).trans ?_
    refine Filter.EventuallyEq.extDeriv_eq (eventually_of_mem (hO.mem_nhds ⟨hq, hu⟩) fun y hy => ?_)
    refine (pullback_faceMap_transgressionData x₀ hy.1 (hΦ y hy)).trans ?_
    rw [hG]
  rw [angularData, Manifold.pullback_add, Manifold.pullback_smul, Pi.add_apply, Pi.smul_apply,
    h1, h2]
  rfl

/-- **The slices in polar coordinates** are the angular forms of the framings. -/
theorem angularForm_slice (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    {t : ℝ} (hτt : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ t p (EuclideanSpace.single i 1)) univ)
    (hα : ∀ x v, α (t, x) (0, v) = frameConnectionVector hτt x v)
    (x₀ : M) {q : PolarSpace} (hq : q.1 ∈ (extChartAt (𝓡 3) x₀).target) (hu : q.2.2 ≠ 0) :
    angularForm (fun q => framedDirection x₀ (τ t) (q.1, q.2.2)) (polarConnection hτt x₀) q =
      (angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2)) (familyConnection α x₀)
        (t, q)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ PolarSpace) := by
  set ι : PolarSpace →L[ℝ] ℝ × PolarSpace := ContinuousLinearMap.inr ℝ ℝ PolarSpace
  set c : ℝ × PolarSpace := (t, 0)
  have hadd : ∀ y : PolarSpace, ι y + c = (t, y) := fun y => by simp [ι, c]
  have hG1 : DifferentiableAt ℝ
      (fun y : ℝ × PolarSpace => framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2)) (t, q) := by
    have h := ((contMDiffAt_framingTransition hd _).comp (t, q)
      (contMDiffAt_faceMap hτ x₀ (q := (t, q)) hq)).mdifferentiableAt (by simp)
    rw [show framingTransition τ ∘ faceMap τ x₀ =
      fun y => framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2) from
        funext (framingTransition_faceMap x₀)] at h
    exact mdifferentiableAt_iff_differentiableAt.1 h
  have hC : DifferentiableAt ℝ (familyConnection α x₀) (t, q) := by
    have h1 : DifferentiableAt ℝ (fun z : ℝ × E₃ => (α (z.1, (extChartAt (𝓡 3) x₀).symm z.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ E₃).prod ((tangentCoordChange (𝓡 3) x₀
          ((extChartAt (𝓡 3) x₀).symm z.2) ((extChartAt (𝓡 3) x₀).symm z.2)).comp
            (ContinuousLinearMap.snd ℝ ℝ E₃)))) (t, q.1) :=
      ((hd.smooth_form x₀).contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds
        ⟨mem_univ _, hq⟩)).differentiableAt (by simp)
    have h2 := (DifferentiableAt.comp (f := fun y : ℝ × PolarSpace => (y.1, y.2.1)) (t, q) h1
      (differentiableAt_fst.prodMk (differentiableAt_fst.comp _ differentiableAt_snd))).clm_comp
        (differentiableAt_const (c := (ContinuousLinearMap.fst ℝ ℝ PolarSpace).prod
          ((ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃)).comp (ContinuousLinearMap.snd ℝ ℝ PolarSpace))))
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  -- translate the parameter to zero, then restrict along the linear inclusion
  have hshift : ∀ (F : ℝ × PolarSpace → E₃), DifferentiableAt ℝ F (t, q) →
      DifferentiableAt ℝ (fun y => F (y + c)) (ι q) := fun F hF =>
    DifferentiableAt.comp (g := F) (ι q) (by rwa [hadd]) (differentiableAt_id.add_const c)
  have hne : framedDirection x₀ (τ (ι q + c).1) ((ι q + c).2.1, (ι q + c).2.2.2) ≠ 0 := by
    rw [hadd]
    exact framedDirection_ne_zero _ x₀ hq hu
  have h := angularForm_comp_linear ι (q := q)
    (G := fun y => framedDirection x₀ (τ (y + c).1) ((y + c).2.1, (y + c).2.2.2))
    (α := fun y => familyConnection α x₀ (y + c)) (hshift _ hG1) hne
    (DifferentiableAt.comp (g := familyConnection α x₀) (ι q) (by rwa [hadd])
      (differentiableAt_id.add_const c))
  have hpc : ∀ y : PolarSpace,
      (familyConnection α x₀ (t, y)).comp ι = polarConnection hτt x₀ y := fun y =>
    ContinuousLinearMap.ext fun w => hα _ _
  simp only [hadd, hpc] at h
  rw [h, angularForm, angularForm]
  simp only [_root_.extDeriv]
  rw [fderiv_comp_add_right (f := fun y : ℝ × PolarSpace =>
      framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2)) (a := c),
    fderiv_comp_add_right (f := fun y : ℝ × PolarSpace =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × PolarSpace) ℝ (0 : Fin 1)
        ((innerSL ℝ (‖framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2)‖⁻¹ •
          framedDirection x₀ (τ y.1) (y.2.1, y.2.2.2))).comp (familyConnection α x₀ y))) (a := c),
    hadd]

/-- **The slice at zero in polar coordinates** is the angular form of the first framing. -/
theorem pullback_faceMap_zeroTime (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (hα : ∀ x v, α (0, x) (0, v) = frameConnectionVector hτ x v)
    (x₀ : M) {q : ℝ × PolarSpace} (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hu : q.2.2.2 ≠ 0) :
    Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel (faceMap τ x₀)
        (Manifold.pullback familyModel familyModel zeroTime (angularData τ α)) q =
      (angularForm (fun q => framedDirection x₀ (τ 0) (q.1, q.2.2))
        (polarConnection hτ x₀) q.2).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ ℝ PolarSpace) := by
  set π : ℝ × PolarSpace →L[ℝ] PolarSpace := ContinuousLinearMap.snd ℝ ℝ PolarSpace
  set ι : PolarSpace →L[ℝ] ℝ × PolarSpace := ContinuousLinearMap.inr ℝ ℝ PolarSpace
  have hq0 : (ι (π q)).2.1 ∈ (extChartAt (𝓡 3) x₀).target := hq
  have hu0 : (ι (π q)).2.2.2 ≠ 0 := hu
  have hZ : ContMDiff familyModel familyModel ∞ (zeroTime (M := M)) :=
    contMDiff_const.prodMk contMDiff_snd
  have hJ : MDifferentiableAt 𝓘(ℝ, ℝ × PolarSpace) 𝓘(ℝ, ℝ × PolarSpace) (ι.comp π) q :=
    (ι.comp π).differentiableAt.mdifferentiableAt
  rw [pullback_pullback_at ((hZ _).mdifferentiableAt (by simp))
    ((contMDiffAt_faceMap hτ x₀ hq).mdifferentiableAt (by simp)) (angularData τ α)]
  have hcomp : (fun y => zeroTime (faceMap τ x₀ y)) = fun y => faceMap τ x₀ ((ι.comp π) y) := rfl
  have hpp := pullback_pullback_at (g := fun y : ℝ × PolarSpace => (ι.comp π) y) (x := q)
    ((contMDiffAt_faceMap hτ x₀ hq0).mdifferentiableAt (by simp)) hJ (angularData τ α)
  rw [hcomp, ← hpp]
  have h1 := angularForm_slice hd hτ hτ (t := 0) hα x₀ (q := q.2) hq hu
  refine Eq.trans ?_ (congrArg (fun F : PolarSpace [⋀^Fin 2]→L[ℝ] ℝ =>
    F.compContinuousLinearMap π) h1.symm)
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  refine (congrArg (fun F : (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ => F fun i =>
    (mfderiv 𝓘(ℝ, ℝ × PolarSpace) 𝓘(ℝ, ℝ × PolarSpace)
      (fun y : ℝ × PolarSpace => (ι.comp π) y) q (v i) : ℝ × PolarSpace))
      (pullback_faceMap_angularData hd hτ x₀ hq0 hu0)).trans ?_
  refine congrArg (angularForm (fun q : ℝ × PolarSpace => framedDirection x₀ (τ q.1)
    (q.2.1, q.2.2.2)) (familyConnection α x₀) (ι (π q))) (funext fun i => ?_)
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : ℝ × PolarSpace →L[ℝ] ℝ × PolarSpace => L (v i)) (ι.comp π).fderiv

end Gauge.AxelrodSinger

end
