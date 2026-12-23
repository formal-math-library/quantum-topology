/-
The pull-back of a connection under an isomorphism of bundles, in the coordinates of a smooth chart.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Lemmas.Gauge.ChartBridge.Chart
import Canon.Lemmas.Gauge.Patching.LimitForms

/-!
# Pulled back connections in the coordinates of a chart

In the coordinates of a smooth chart the pull-back of a connection `a` under an isomorphism with
local map `h` is `h⁻¹ a h + h⁻¹ dh`, and smooth convergence of pull-backs, asked in the charts of
the atlas, is convergence with all derivatives of these forms near every point.

## Main results

* `Gauge.ChartBridge.coordForm_eq_formInChartB`: coordinates in terms of a chart of the atlas.
* `Gauge.ChartBridge.coordForm_pullbackForm`: the pull-back in coordinates.
* `Gauge.ChartBridge.tendstoNear_formInChartB_pullbackForm`,
  `Gauge.ChartBridge.tendstoNear_coordForm_pullbackForm`: convergence in coordinates.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Bundle Ring
open Gauge.CurvatureEstimates (Space basisVec pd)
open SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.ChartBridge

universe w w'

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] {e : OpenPartialHomeomorph M (Space n)}

/-- The coordinates of a one-form in a smooth chart, from those in a chart of the atlas. -/
theorem coordForm_eq_formInChartB (he : IsSmoothChart e) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] V) {x : M} {z : Space n}
    (hz : z ∈ e.target) (hx : e.symm z ∈ (extChartAt (𝓡 n) x).source) (p : Fin n) :
    coordForm e η p z = Manifold.formInChartB (𝓡 n) x η (extChartAt (𝓡 n) x (e.symm z))
      (fun _ => pd p (extChartAt (𝓡 n) x ∘ e.symm) z) := by
  have hxs : e.symm z ∈ (chartAt (Space n) x).source := by rwa [← extChartAt_source (𝓡 n)]
  have hψ : pd p (extChartAt (𝓡 n) x ∘ e.symm) z =
      tangentCoordChange (𝓡 n) (e.symm z) x (e.symm z) (frame e p z) := by
    rw [pd, ← mfderiv_eq_fderiv, mfderiv_comp z
      ((contMDiffAt_extChartAt' (n := ∞) hxs).mdifferentiableAt (by simp))
      ((he.contMDiffAt_symm hz).mdifferentiableAt (by simp)),
      Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxs]
    rfl
  have hl : (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x (e.symm z)) = e.symm z :=
    (extChartAt (𝓡 n) x).left_inv hx
  have key : tangentCoordChange (𝓡 n) x (e.symm z) (e.symm z)
      (pd p (extChartAt (𝓡 n) x ∘ e.symm) z) = frame e p z := by
    have h : ∀ v : Space n, tangentCoordChange (𝓡 n) x (e.symm z) (e.symm z)
        (tangentCoordChange (𝓡 n) (e.symm z) x (e.symm z) v) = v := fun v => by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩,
        tangentCoordChange_self (mem_extChartAt_source _)]
    rw [hψ]
    exact h _
  rw [Manifold.formInChart_apply]
  generalize (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x (e.symm z)) = y at hl ⊢
  subst hl
  refine congrArg (η (e.symm z)) ?_
  funext k
  fin_cases k
  exact key.symm

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 n) M G} {P' : MatrixBundle.{w'} (𝓡 n) M G} {U : Set M}

/-- The pull-back of a connection in coordinates is `h⁻¹ a h + h⁻¹ dh`. -/
theorem coordForm_pullbackForm (he : IsSmoothChart e) (hU : IsOpen U)
    (Φ : MatrixBundle.IsomorphismOn P' P U) (A : P.Connection) (i : P.ι) (a : P'.ι) (p : Fin n)
    {z : Space n} (hz : z ∈ e.target) (hy : e.symm z ∈ P.baseSet i ∩ P'.baseSet a ∩ U) :
    coordForm e (Φ.pullbackForm A i a) p z =
      (Φ.toFun i a (e.symm z))⁻¹ʳ * (coordForm e (A.form i) p z * Φ.toFun i a (e.symm z)) +
        (Φ.toFun i a (e.symm z))⁻¹ʳ * pd p (fun w => Φ.toFun i a (e.symm w)) z := by
  have hh : MDifferentiableAt (𝓡 n) 𝓘(ℝ, 𝔸) (Φ.toFun i a) (e.symm z) :=
    ((Φ.smoothOn i a).contMDiffAt ((((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)).inter
      hU).mem_nhds hy)).mdifferentiableAt (by simp)
  have hd := hh.hasMFDerivAt.comp z
    ((he.contMDiffAt_symm hz).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [pd, ← mfderiv_eq_fderiv,
    show (fun w => Φ.toFun i a (e.symm w)) = Φ.toFun i a ∘ e.symm from rfl, hd.mfderiv]
  rfl

/-- The pull-back read in a chart of the atlas is smooth. -/
theorem contDiffOn_formInChartB_pullbackForm [CompleteSpace 𝔸] (hU : IsOpen U)
    (Φ : MatrixBundle.IsomorphismOn P' P U) (A : P.Connection) (i : P.ι) (a : P'.ι) (x : M) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 n) x (Φ.pullbackForm A i a))
      (P.chartDomain i x ∩ P'.chartDomain a x ∩ (extChartAt (𝓡 n) x).symm ⁻¹' U) := by
  set h := fun w => Φ.toFun i a ((extChartAt (𝓡 n) x).symm w)
  set O := P.baseSet i ∩ P'.baseSet a ∩ U
  have hO : IsOpen O := ((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)).inter hU
  set D := (extChartAt (𝓡 n) x).target ∩ (extChartAt (𝓡 n) x).symm ⁻¹' O
  have hD : IsOpen D := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hO
  have hh : ContDiffOn ℝ ∞ h D := fun w hw =>
    (MatrixBundle.Connection.differentiableAt_comp_symm hO (Φ.smoothOn i a) hw.1
      hw.2).contDiffWithinAt
  have hA : ContDiffOn ℝ ∞ (A.chartForm i x) D :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space n) (F := 𝔸)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((A.smoothOn i x).mono fun w hw => ⟨hw.1, hw.2.1.1⟩)
  have hinv : ContDiffOn ℝ ∞ (fun w => (h w)⁻¹ʳ) D := fun w hw => by
    obtain ⟨u, hu⟩ := Φ.isUnit i a _ hw.2
    have hr : ContDiffAt ℝ ∞ Ring.inverse (h w) := by
      show ContDiffAt ℝ ∞ Ring.inverse (Φ.toFun i a _)
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hr.comp_contDiffWithinAt w (hh w hw)
  have hL : ContDiffOn ℝ ∞ (fun w => (ContinuousLinearMap.mul ℝ 𝔸 (h w)⁻¹ʳ).comp
      (((ContinuousLinearMap.mul ℝ 𝔸).flip (h w)).comp (A.chartForm i x w)) +
        (ContinuousLinearMap.mul ℝ 𝔸 (h w)⁻¹ʳ).comp (fderiv ℝ h w)) D :=
    (((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp_contDiffOn hinv).clm_comp
      (((ContinuousLinearMap.mul ℝ 𝔸).flip.contDiff.comp_contDiffOn hh).clm_comp hA)).add
        (((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp_contDiffOn hinv).clm_comp
          (hh.fderiv_of_isOpen hD (by simp)))
  refine ((((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space n) (F := 𝔸)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff).comp_contDiffOn hL).congr fun w hw => ?_).mono
      fun w hw => ⟨hw.1.1.1, ⟨hw.1.1.2, hw.1.2.2⟩, hw.2⟩
  apply (ContinuousAlternatingMap.ofSubsingleton ℝ (Space n) 𝔸 (0 : Fin 1)).symm.injective
  ext v
  have hd := MatrixBundle.Connection.fderiv_comp_extChartAt_symm (f := Φ.toFun i a) hw.1
    (((Φ.smoothOn i a).contMDiffAt (hO.mem_nhds hw.2)).mdifferentiableAt (by simp)) v
  show Manifold.formInChartB (𝓡 n) x (Φ.pullbackForm A i a) w (fun _ => v) = _
  rw [Manifold.formInChart_apply]
  simp only [Function.comp_apply, ContinuousAlternatingMap.ofSubsingletonLIE,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  show _ = (h w)⁻¹ʳ * (A.chartForm i x w v * h w) + (h w)⁻¹ʳ * fderiv ℝ h w v
  rw [MatrixBundle.Connection.chartForm_apply]
  erw [hd]
  set v' : TangentSpace (𝓡 n) ((extChartAt (𝓡 n) x).symm w) :=
    tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm w) ((extChartAt (𝓡 n) x).symm w) v
  rw [show ![v'] = fun _ : Fin 1 => v' from funext fun k => by fin_cases k; rfl]
  rfl

/-- Where pull-backs converge smoothly, their expressions in a chart of the atlas converge with all
derivatives near every point. -/
theorem tendstoNear_formInChartB_pullbackForm [CompleteSpace 𝔸] (hU : IsOpen U)
    {Φ : ℕ → MatrixBundle.IsomorphismOn P' P U} {A : ℕ → P.Connection} {A' : P'.Connection}
    (hconv : MatrixBundle.IsomorphismOn.ConvergesSmoothly Φ A A') (i : P.ι) (a : P'.ι) (x : M)
    {z : Space n} (hz : z ∈ (extChartAt (𝓡 n) x).target)
    (hy : (extChartAt (𝓡 n) x).symm z ∈ P.baseSet i ∩ P'.baseSet a ∩ U) :
    TendstoNear atTop (fun k => Manifold.formInChartB (𝓡 n) x ((Φ k).pullbackForm (A k) i a))
      (Manifold.formInChartB (𝓡 n) x (A'.form a)) z := by
  set D := P.chartDomain i x ∩ P'.chartDomain a x ∩ (extChartAt (𝓡 n) x).symm ⁻¹' U
  have hD : IsOpen D := by
    have := (continuousOn_extChartAt_symm (I := 𝓡 n) x).isOpen_inter_preimage
      (isOpen_extChartAt_target x)
      (((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)).inter hU)
    convert! this using 1
    exact Set.ext fun w => ⟨fun hw => ⟨hw.1.1.1, ⟨hw.1.1.2, hw.1.2.2⟩, hw.2⟩,
      fun hw => ⟨⟨⟨hw.1, hw.2.1.1⟩, hw.1, hw.2.1.2⟩, hw.2.2⟩⟩
  have hzD : z ∈ D := ⟨⟨⟨hz, hy.1.1⟩, hz, hy.1.2⟩, hy.2⟩
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hzD)
  have hsub : Metric.ball z r ⊆ D := Metric.ball_subset_closedBall.trans hrD
  refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    Eventually.of_forall fun k =>
      (contDiffOn_formInChartB_pullbackForm hU (Φ k) (A k) i a x).mono hsub,
    ((A'.smoothOn a x).mono fun w hw => (hsub hw).1.2), fun m j _ ε hε => ?_⟩
  have h := Metric.tendstoUniformlyOn_iff.1
    (hconv i a x j _ (isCompact_closedBall z r) hrD) ε hε
  filter_upwards [h] with k hk w hw
  have := hk w (Metric.ball_subset_closedBall hw)
  rw [Pi.zero_apply, dist_zero_left, iteratedFDerivWithin_of_isOpen j hD (hsub hw)] at this
  exact this

/-- **Smooth convergence in coordinates.**  Where pull-backs converge smoothly, their coordinate
forms converge with all derivatives near every point. -/
theorem tendstoNear_coordForm_pullbackForm [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
    (he : IsSmoothChart e) (hU : IsOpen U) {Φ : ℕ → MatrixBundle.IsomorphismOn P' P U}
    {A : ℕ → P.Connection} {A' : P'.Connection}
    (hconv : MatrixBundle.IsomorphismOn.ConvergesSmoothly Φ A A') (i : P.ι) (a : P'.ι) (p : Fin n)
    {z : Space n} (hz : z ∈ e.target) (hy : e.symm z ∈ P.baseSet i ∩ P'.baseSet a ∩ U) :
    TendstoNear atTop (fun k => coordForm e ((Φ k).pullbackForm (A k) i a) p)
      (coordForm e (A'.form a) p) z := by
  set y := e.symm z
  set ψ : Space n → Space n := extChartAt (𝓡 n) y ∘ e.symm
  have hF : TendstoNear atTop (fun k => Manifold.formInChartB (𝓡 n) y ((Φ k).pullbackForm (A k) i a))
      (Manifold.formInChartB (𝓡 n) y (A'.form a)) (ψ z) := by
    refine tendstoNear_formInChartB_pullbackForm hU hconv i a y
      (mem_extChartAt_target y) ?_
    rw [show ψ z = extChartAt (𝓡 n) y y from rfl, extChartAt_to_inv]
    exact hy
  -- the change of chart
  set O := e.target ∩ e.symm ⁻¹' (extChartAt (𝓡 n) y).source
  have hO : IsOpen O := e.symm.isOpen_inter_preimage (isOpen_extChartAt_source y)
  have hzO : z ∈ O := ⟨hz, mem_extChartAt_source y⟩
  have hψ : ContDiffOn ℝ ∞ ψ O := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := y)).comp
      (he.contMDiffOn_symm.mono inter_subset_left) fun w hw => ?_)
    rw [← extChartAt_source (𝓡 n)]
    exact hw.2
  let ev := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space n) (F := 𝔸)
    (0 : Fin 1)).symm.toContinuousLinearEquiv
  have : FiniteDimensional ℝ (Space n [⋀^Fin 1]→L[ℝ] 𝔸) :=
    ev.symm.toLinearEquiv.finiteDimensional
  have key := ((hF.comp_right (φ := ψ) hO hzO hψ).prodMk
    (tendstoNear_const (l := atTop) (g := fun w => pd p ψ w) hO hzO
      ((hψ.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const))).comp isOpen_univ
    (Φ := fun q : (Space n [⋀^Fin 1]→L[ℝ] 𝔸) × Space n => ev q.1 q.2)
    ((ev.contDiff.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn (mem_univ _)
  refine key.congr (hO.mem_nhds hzO) (Eventually.of_forall fun k w hw => ?_) fun w hw => ?_
  · exact coordForm_eq_formInChartB he _ hw.1 hw.2 p
  · exact coordForm_eq_formInChartB he _ hw.1 hw.2 p

end Gauge.ChartBridge

end
