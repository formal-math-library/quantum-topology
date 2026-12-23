/-
Anti-self-duality and energy densities of a limit of connections under isomorphisms of bundles.
-/
import Canon.Lemmas.Gauge.ChartBridge.DensityConvergence
import Canon.Lemmas.Gauge.ChartBridge.PullbackForm
import Canon.Lemmas.Gauge.Patching.LimitValues
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# Limits under isomorphisms of bundles

Isomorphisms of `P'` with `P` over an open set `V`, read in a member of the cover of `P'`, are the
inverses of local gauges of `P`, and smooth convergence of connections under them is convergence
of their forms in these gauges. So the limit of anti-self-dual connections is anti-self-dual on
`V`, and the energy densities converge to that of the limit uniformly near every point of `V`.

## Main results

* `Gauge.MatrixBundle.IsomorphismOn.isLocalGauge_inverse`: the local gauge of an isomorphism.
* `Gauge.ChartBridge.tendstoLocallyUniformlyOn_curvatureDensity_of_convergesSmoothly`: the
  densities converge.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Bundle Matrix.Norms.L2Operator Ring
open Gauge.CurvatureEstimates (Space)
open SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

universe w w'

namespace Gauge.MatrixBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] {G : Submonoid 𝔸} {P : MatrixBundle.{w} I M G} {P' : MatrixBundle.{w'} I M G}
  {V : Set M}

/-- In a member of the cover of the first bundle the inverses of an isomorphism are a local
gauge of the second. -/
theorem IsomorphismOn.isLocalGauge_inverse [I.Boundaryless] (Φ : IsomorphismOn P' P V)
    (hV : IsOpen V) (a : P'.ι) :
    P.IsLocalGauge (V ∩ P'.baseSet a) fun i y => (Φ.toFun i a y)⁻¹ʳ := by
  refine ⟨fun i y hy => ?_, fun i y hy => Φ.inverse_mem i a y ⟨⟨hy.2, hy.1.2⟩, hy.1.1⟩,
    fun i j y hy => ?_⟩
  · have hmem : y ∈ P.baseSet i ∩ P'.baseSet a ∩ V := ⟨⟨hy.2, hy.1.2⟩, hy.1.1⟩
    obtain ⟨u, hu⟩ := Φ.isUnit i a y hmem
    exact (ContDiffAt.comp_contMDiffAt (hu ▸ contDiffAt_ringInverse ℝ u)
      ((Φ.smoothOn i a).contMDiffAt ((((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)).inter
        hV).mem_nhds hmem))).contMDiffWithinAt
  · obtain ⟨u, hu⟩ := Φ.isUnit i a y ⟨⟨hy.2.1, hy.1.2⟩, hy.1.1⟩
    obtain ⟨u', hu'⟩ := Φ.isUnit j a y ⟨⟨hy.2.2, hy.1.2⟩, hy.1.1⟩
    have h := Φ.compatible i j a a y ⟨⟨hy.2, hy.1.2, hy.1.2⟩, hy.1.1⟩
    rw [P'.transition_self a y hy.1.2, mul_one] at h
    have h1 : P.transition i j y * Φ.toFun j a y = Φ.toFun i a y := by
      rw [h, ← mul_assoc, P.transition_mul i j i y ⟨hy.2, hy.2.1⟩,
        P.transition_self i y hy.2.1, one_mul]
    rw [← hu', ← hu, ← Units.eq_mul_inv_iff_mul_eq] at h1
    rw [← hu, ← hu', Ring.inverse_unit, Ring.inverse_unit, h1, ← mul_assoc, Units.inv_mul,
      one_mul]

omit [CompleteSpace 𝔸] in
/-- The limit form of the chart expression of a form is the form. -/
theorem limitForm_formInChartB (c : M) (η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸) {y : M}
    (hy : y ∈ (extChartAt I c).source) :
    limitForm I c (fun z => (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm
      (Manifold.formInChartB I c η z)) y = η y := by
  have hys : y ∈ (chartAt H c).source := by rwa [← extChartAt_source I]
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun k => by fin_cases k; rfl⟩
  rw [limitForm_apply]
  show Manifold.formInChartB I c η (extChartAt I c y)
    (fun _ => mfderiv I 𝓘(ℝ, E) (extChartAt I c) y w) = _
  erw [Manifold.formInChart_apply]
  have hl : (extChartAt I c).symm (extChartAt I c y) = y := (extChartAt I c).left_inv hy
  generalize (extChartAt I c).symm (extChartAt I c y) = y' at hl ⊢
  subst hl
  refine congrArg (η y') (funext fun k => ?_)
  fin_cases k
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hys]
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source y', hy⟩, mem_extChartAt_source y'⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source y'))

end Gauge.MatrixBundle

namespace Gauge.ChartBridge

open MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {N : ℕ} (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}
  {P' : MatrixBundle.{w'} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)} {V : Set M}
  {Φ : ℕ → IsomorphismOn P' P V} {A : ℕ → P.Connection} {A' : P'.Connection}

/-- Smooth convergence under isomorphisms, read in local gauges and one chart. -/
theorem tendstoNear_gaugedForm_inverse (hV : IsOpen V)
    (h : IsomorphismOn.ConvergesSmoothly Φ A A') (a : P'.ι) (c : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 4) c).source) (hyV : y ∈ V ∩ P'.baseSet a) :
    TendstoNear atTop
      (fun n => (A n).gaugedForm (fun i y => ((Φ n).toFun i a y)⁻¹ʳ) c)
      (fun z => (ContinuousAlternatingMap.ofSubsingleton ℝ (Space 4) _ (0 : Fin 1)).symm
        (Manifold.formInChartB (𝓡 4) c (A'.form a) z)) (extChartAt (𝓡 4) c y) := by
  have hG : ∀ s ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
      IsUnit s ∧ s⁻¹ʳ ∈ Matrix.specialUnitaryGroup (Fin N) ℂ :=
    fun s hs => ⟨Matrix.isUnit_of_mem_specialUnitary hs, by
      rw [Matrix.inverse_eq_star hs]; exact Matrix.star_mem_specialUnitary hs⟩
  obtain ⟨i, hi⟩ := P.exists_mem y
  have hz : extChartAt (𝓡 4) c y ∈ (extChartAt (𝓡 4) c).target :=
    (extChartAt (𝓡 4) c).map_source hy
  have hl : (extChartAt (𝓡 4) c).symm (extChartAt (𝓡 4) c y) = y :=
    (extChartAt (𝓡 4) c).left_inv hy
  set O := (extChartAt (𝓡 4) c).target ∩
    (extChartAt (𝓡 4) c).symm ⁻¹' (V ∩ P'.baseSet a ∩ P.baseSet i)
  have hO : IsOpen O := (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) ((hV.inter (P'.isOpen_baseSet a)).inter (P.isOpen_baseSet i))
  let ev := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space 4)
    (F := Matrix (Fin N) (Fin N) ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv
  have : FiniteDimensional ℝ (Space 4 [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :=
    ev.symm.toLinearEquiv.finiteDimensional
  have key := (tendstoNear_formInChartB_pullbackForm hV h i a c hz
    (by rw [hl]; exact ⟨⟨hi, hyV.2⟩, hyV.1⟩)).comp isOpen_univ (Φ := ev)
    ev.contDiff.contDiffOn (mem_univ _)
  refine key.congr (hO.mem_nhds ⟨hz, by rw [mem_preimage, hl]; exact ⟨hyV, hi⟩⟩)
    (Eventually.of_forall fun n w hw => ?_) fun w hw => rfl
  refine (ofSubsingleton_symm_formInChartB_pullbackForm hG (Φ n) (A n)
    (hV.inter (P'.isOpen_baseSet a)) ((Φ n).isLocalGauge_inverse hV a) (fun y hy => ?_)
    hw.1 hw.2).symm
  obtain ⟨u, hu⟩ := (Φ n).isUnit i a y ⟨⟨hy.2, hy.1.2⟩, hy.1.1⟩
  show (Φ n).toFun i a y = ((Φ n).toFun i a y)⁻¹ʳ⁻¹ʳ
  rw [← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- **The energy densities converge** to that of the limit, uniformly near every point. -/
theorem tendstoLocallyUniformlyOn_curvatureDensity_of_convergesSmoothly (hV : IsOpen V)
    (h : IsomorphismOn.ConvergesSmoothly Φ A A') :
    TendstoLocallyUniformlyOn (fun n => (A n).curvatureDensity g) (A'.curvatureDensity g) atTop
      V := by
  intro s hs x hx
  obtain ⟨a, ha⟩ := P'.exists_mem x
  set U := V ∩ P'.baseSet a ∩ (extChartAt (𝓡 4) x).source
  have hU : IsOpen U :=
    (hV.inter (P'.isOpen_baseSet a)).inter (isOpen_extChartAt_source x)
  have hσ : ∀ n, P.IsLocalGauge U fun i y => ((Φ n).toFun i a y)⁻¹ʳ := fun n =>
    ((Φ n).isLocalGauge_inverse hV a).mono inter_subset_left
  have hxU : x ∈ U := ⟨⟨hx, ha⟩, mem_extChartAt_source x⟩
  have key := (tendstoLocallyUniformlyOn_curvatureDensity (g := g) hU inter_subset_right
    (Eventually.of_forall hσ)
    (fun y hy => tendstoNear_gaugedForm_inverse hV h a x hy.2 hy.1)).congr_right
      (g := A'.curvatureDensity g) fun y hy => by
    show _ = A'.curvatureDensity g y
    rw [curvatureDensity_eq_formDensity g A' hy.1.2]
    exact congrArg (formDensity g y) (congrArg₂ (· + ·)
      (Manifold.extDeriv_congr_of_eqOn hU
        (fun y hy => limitForm_formInChartB x (A'.form a) hy.2) hy)
      (Manifold.wedgeOne_congr _ (limitForm_formInChartB x (A'.form a) hy.2)
        (limitForm_formInChartB x (A'.form a) hy.2)))
  obtain ⟨t, ht, hts⟩ := key s hs x hxU
  exact ⟨t, nhdsWithin_le_nhds (hU.nhdsWithin_eq hxU ▸ ht), hts⟩

end Gauge.ChartBridge

end
