/-
Gauges given in the coordinates of a chart, and the forms of connections in them.
-/
import Canon.Lemmas.Gauge.ChartBridge.GaugedForm
import Canon.Lemmas.Gauge.Patching.GlobalLimit
import Canon.Gauge.MatrixBundle.FourManifold

/-!
# Convergence in the charts of the atlas

When the forms of connections in a local gauge `σ`, read in the coordinates of a smooth chart,
converge after changes of gauge `u n` of the coordinates, the forms of the connections in the
gauges `u n⋆ σ` converge in every chart of the atlas.

## Main results

* `Gauge.MatrixBundle.Connection.tendstoNear_gaugedForm_chart`: the convergence.
-/

open Set Filter
open scoped Manifold ContDiff Topology Ring Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle.Connection

open SmoothConvergence ChartBridge

universe w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- The form in a local gauge read in a chart of the atlas, from the form in the coordinates of a
smooth chart. -/
theorem gaugedForm_eq_sum_coordGaugedForm (A : P.Connection) {U : Set M} (hU : IsOpen U)
    {σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ} (hσ : P.IsLocalGauge U σ)
    {e : OpenPartialHomeomorph M (Space 4)} (he : IsSmoothChart e) (hUe : U ⊆ e.source) {c : M}
    {z : Space 4} (hz : z ∈ (extChartAt (𝓡 4) c).target)
    (hy : (extChartAt (𝓡 4) c).symm z ∈ U) :
    A.gaugedForm σ c z = ∑ p, ((EuclideanSpace.proj p).comp
      (_root_.fderiv ℝ (e ∘ (extChartAt (𝓡 4) c).symm) z)).smulRight
        (coordGaugedForm A σ e p (e ((extChartAt (𝓡 4) c).symm z))) := by
  set ψ := extChartAt (𝓡 4) c with hψ
  set y := ψ.symm z with hy'
  have hys : y ∈ e.source := hUe hy
  have hyc : y ∈ ψ.source := ψ.map_target hz
  have hwt : e y ∈ e.target := e.map_source hys
  have hew : e.symm (e y) = y := e.left_inv hys
  have hψy : ψ y = z := ψ.right_inv hz
  have hyc' : y ∈ (chartAt (Space 4) c).source := by rwa [← extChartAt_source (𝓡 4)]
  -- the two changes of coordinates are inverse to one another
  have hd1 : DifferentiableAt ℝ (e ∘ ψ.symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 (((he.contMDiffOn.contMDiffAt
      (e.open_source.mem_nhds hys)).mdifferentiableAt (by simp)).comp z
        (((contMDiffOn_extChartAt_symm c).contMDiffAt
          ((isOpen_extChartAt_target c).mem_nhds hz)).mdifferentiableAt (by simp : ∞ ≠ 0)))
  have hd2 : DifferentiableAt ℝ (fun w => ψ (e.symm w)) (e y) :=
    mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_extChartAt' (n := ∞)
      (by rwa [hew])).mdifferentiableAt (by simp)).comp (e y)
        ((he.contMDiffAt_symm hwt).mdifferentiableAt (by simp)))
  have hid : (fun w => ψ (e.symm w)) ∘ (e ∘ ψ.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [((continuousOn_extChartAt_symm c).isOpen_inter_preimage
      (isOpen_extChartAt_target c) e.open_source).mem_nhds ⟨hz, hys⟩] with w hw
    show ψ (e.symm (e (ψ.symm w))) = w
    rw [e.left_inv hw.2, ψ.right_inv hw.1]
  have hinvd : ∀ v, _root_.fderiv ℝ (fun w => ψ (e.symm w)) (e y)
      (_root_.fderiv ℝ (e ∘ ψ.symm) z v) = v := by
    intro v
    have h := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).congr_of_eventuallyEq hid.symm
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id z)) v
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit a ∧ a⁻¹ʳ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun a ha => ⟨Matrix.isUnit_of_mem_specialUnitary ha, by
      rw [Matrix.inverse_eq_star ha]; exact Matrix.star_mem_specialUnitary ha⟩
  have hp : ∀ p, coordGaugedForm A σ e p (e y) =
      A.gaugedForm σ c z (_root_.fderiv ℝ (fun w => ψ (e.symm w)) (e y) (basisVec p)) := by
    intro p
    rw [gaugedForm_extChartAt (fun a ha => (Matrix.mem_specialUnitaryGroup_iff.1 ha).1) he A hU hσ
      hG hwt (by rwa [hew]) (x := c) (by rwa [hew]) p, hew, hψy]
  ext1 v
  set D := _root_.fderiv ℝ (e ∘ ψ.symm) z v with hD
  conv_lhs => rw [← hinvd v, ← hD, ← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr D]
  simp [hp, map_sum, map_smul, EuclideanSpace.basisFun_repr, ← hD]

/-- **Convergence in the charts of the atlas.**  If the forms in the gauge `σ`, in the coordinates
of the chart `e`, converge after unitary changes of gauge `u n` of the coordinates, then the forms
in the gauges `u n⋆ σ` converge in the chart at `c`. -/
theorem tendstoNear_gaugedForm_chart {V : Set M} (hV : IsOpen V)
    {σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ} (hσ : P.IsLocalGauge V σ)
    {e : OpenPartialHomeomorph M (Space 4)} (he : IsSmoothChart e) (hVe : V ⊆ e.source)
    {B : Set (Space 4)} (hB : IsOpen B) {A : ℕ → P.Connection}
    {u : ℕ → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) B ∧
      ∀ z ∈ B, u n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {α : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ} {c y : M} (hyV : y ∈ V) (hyB : e y ∈ B)
    (hyc : y ∈ (extChartAt (𝓡 4) c).source)
    (hα : ∀ p, TendstoNear atTop (fun n => RadialGauge.transformed (u n)
      (coordGaugedForm (A n) σ e p) (basisVec p)) (α p) (e y)) :
    TendstoNear atTop (fun n => (A n).gaugedForm (fun i x => star (u n (e x)) * σ i x) c)
      (fun z => ∑ p, ((EuclideanSpace.proj p).comp
        (_root_.fderiv ℝ (e ∘ (extChartAt (𝓡 4) c).symm) z)).smulRight
          (α p (e ((extChartAt (𝓡 4) c).symm z))))
      (extChartAt (𝓡 4) c y) := by
  set ψ := extChartAt (𝓡 4) c with hψ
  set V' : Set M := V ∩ (e.source ∩ e ⁻¹' B) with hV'
  have hV'o : IsOpen V' := hV.inter (e.isOpen_inter_preimage hB)
  set O : Set (Space 4) := ψ.target ∩ ψ.symm ⁻¹' V' with hOdef
  have hO : IsOpen O := (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) hV'o
  have hzO : ψ y ∈ O := ⟨ψ.map_source hyc, by
    rw [mem_preimage, ψ.left_inv hyc]; exact ⟨hyV, hVe hyV, hyB⟩⟩
  have hφ : ContDiffOn ℝ ∞ (e ∘ ψ.symm) O :=
    contMDiffOn_iff_contDiffOn.1 (he.contMDiffOn.comp
      ((contMDiffOn_extChartAt_symm c).mono inter_subset_left) fun z hz => hz.2.2.1)
  have hey : (e ∘ ψ.symm) (ψ y) = e y := congrArg e (ψ.left_inv hyc)
  have h2 : TendstoNear (atTop : Filter ℕ) (fun _ => _root_.fderiv ℝ (e ∘ ψ.symm))
      (_root_.fderiv ℝ (e ∘ ψ.symm)) (ψ y) :=
    tendstoNear_const hO hzO (hφ.fderiv_of_isOpen hO (by simp))
  have h3 : ∀ p, TendstoNear atTop
      (fun n z => ((EuclideanSpace.proj p).comp (_root_.fderiv ℝ (e ∘ ψ.symm) z)).smulRight
        (RadialGauge.transformed (u n) (coordGaugedForm (A n) σ e p) (basisVec p)
          ((e ∘ ψ.symm) z)))
      (fun z => ((EuclideanSpace.proj p).comp (_root_.fderiv ℝ (e ∘ ψ.symm) z)).smulRight
        (α p ((e ∘ ψ.symm) z))) (ψ y) := fun p =>
    (h2.prodMk (TendstoNear.comp_right (f := fun n => RadialGauge.transformed (u n)
        (coordGaugedForm (A n) σ e p) (basisVec p)) (g := α p) hO hzO hφ
      (hey.symm ▸ hα p))).comp isOpen_univ
      (Φ := fun q : (Space 4 →L[ℝ] Space 4) × Matrix (Fin 2) (Fin 2) ℂ =>
        ((EuclideanSpace.proj p).comp q.1).smulRight q.2)
      (((contDiff_const.clm_comp contDiff_fst).smulRight contDiff_snd).contDiffOn)
      (mem_univ _)
  have h4 := ((h3 0).prodMk ((h3 1).prodMk ((h3 2).prodMk (h3 3)))).comp isOpen_univ
    (Φ := fun q : (Space 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        (Space 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) × (Space 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
          (Space 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) =>
      q.1 + (q.2.1 + (q.2.2.1 + q.2.2.2)))
    (by fun_prop) (mem_univ _)
  refine h4.congr (hO.mem_nhds hzO) ?_ fun z _ => by
    simp only [Function.comp_apply, Fin.sum_univ_four, add_assoc]
  filter_upwards [hu] with n hn z hz
  obtain ⟨hzt, hzV⟩ := hz
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, a ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun a ha => (Matrix.mem_specialUnitaryGroup_iff.1 ha).1
  have hvG : ∀ w ∈ B, star (u n w) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun w hw => Matrix.star_mem_specialUnitary (hn.2 w hw)
  rw [(A n).gaugedForm_eq_sum_coordGaugedForm hV'o (isLocalGauge_mul he hσ hn.1 hvG) he
    (fun w hw => hw.2.1) hzt hzV]
  have hw : ∀ p, coordGaugedForm (A n) (fun i x => star (u n (e x)) * σ i x) e p (e (ψ.symm z)) =
      RadialGauge.transformed (u n) (coordGaugedForm (A n) σ e p) (basisVec p) (e (ψ.symm z)) :=
    fun p => coordGaugedForm_mul hG he (A n) hV hσ hB hn.1 hvG (e.map_source hzV.2.1)
      (by rw [e.left_inv hzV.2.1]; exact hzV.1) hzV.2.2 p
  simp only [Function.comp_apply, Fin.sum_univ_four, hw, add_assoc, ← hψ]

end Gauge.MatrixBundle.Connection

end
