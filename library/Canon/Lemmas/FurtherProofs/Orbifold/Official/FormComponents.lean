/-
Components of one-forms in the charts of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Components

/-!
# Components of one-forms

The components of the one-forms on a bifold in each of its charts are components of the one-forms
over the orbifold, also at singular points.

## Main results

* `FurtherProofs.Orbifold.Official.isReadAt_toForm`: one-forms on a bifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isReadAt_read`: over a bifold with ends.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (formMap formMap_formMap)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- The changes of fibres and frames are invertible. -/
theorem isInvertible_formMap {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsUnit Q.det)
    (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : (formMap Q (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).IsInvertible := by
  refine .of_inverse (g := formMap Q⁻¹ (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
    (ContinuousLinearMap.ext fun a => ?_) (ContinuousLinearMap.ext fun a => ?_)
  · rw [ContinuousLinearMap.comp_apply, formMap_formMap, Matrix.mul_nonsing_inv _ hQ]
    simp
  · rw [ContinuousLinearMap.comp_apply, formMap_formMap, Matrix.nonsing_inv_mul _ hQ]
    simp

section Forms

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The components in the chart of a chosen point. -/
private theorem isReadAt_index {y : Over A}
    (hy : lift (X := Bifold A) (A.chart y.index y.coord) = y) :
    (quaternionBundle g ho hA hB).forms.IsReadAt
      (fun b : {b : FrameOneForm A // P.IsOneForm b} => toForm g hA b.1)
      (fun z => (A.chart y.index z : Bifold A)) (fun b => b.1 y.index) y.coord := by
  have hk : y ∈ (metricFrame g ho hA).cover.source ((metricFrame g ho hA).cover.index y) :=
    (metricFrame g ho hA).cover.mem_source_index y
  obtain ⟨W, L, hW, hyW, -, hL, h⟩ := exists_ofForm_index_eq g ho hA hB (P := P) hk
  obtain ⟨W', L', hW', hyW', -, hL', h'⟩ := exists_read_toForm g ho hA hB (P := P) hk
  have hm : Over.mk y.index y.coord = y := Over.mk_coord y
  have hφ : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (Over.mk y.index) y.coord :=
    (Over.contMDiffOn_mk y.index).contMDiffAt ((A.isOpen_domain _).mem_nhds y.coord_mem)
  refine ⟨Over.mk y.index, fun z => L (Over.mk y.index z), fun z => L' (Over.mk y.index z),
    ⟨Over.diffeomorph A y.index, y.coord_mem, fun _ _ => rfl⟩, hm.trans hy.symm,
    ((hL.contMDiffAt (hW.mem_nhds hyW)).comp_of_eq hφ hm).contDiffAt,
    ((hL'.contMDiffAt (hW'.mem_nhds hyW')).comp_of_eq hφ hm).contDiffAt, ?_⟩
  filter_upwards [(A.isOpen_domain _).mem_nhds y.coord_mem, hφ.continuousAt.preimage_mem_nhds
    ((hW.inter hW').mem_nhds (hm.symm ▸ ⟨hyW, hyW'⟩))] with z hz hzW
  rw [hy]
  refine ⟨proj_mk hz, fun b => ⟨?_, ?_⟩⟩
  · have h1 := h _ (isSmooth_toForm g ho hA hB b.2) _ hzW.1
    rw [Over.coord_mk hz, Over.index_mk, ofForm_toForm g hA b.2] at h1
    exact h1
  · have h1 := h' _ b.2 _ hzW.2
    rw [Over.coord_mk hz, Over.index_mk] at h1
    exact h1

omit [LindelofSpace M] [T2Space M] in
/-- Changes of charts are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_of_isLift {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (h : A.IsLift i j U ψ) {z : Coord n} (hz : z ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ z := by
  obtain ⟨e, hze, heU, -, rfl, he⟩ := exists_localInverse h hz
  exact ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, (h.2.2.2.1.mono heU).contMDiffOn,
    he.contMDiffOn⟩, hze, fun _ _ => rfl⟩

set_option maxSynthPendingDepth 3 in
/-- **The components of one-forms** in the charts of a bifold. -/
theorem isReadAt_toForm {i : A.Index} {z : Coord n} (hz : z ∈ A.domain i) :
    (quaternionBundle g ho hA hB).forms.IsReadAt
      (fun b : {b : FrameOneForm A // P.IsOneForm b} => toForm g hA b.1)
      (fun z => (A.chart i z : Bifold A)) (fun b => b.1 i) z := by
  obtain ⟨U, ψ, hψ, hzU, hψz, -⟩ := exists_toChosen hz
  obtain ⟨w, hw⟩ := exists_isFrameChange P hψ
  set y := chosen i z
  have hy : lift (X := Bifold A) (A.chart y.index y.coord) = y := by rw [chart_chosen]; rfl
  let V := EuclideanSpace ℝ (Fin 3)
  let M (z : Coord n) : (Fin n → End3) →L[ℝ] Fin n → End3 := .pi fun μ =>
    ContinuousLinearMap.compL ℝ V V V (star (w z)) ∘L
      (ContinuousLinearMap.compL ℝ V V V).flip (w z) ∘L ∑ ν, jacobian ψ z ν μ • .proj ν
  have hM (z : Coord n) (v : Fin n → End3) (μ : Fin n) :
      M z v μ = star (w z) * ((∑ ν, jacobian ψ z ν μ • v ν) * w z) := by
    simp only [M, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, sum_apply]
    rfl
  have h1 := isReadAt_index g ho hA hB hy
  rw [← hψz] at h1
  refine h1.comp (M := M) (isLocalDiffeomorphAt_of_isLift hψ hzU) ?_ ?_ ?_
  · have hj (ν μ : Fin n) : ContDiffOn ℝ ∞ (jacobian ψ · ν μ) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
        ((hψ.2.2.2.1.fderiv_of_isOpen hψ.1 (m := ∞) le_rfl).clm_apply contDiffOn_const)
    refine ContDiffOn.contDiffAt (contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun μ => ?_)
      (hψ.1.mem_nhds hzU)
    exact (((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hw.contDiffOn).clm_comp
      ((ContDiffOn.sum fun ν _ => (hj ν μ).smul contDiffOn_const).clm_comp hw.contDiffOn)).congr
        fun z _ => hM z v μ
  · have hinj : Function.Injective (M z) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h2 : star (w z) * w z = 1 := (hw.isRotation hzU).1
      have h3 : w z * star (w z) = 1 := ContinuousLinearMap.coe_injective <|
        (mul_eq_one_comm (a := (star (w z)).toLinearMap) (b := (w z).toLinearMap)).1
          (congrArg ContinuousLinearMap.toLinearMap h2)
      have h4 (μ : Fin n) : ∑ ν, jacobian ψ z ν μ • v ν = 0 := by
        have h5 := congrArg (fun a => w z * a * star (w z)) ((hM z v μ).symm.trans (congrFun hv μ))
        simpa only [← mul_assoc, h3, one_mul, mul_assoc (∑ ν, _) _ _, mul_one, Pi.zero_apply,
          mul_zero, zero_mul] using h5
      have h5 : IsUnit (jacobian ψ z).det := (ho _ _ _ _ hψ z hzU).ne'.isUnit
      funext ρ
      have h6 : ∑ μ, (jacobian ψ z)⁻¹ μ ρ • ∑ ν, jacobian ψ z ν μ • v ν = v ρ := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, mul_comm ((jacobian ψ z)⁻¹ _ ρ), ← Matrix.mul_apply,
          Matrix.mul_nonsing_inv _ h5, Matrix.one_apply, ite_smul, one_smul, zero_smul]
        simp
      exact h6.symm.trans (Finset.sum_eq_zero fun μ _ =>
        (congrArg ((jacobian ψ z)⁻¹ μ ρ • ·) (h4 μ)).trans (smul_zero _))
    exact ⟨(LinearEquiv.ofInjectiveEndo (M z).toLinearMap hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  · filter_upwards [hψ.1.mem_nhds hzU] with x hx
    refine ⟨hψ.2.2.2.2 x hx, fun b => funext fun μ => ?_⟩
    rw [hM, hw.mul_oneForm b.2 hx μ, ← mul_assoc, (hw.isRotation hx).1, one_mul]

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)

/-- **The components of one-forms** in the charts of a bifold with ends. -/
theorem BifoldEnds.Model.isReadAt_read {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    m.bundle.forms.IsReadAt (fun b : {b : FrameOneForm A // P.IsOneForm b} => m.read b)
      (fun z => (A.chart i z : Bifold A)) (fun b => b.1 i) z :=
  (isReadAt_toForm g ho hA m.isConnection hz).map (fun b => isSmooth_toForm g ho hA _ b.2)
    m.isBundleMap.isFibreMap_forms (isInvertible_formMap
      (m.isBundleMap.det_pos m.isIsometry.isPositive (mem_univ _)).ne'.isUnit _)

end FurtherProofs.Orbifold.Official
