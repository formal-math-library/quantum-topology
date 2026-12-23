/-
Components of fields on the interior in charts.
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Components of the fields in charts

The components of a connection and of an adjoint one-form on the interior of a four-manifold with
boundary are continuous where `y > 0`; those in two charts and two trivialisations differ by the
Jacobian of the change of coordinates and by the transition function and its derivative.
-/

open Set Filter
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The value of a one-form on the interior at a point depends only on the underlying point. -/
theorem apply_congr_point (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸)
    {x y : interiorOpens W} (h : (x : W) = y) (v : EuclideanSpace ℝ (Fin 4)) :
    η x ![v] = η y ![v] := by
  obtain rfl := Subtype.ext h
  rfl

/-- A smooth one-form on the interior has smooth components where `y > 0`. -/
theorem contDiffAt_component {η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3)
    (hη : ∀ x : interiorOpens W, (x : W) = param φ z →
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x η) (range (𝓡∂ 4))
        (extChartAt (𝓡∂ 4) x x)) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun w => component φ η w μ) z := by
  classical
  let x : interiorOpens W := ⟨param φ z, (param_mem_interior_iff hφ hz).2 hpos⟩
  let q : Coord → interiorOpens W :=
    fun w => if h : param φ w ∈ interiorOpens W then ⟨param φ w, h⟩ else x
  have hU : domain φ ∩ {w | 0 < w 3} ∈ 𝓝 z :=
    (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩
  have hmem : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, param φ w ∈ interiorOpens W :=
    fun w hw => (param_mem_interior_iff hφ hw.1).2 hw.2
  have hval : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, (q w : W) = param φ w := fun w hw => by
    simp only [q, dif_pos (hmem w hw)]
  have hqs : ∀ w ∈ domain φ ∩ {w | 0 < w 3}, ContMDiffAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ q w := by
    intro w hw
    refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have hwn := (isOpen_domain_inter_pos φ).mem_nhds hw
    refine (((contMDiffOn_param hφ) w hw.1).contMDiffAt
      (mem_of_superset hwn inter_subset_left)).congr_of_eventuallyEq ?_
    filter_upwards [hwn] with v hv using hval v hv
  let Q : Coord → Coord [⋀^Fin 1]→L[ℝ] 𝔸 := Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q η
  have hc : ContDiffAt ℝ ∞ Q z := by
    have h := Manifold.contDiffWithinAt_formInChart_pullback
      (mem_of_superset hU hqs : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ q w)
      (hη (q z) (hval z ⟨hz, hpos⟩))
    rw [Manifold.formInChart_modelSpace] at h
    simp only [id_eq, modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe] at h
    exact h
  have hd : ∀ w ∈ domain φ ∩ {w | 0 < w 3},
      component φ η w μ =
        (Manifold.pullback 𝓘(ℝ, Coord) (𝓡∂ 4) q η w : Coord [⋀^Fin 1]→L[ℝ] 𝔸)
          ![(Pi.single μ 1 : Coord)] := by
    intro w hw
    have hwn : domain φ ∈ 𝓝 w :=
      mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds hw) inter_subset_left
    have hder : mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) q w =
        mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) w := by
      rw [mfderivWithin_of_mem_nhds hwn]
      have h1 := mfderiv_comp w ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        ((hqs w hw).mdifferentiableAt (by simp))
      have h2 : mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) (Subtype.val ∘ q) w =
          mfderiv 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) w := by
        refine Filter.EventuallyEq.mfderiv_eq ?_
        filter_upwards [(isOpen_domain_inter_pos φ).mem_nhds hw] with v hv using hval v hv
      rw [h2, Manifold.mfderiv_opens_subtype_val] at h1
      exact h1.symm.trans (ContinuousLinearMap.id_comp _)
    rw [component, dif_pos (hmem w hw)]
    refine (apply_congr_point η (y := q w) (hval w hw).symm _).trans ?_
    refine ((Manifold.pullback_apply q η w _).trans ?_).symm
    rw [hder]
    refine congrArg (η (q w)) (funext fun k => ?_)
    fin_cases k
    rfl
  have hev : (fun w => component φ η w μ) =ᶠ[𝓝 z]
      fun w => (ContinuousAlternatingMap.apply ℝ Coord 𝔸 ![(Pi.single μ 1 : Coord)])
        (Q w) :=
    eventuallyEq_of_mem hU hd
  exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp z hc).congr_of_eventuallyEq hev

/-- A smooth one-form on the interior has continuous components where `y > 0`. -/
theorem continuousAt_component {η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3)
    (hη : ∀ x : interiorOpens W, (x : W) = param φ z →
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x η) (range (𝓡∂ 4))
        (extChartAt (𝓡∂ 4) x x)) (μ : Fin 4) :
    ContinuousAt (fun w => component φ η w μ) z :=
  (contDiffAt_component hφ hz hpos hη μ).continuousAt

/-- The components of a one-form in two charts differ by the Jacobian. -/
theorem component_eq_sum (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) (hzψ : param φ z ∈ ψ.source) (μ : Fin 4) :
    component φ η z μ = ∑ ν, fderivWithin ℝ (coords ψ ∘ param φ)
        (domain φ ∩ param φ ⁻¹' ψ.source) z (Pi.single μ 1) ν •
      component ψ η (coords ψ (param φ z)) ν := by
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hz).2 hpos
  have hm' : param ψ (coords ψ (param φ z)) ∈ interiorOpens W := by rwa [param_coords hzψ]
  simp only [component, dif_pos hm, dif_pos hm']
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] 𝔸 :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) 𝔸 (0 : Fin 1)).symm
      (η ⟨param φ z, hm⟩)
  have hL : ∀ v : EuclideanSpace ℝ (Fin 4), η ⟨param φ z, hm⟩ ![v] = L v := fun v =>
    congrArg (η ⟨param φ z, hm⟩) (funext fun k => by fin_cases k; rfl)
  refine (hL _).trans ((congrArg L (frame_eq_sum hφ hψ hz hzψ μ)).trans ((map_sum L _ _).trans ?_))
  exact Finset.sum_congr rfl fun ν _ => (map_smul L _ _).trans <| congrArg _
    ((hL _).symm.trans (apply_congr_point η (y := ⟨param ψ (coords ψ (param φ z)), hm'⟩)
      (param_coords hzψ).symm _))

variable {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The forms of a bundle on the interior are smooth at each point of their member of the cover. -/
theorem contDiffWithinAt_formInChartB
    {η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸} {i : P.ι}
    (hη : ∀ x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x₀ η)
      ((interiorBundle P).chartDomain i x₀))
    {x : interiorOpens W} (hx : (x : W) ∈ P.baseSet i) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x η) (range (𝓡∂ 4))
      (extChartAt (𝓡∂ 4) x x) := by
  have hx' : (extChartAt (𝓡∂ 4) x).symm (extChartAt (𝓡∂ 4) x x) ∈
      (interiorBundle P).baseSet i := by
    rw [extChartAt_to_inv]
    exact hx
  refine (hη x _ ⟨mem_extChartAt_target x, hx'⟩).mono_of_mem_nhdsWithin ?_
  refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
  exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
    (((interiorBundle P).isOpen_baseSet i).mem_nhds hx'))

/-- The components of the fields in a chart inside a member of the cover are continuous where
`y > 0`. -/
theorem continuousAt_connectionIn_higgsIn (F : Fields P)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} (hi : φ.source ⊆ P.baseSet i)
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) (μ : Fin 4) :
    ContinuousAt (fun w => F.connectionIn φ i w μ) z ∧
      ContinuousAt (fun w => F.higgsIn φ i w μ) z :=
  ⟨continuousAt_component hφ hz hpos (fun _ hx => contDiffWithinAt_formInChartB
      (F.connection.smoothOn i) (hx ▸ hi (param_mem_source hz))) μ,
    continuousAt_component hφ hz hpos (fun _ hx => contDiffWithinAt_formInChartB
      (F.higgs.2.1 i) (hx ▸ hi (param_mem_source hz))) μ⟩

/-- The components of the fields in a chart inside a member of the cover are smooth where
`y > 0`. -/
theorem contDiffAt_connectionIn_higgsIn (F : Fields P)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} (hi : φ.source ⊆ P.baseSet i)
    {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun w => F.connectionIn φ i w μ) z ∧
      ContDiffAt ℝ ∞ (fun w => F.higgsIn φ i w μ) z :=
  ⟨contDiffAt_component hφ hz hpos (fun _ hx => contDiffWithinAt_formInChartB
      (F.connection.smoothOn i) (hx ▸ hi (param_mem_source hz))) μ,
    contDiffAt_component hφ hz hpos (fun _ hx => contDiffWithinAt_formInChartB
      (F.higgs.2.1 i) (hx ▸ hi (param_mem_source hz))) μ⟩

/-- The transition functions read in a chart are smooth up to the boundary. -/
theorem contDiffOn_transition_param (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (i j : P.ι) :
    ContDiffOn ℝ ∞ (fun w => P.transition i j (param φ w))
      (domain φ ∩ param φ ⁻¹' (P.baseSet i ∩ P.baseSet j)) :=
  contMDiffOn_iff_contDiffOn.1 <| (P.contMDiffOn_transition i j).comp
    ((contMDiffOn_param hφ).mono inter_subset_left) fun _ hw => hw.2

/-- The connection in two trivialisations. -/
theorem connectionIn_change (F : Fields P) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {i j : P.ι} {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3)
    (hi : param φ z ∈ P.baseSet i) (hj : param φ z ∈ P.baseSet j) (μ : Fin 4) :
    F.connectionIn φ i z μ =
      P.transition i j (param φ z) * F.connectionIn φ j z μ * P.transition j i (param φ z) +
        P.transition i j (param φ z) * fderivWithin ℝ (fun w => P.transition j i (param φ w))
          (domain φ ∩ param φ ⁻¹' (P.baseSet j ∩ P.baseSet i)) z (Pi.single μ 1) := by
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hz).2 hpos
  have hdn : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩) inter_subset_left
  have hpc : ContMDiffAt 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ (param φ) z :=
    ((contMDiffOn_param hφ) z hz).contMDiffAt hdn
  have hgo : IsOpen (P.baseSet j ∩ P.baseSet i) :=
    (P.isOpen_baseSet j).inter (P.isOpen_baseSet i)
  have hg : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, 𝔸) ∞ (P.transition j i) (param φ z) :=
    ((P.contMDiffOn_transition j i) _ ⟨hj, hi⟩).contMDiffAt (hgo.mem_nhds ⟨hj, hi⟩)
  rw [Fields.connectionIn, Fields.connectionIn, component, dif_pos hm, component, dif_pos hm]
  refine (F.connection.compatible j i ⟨param φ z, hm⟩ ⟨hj, hi⟩ _).trans ?_
  refine congrArg₂ (· + ·) rfl (congrArg (P.transition i j (param φ z) * ·) ?_)
  have h1 : mfderiv (𝓡∂ 4) 𝓘(ℝ, 𝔸) ((interiorBundle P).transition j i) ⟨param φ z, hm⟩ =
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, 𝔸) (P.transition j i) (param φ z)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) := by
    rw [← Manifold.mfderiv_opens_subtype_val (interiorOpens W) ⟨param φ z, hm⟩]
    exact mfderiv_comp (⟨param φ z, hm⟩ : interiorOpens W) (hg.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hmem : domain φ ∩ param φ ⁻¹' (P.baseSet j ∩ P.baseSet i) ∈ 𝓝 z :=
    inter_mem hdn (hpc.continuousAt.preimage_mem_nhds (hgo.mem_nhds ⟨hj, hi⟩))
  have h2 := mfderiv_comp z (hg.mdifferentiableAt (by simp)) (hpc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, ← fderivWithin_of_mem_nhds hmem, ← mfderivWithin_of_mem_nhds hdn] at h2
  have h3 := congrArg (fun f : Coord →L[ℝ] 𝔸 => f (Pi.single μ 1)) h2
  rw [h1]
  exact h3.symm

/-- The one-form in two trivialisations. -/
theorem higgsIn_change (F : Fields P) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {i j : P.ι} {z : Coord} (hz : z ∈ domain φ) (hpos : 0 < z 3)
    (hi : param φ z ∈ P.baseSet i) (hj : param φ z ∈ P.baseSet j) (μ : Fin 4) :
    F.higgsIn φ i z μ =
      P.transition i j (param φ z) * F.higgsIn φ j z μ * P.transition j i (param φ z) := by
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hz).2 hpos
  rw [Fields.higgsIn, Fields.higgsIn, component, dif_pos hm, component, dif_pos hm]
  exact F.higgs.2.2.2.2 j i ⟨param φ z, hm⟩ ⟨hj, hi⟩ _

end KapustinWitten

end
