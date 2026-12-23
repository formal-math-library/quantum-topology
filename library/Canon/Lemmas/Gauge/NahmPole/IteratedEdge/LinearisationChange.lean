/-
The linearised operator on sections, in two charts and in two trivialisations.
-/
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.Gauge.NahmPole.Covariance.Divergence
import Canon.Lemmas.Gauge.NahmPole.Covariance.Gauge
import Canon.Lemmas.Gauge.NahmPole.OrientedChange

/-!
# The linearised operator on sections

The values of the linearisation on a pair of one-forms with values in the adjoint bundle, read in
charts and trivialisations, are those of a two-form and two scalars with values there.

## Main results

* `ComparisonTheorems.IteratedEdge.linearization_chart`: the values in two oriented charts.
* `ComparisonTheorems.IteratedEdge.linearization_gauge`: the values in two trivialisations.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Bundle Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {z : Coord}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The interior points of a chart over an open set are a neighbourhood of each of them. -/
theorem overlap_mem_nhds (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hz : z ∈ domain φ)
    (hz3 : 0 < z 3) {U : Set W} (hU : IsOpen U) (hzU : param φ z ∈ U) :
    domain φ ∩ {w | 0 < w 3} ∩ param φ ⁻¹' U ∈ 𝓝 z := by
  have hdn := (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hz3⟩
  exact inter_mem hdn (((contMDiffOn_param hφ).contMDiffAt (mem_of_superset hdn
    inter_subset_left)).continuousAt.preimage_mem_nhds (hU.mem_nhds hzU))

section Chart

variable (hφ : IsOrientedChart o φ) (hψ : IsOrientedChart o ψ) (hz : z ∈ domain φ) (hz3 : 0 < z 3)
  (hzψ : param φ z ∈ ψ.source)
include hφ hψ hz hz3 hzψ

/-- The change of coordinates between two oriented charts is smooth off the boundary. -/
theorem contDiffAt_change : ContDiffAt ℝ ∞ (coords ψ ∘ param φ) z :=
  (contDiffOn_coords_param hφ.1 hψ.1).contDiffAt (mem_of_superset
    (overlap_mem_nhds hφ.1 hz hz3 ψ.open_source hzψ) fun _ hw => ⟨hw.1.1, hw.2⟩)

/-- The components of a one-form in two charts. -/
theorem component_chart (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) :
    component φ η z = pullOne (jacobianOf (coords ψ ∘ param φ) z)
      (component ψ η (coords ψ (param φ z))) := by
  funext μ
  rw [component_eq_sum η hφ.1 hψ.1 hz hz3 hzψ μ, ← chartJacobian_eq_jacobianOf hφ.1 hz hz3 hzψ]
  rfl

/-- The Gram matrices in two charts. -/
theorem gram_eq_jacobianOf (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) :
    gram g φ z = jacobianOf (coords ψ ∘ param φ) z * gram g ψ (coords ψ (param φ z)) *
      (jacobianOf (coords ψ ∘ param φ) z)ᵀ := by
  rw [← chartJacobian_eq_jacobianOf hφ.1 hz hz3 hzψ, gram_eq_mul g hφ.1 hψ.1 hz hzψ]

/-- The first jets of a one-form in two charts. -/
theorem jet_chart {η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : ∀ μ, DifferentiableAt ℝ (fun w => component ψ η w μ) (coords ψ (param φ z))) :
    jet (component φ η) z = pullJet (jacobianOf (coords ψ ∘ param φ) z)
      (hessianOf (coords ψ ∘ param φ) z) (jet (component ψ η) (coords ψ (param φ z))) := by
  refine Prod.ext (component_chart hφ hψ hz hz3 hzψ η) (funext₂ fun μ ν => ?_)
  set T := coords ψ ∘ param φ
  have hT : ContDiffAt ℝ ∞ T z := contDiffAt_change hφ hψ hz hz3 hzψ
  have hTd : DifferentiableAt ℝ T z := hT.differentiableAt (by simp)
  have hJ : ∀ a b, DifferentiableAt ℝ (fun w => jacobianOf T w a b) z :=
    differentiableAt_jacobianOf (hT.of_le (WithTop.coe_le_coe.2 le_top))
  have hev : (fun w => component φ η w ν) =ᶠ[𝓝 z]
      fun w => ∑ l, jacobianOf T w ν l • component ψ η (T w) l := by
    filter_upwards [overlap_mem_nhds hφ.1 hz hz3 ψ.open_source hzψ] with w hw
    exact congrFun (component_chart hφ hψ hw.1.1 hw.1.2 hw.2 η) ν
  have hc : ∀ l, DifferentiableAt ℝ (fun w => component ψ η (T w) l) z := fun l =>
    (hη l).fun_comp' (g := fun w => component ψ η w l) z hTd
  show fderiv ℝ (fun w => component φ η w ν) z (Pi.single μ 1) = _
  rw [hev.fderiv_eq, fderiv_fun_sum fun l _ => (hJ ν l).fun_smul (hc l), _root_.sum_apply]
  have h1 : ∀ l, fderiv ℝ (fun w => component ψ η (T w) l) z (Pi.single μ 1) =
      ∑ m, jacobianOf T z μ m • fderiv ℝ (fun w => component ψ η w l) (T z) (Pi.single m 1) :=
    fun l => by
      rw [fderiv_fun_comp (g := fun w => component ψ η w l) (f := T) z (hη l) hTd,
        ContinuousLinearMap.comp_apply]
      rw [pi_eq_sum_univ' (fderiv ℝ T z (Pi.single μ 1)), map_sum]
      exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  simp only [fderiv_fun_smul (hJ ν _) (hc _), _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, h1, pullJet, pullTwo, jet, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul, hessianOf]
  rw [add_comm]
  refine congrArg₂ _ rfl ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by
    rw [mul_comm]; rfl

/-- **The linearisation on sections in two oriented charts.** -/
theorem linearization_chart
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P) (i : P.ι)
    {η ζ : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : ∀ μ, DifferentiableAt ℝ (fun w => component ψ η w μ) (coords ψ (param φ z)))
    (hζ : ∀ μ, DifferentiableAt ℝ (fun w => component ψ ζ w μ) (coords ψ (param φ z))) :
    linearization g F φ i z (jet (component φ η) z, jet (component φ ζ) z) =
      pullTarget (jacobianOf (coords ψ ∘ param φ) z)
        (linearization g F ψ i (coords ψ (param φ z)) (jet (component ψ η) (coords ψ (param φ z)),
          jet (component ψ ζ) (coords ψ (param φ z)))) := by
  have hT := contDiffAt_change hφ hψ hz hz3 hzψ
  have hT2 : ContDiffAt ℝ 2 (coords ψ ∘ param φ) z := hT.of_le (WithTop.coe_le_coe.2 le_top)
  have hdet : 0 < (jacobianOf (coords ψ ∘ param φ) z).det :=
    chartJacobian_eq_jacobianOf hφ.1 hz hz3 hzψ ▸ det_chartJacobian_pos hφ hψ hz hzψ
  have hw := coords_mem_domain hzψ
  have hw3 := (coords_param_pos_iff hφ.1 hψ.1 hz hzψ).2 hz3
  have hdd : domain ψ ∈ 𝓝 (coords ψ (param φ z)) :=
    mem_of_superset ((isOpen_domain_inter_pos ψ).mem_nhds ⟨hw, hw3⟩) inter_subset_left
  have hg : ∀ᶠ w in 𝓝 z, gram g φ w = jacobianOf (coords ψ ∘ param φ) w *
      gram g ψ ((coords ψ ∘ param φ) w) * (jacobianOf (coords ψ ∘ param φ) w)ᵀ := by
    filter_upwards [overlap_mem_nhds hφ.1 hz hz3 ψ.open_source hzψ] with w hw
      using gram_eq_jacobianOf hφ hψ hw.1.1 hw.1.2 hw.2 g
  have hA : F.connectionIn φ i z = pullOne (jacobianOf (coords ψ ∘ param φ) z)
      (F.connectionIn ψ i (coords ψ (param φ z))) := component_chart hφ hψ hz hz3 hzψ _
  have hΦ : F.higgsIn φ i z = pullOne (jacobianOf (coords ψ ∘ param φ) z)
      (F.higgsIn ψ i (coords ψ (param φ z))) := component_chart hφ hψ hz hz3 hzψ _
  rw [jet_chart hφ hψ hz hz3 hzψ hη, jet_chart hφ hψ hz hz3 hzψ hζ, linearization, linearization,
    hA, hΦ]
  exact linearization_pull hdet (gram_eq_jacobianOf hφ hψ hz hz3 hzψ g) (hessianOf_symm hT2)
    (divCoeff_pull (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hz3⟩)
      inter_subset_left) hdd hT2 hdet (fun a b => ((contDiffOn_gram g hψ.1 a b).contDiffAt
        hdd).differentiableAt (by simp)) (posDef_gram g hψ hw).det_pos hg) _ _
    (jet (component ψ η) (coords ψ (param φ z)), jet (component ψ ζ) (coords ψ (param φ z)))

end Chart

section Gauge

variable (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hz : z ∈ domain φ) (hz3 : 0 < z 3)
  {i j : P.ι} (hi : param φ z ∈ P.baseSet i) (hj : param φ z ∈ P.baseSet j)
include hφ hz hz3 hi hj

/-- The components of a one-form with values in the adjoint bundle in two trivialisations. -/
theorem component_gauge (η : (interiorBundle P).adjointForms 1) (μ : Fin 4) :
    component φ (η.1 i) z μ = P.transition i j (param φ z) * component φ (η.1 j) z μ *
      P.transition j i (param φ z) := by
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ hz).2 hz3
  rw [component, dif_pos hm, component, dif_pos hm]
  exact η.2.2.2.2 j i ⟨param φ z, hm⟩ ⟨hj, hi⟩ _

omit hφ hz hz3 in
/-- The two transition functions between a pair of trivialisations are inverse to each other. -/
theorem transition_mul_transition :
    P.transition i j (param φ z) * P.transition j i (param φ z) = 1 :=
  (P.transition_mul i j i _ ⟨⟨hi, hj⟩, hi⟩).trans (P.transition_self i _ hi)

/-- The first jets of a one-form with values in the adjoint bundle in two trivialisations. -/
theorem jet_gauge (η : (interiorBundle P).adjointForms 1)
    (hη : ∀ μ, DifferentiableAt ℝ (fun w => component φ (η.1 j) w μ) z) :
    jet (component φ (η.1 i)) z = conjJet
      (LinearMap.mulLeftRight ℝ (P.transition i j (param φ z), P.transition j i (param φ z)))
      (fun μ => P.transition i j (param φ z) *
        fderiv ℝ (fun w => P.transition j i (param φ w)) z (Pi.single μ 1))
      (jet (component φ (η.1 j)) z) := by
  set a : Coord → 𝔸 := fun w => P.transition i j (param φ w)
  set b : Coord → 𝔸 := fun w => P.transition j i (param φ w)
  have hn := overlap_mem_nhds hφ hz hz3 ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)) ⟨hi, hj⟩
  have ha : DifferentiableAt ℝ a z := ((contDiffOn_transition_param hφ i j).contDiffAt
    (mem_of_superset hn fun w hw => ⟨hw.1.1, hw.2⟩)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b z := ((contDiffOn_transition_param hφ j i).contDiffAt
    (mem_of_superset hn fun w hw => ⟨hw.1.1, hw.2.2, hw.2.1⟩)).differentiableAt (by simp)
  have hab : a z * b z = 1 := transition_mul_transition hi hj
  have hba : b z * a z = 1 := transition_mul_transition hj hi
  refine Prod.ext (funext fun μ => component_gauge hφ hz hz3 hi hj η μ) (funext₂ fun μ ν => ?_)
  have hev : (fun w => component φ (η.1 i) w ν) =ᶠ[𝓝 z]
      fun w => a w * component φ (η.1 j) w ν * b w := by
    filter_upwards [hn] with w hw using component_gauge hφ hw.1.1 hw.1.2 hw.2.1 hw.2.2 η ν
  have ha' : fderiv ℝ a z (Pi.single μ 1) = -(a z * fderiv ℝ b z (Pi.single μ 1) * a z) := by
    have he : (fun w => a w * b w) =ᶠ[𝓝 z] fun _ => (1 : 𝔸) := by
      filter_upwards [hn] with w hw using transition_mul_transition hw.2.1 hw.2.2
    have h2 : fderiv ℝ (fun w => a w * b w) z (Pi.single μ 1) = 0 := by
      rw [he.fderiv_eq]; simp
    rw [fderiv_fun_mul' ha hb] at h2
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at h2
    have h3 := congrArg (· * a z) (eq_neg_of_add_eq_zero_right h2)
    simp only [mul_assoc, neg_mul, hba, mul_one] at h3
    rw [h3, ← mul_assoc]
  show fderiv ℝ (fun w => component φ (η.1 i) w ν) z (Pi.single μ 1) = _
  rw [hev.fderiv_eq, fderiv_fun_mul' (ha.fun_mul (hη ν)) hb, fderiv_fun_mul' ha (hη ν)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, ha', conjJet, jet, LinearMap.mulLeftRight_apply]
  rw [← mul_assoc (a z * component φ (η.1 j) z ν * b z), mul_assoc (a z * component φ (η.1 j) z ν)
    (b z), hba, mul_one]
  simp only [add_mul, neg_mul, mul_assoc]
  abel

/-- **The linearisation on sections in two trivialisations.** -/
theorem linearization_gauge
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P) (η ζ : (interiorBundle P).adjointForms 1)
    (hη : ∀ μ, DifferentiableAt ℝ (fun w => component φ (η.1 j) w μ) z)
    (hζ : ∀ μ, DifferentiableAt ℝ (fun w => component φ (ζ.1 j) w μ) z) :
    linearization g F φ i z (jet (component φ (η.1 i)) z, jet (component φ (ζ.1 i)) z) =
      conjTarget (LinearMap.mulLeftRight ℝ
          (P.transition i j (param φ z), P.transition j i (param φ z)))
        (linearization g F φ j z (jet (component φ (η.1 j)) z, jet (component φ (ζ.1 j)) z)) := by
  have hn : domain φ ∩ param φ ⁻¹' (P.baseSet j ∩ P.baseSet i) ∈ 𝓝 z := mem_of_superset
    (overlap_mem_nhds hφ hz hz3 ((P.isOpen_baseSet j).inter (P.isOpen_baseSet i)) ⟨hj, hi⟩)
    fun w hw => ⟨hw.1.1, hw.2⟩
  have hA : F.connectionIn φ i z = fun μ => LinearMap.mulLeftRight ℝ
      (P.transition i j (param φ z), P.transition j i (param φ z)) (F.connectionIn φ j z μ) +
        P.transition i j (param φ z) *
          fderiv ℝ (fun w => P.transition j i (param φ w)) z (Pi.single μ 1) := funext fun μ => by
    rw [connectionIn_change F hφ hz hz3 hi hj μ, fderivWithin_of_mem_nhds hn]
    rfl
  have hΦ : F.higgsIn φ i z = fun μ => LinearMap.mulLeftRight ℝ
      (P.transition i j (param φ z), P.transition j i (param φ z)) (F.higgsIn φ j z μ) :=
    funext fun μ => higgsIn_change F hφ hz hz3 hi hj μ
  rw [jet_gauge hφ hz hz3 hi hj η hη, jet_gauge hφ hz hz3 hi hj ζ hζ, linearization, linearization,
    hA, hΦ]
  refine linearization_conjugate (fun X Y => ?_) _ _ _ _ _
    (jet (component φ (η.1 j)) z, jet (component φ (ζ.1 j)) z)
  have hba : P.transition j i (param φ z) * P.transition i j (param φ z) = 1 :=
    transition_mul_transition hj hi
  simp only [LinearMap.mulLeftRight_apply, mul_assoc]
  rw [← mul_assoc (P.transition j i (param φ z)), hba, one_mul]

end Gauge

end ComparisonTheorems.IteratedEdge

end
