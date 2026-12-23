/-
The model solution with a Nahm pole on the half space.
-/
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.Gauge.NahmPole.Covariance.Divergence
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceModel

/-!
# The fields `A = 0`, `Φ = ∑ tₐ dxᵃ / y` on the flat half space

Their components are computed in the standard chart and in every oriented chart, where the jets
are moved by the Jacobian of the change of coordinates.

## Main definitions

* `KapustinWitten.HalfSpace.poleFields t ht`: the model fields.

## Main results

* `KapustinWitten.equations_pull`: without connection the equations commute with an orientation
  preserving change of coordinates.
* `KapustinWitten.HalfSpace.equations_poleFields`: the equations of the model in oriented charts.
-/

open Set Filter Module
open scoped Manifold ContDiff Bundle Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Without connection the equations commute with a change of coordinates. -/
theorem equations_pull {J g g' : Matrix (Fin 4) (Fin 4) ℝ} {H : Fin 4 → Fin 4 → Fin 4 → ℝ}
    {c c' : Fin 4 → ℝ} (hJ : 0 < J.det) (hg : g = J * g' * Jᵀ)
    (hH : ∀ μ ν l, H μ ν l = H ν μ l)
    (hc : ∀ l, ∑ ν, c ν * J ν l + ∑ μ, ∑ ν, g⁻¹ μ ν * H μ ν l = c' l) (j : OneJet 𝔸) :
    jetEquations g c 0 (pullJet J H j) =
      (pullTwo J (jetEquations g' c' 0 j).1, (jetEquations g' c' 0 j).2) := by
  have h0 : (pullOne J (0 : Fin 4 → 𝔸)) = 0 := by funext μ; simp [pullOne]
  have hd : (fun κ l => (pullJet J H j).2 κ l - (pullJet J H j).2 l κ) =
      pullTwo J (fun κ l => j.2 κ l - j.2 l κ) := funext₂ fun κ l => by
    rw [pullTwo_sub J j.2 fun a b => j.2 b a, ← pullTwo_swap J j.2]
    simp only [pullJet, hH κ l]
    abel
  refine Prod.ext (funext₂ fun μ ν => ?_) ?_
  · simp only [jetEquations, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, mul_zero,
      sub_self, sub_zero, add_zero, zero_sub]
    rw [hd, starTwo_pull hJ hg, show (pullJet J H j).1 = pullOne J j.1 from rfl, comm_pullOne,
      ← sub_eq_neg_add, ← pullTwo_sub]
    exact congrArg (fun η => pullTwo J η μ ν) (funext₂ fun κ l => sub_eq_neg_add _ _)
  · have := divergence_pull (isUnit_iff_ne_zero.2 hJ.ne') hg hc 0 j
    rw [h0] at this
    exact this

namespace HalfSpace

/-- The components `(t₀, t₁, t₂, 0) / y`. -/
def poleComponents (t : Fin 3 → 𝔸) (z : Coord) (μ : Fin 4) : 𝔸 :=
  (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) μ

/-- They are smooth where `y > 0`. -/
theorem contDiffOn_poleComponents (t : Fin 3 → 𝔸) :
    ContDiffOn ℝ ∞ (poleComponents t) {z : Coord | 0 < z 3} :=
  contDiffOn_pi.2 fun _ => (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).inv
    fun _ h => ne_of_gt h).smul contDiffOn_const

/-- They lie in the span of the Lie algebra when the triple does. -/
theorem poleComponents_mem {t : Fin 3 → 𝔸}
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (z : Coord) (μ : Fin 4) :
    poleComponents t z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  refine Submodule.smul_mem _ _ ?_
  induction μ using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact Submodule.zero_mem _
  | cast a => rw [Fin.snoc_castSucc]; exact ht a

/-- The fields `A = 0`, `Φ = ∑ tₐ dxᵃ / y`. -/
def poleFields (t : Fin 3 → 𝔸) (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    Fields (bundle G) :=
  fields (poleComponents t) (contDiffOn_poleComponents t) (poleComponents_mem ht)

variable {t : Fin 3 → 𝔸} {ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)}

/-- The connection of the model has vanishing components. -/
theorem connectionIn_poleFields (φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4))
    (i : (bundle G).ι) : (poleFields t ht).connectionIn φ i = 0 := by
  funext z μ
  simp only [Fields.connectionIn, component, Pi.zero_apply]
  split_ifs <;> rfl

/-- The one-form of the model has components `(t₀, t₁, t₂, 0) / y`. -/
theorem higgsIn_poleFields {z : Coord} (hpos : 0 < z 3) (i : (bundle G).ι) (μ : Fin 4) :
    (poleFields t ht).higgsIn chart i z μ = (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) μ :=
  congrFun (higgsIn_fields (f := poleComponents t) hpos) μ

/-- The jet of `Φ` in the standard chart. -/
theorem jet_higgsIn_poleFields {z : Coord} (hpos : 0 < z 3) (i : (bundle G).ι) :
    jet ((poleFields t ht).higgsIn chart i) z =
      ((fun ν => (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) ν),
        fun μ ν => if μ = 3 then -((z 3)⁻¹ ^ 2) • (Fin.snoc t 0 : Fin 4 → 𝔸) ν else 0) := by
  refine Prod.ext (funext fun ν => higgsIn_poleFields hpos i ν) (funext₂ fun μ ν => ?_)
  simp only [jet]
  have hev : (fun v => (poleFields t ht).higgsIn chart i v ν) =ᶠ[𝓝 z]
      fun v => (v 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) ν :=
    eventuallyEq_of_mem ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpos)
      fun v (hv : 0 < v 3) => higgsIn_poleFields hv i ν
  have hd : HasFDerivAt (fun v : Coord => (v 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) ν)
      ((-((z 3) ^ 2)⁻¹ • (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ)).smulRight
        ((Fin.snoc t 0 : Fin 4 → 𝔸) ν)) z :=
    ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt z
      (hasFDerivAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) z)).smul_const _
  rw [hev.fderiv_eq, hd.fderiv]
  by_cases h : μ = 3
  · subst h; simp [inv_pow]
  · simp [h]

section Change

variable {φ : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4)} {z : Coord}

/-- At an interior point the derivative within the coordinate set of the change is the
derivative. -/
theorem fderivWithin_change (hz : z ∈ domain φ) (hpos : 0 < z 3) :
    fderivWithin ℝ (coords chart ∘ param φ) (domain φ ∩ param φ ⁻¹' chart.source) z =
      fderiv ℝ (coords chart ∘ param φ) z := by
  refine fderivWithin_of_mem_nhds ?_
  refine mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩) ?_
  exact fun w hw => ⟨hw.1, trivial⟩

/-- Near an interior point the change to standard coordinates is smooth. -/
theorem contDiffAt_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4))
    (hz : z ∈ domain φ) (hpos : 0 < z 3) : ContDiffAt ℝ ∞ (coords chart ∘ param φ) z :=
  ((contDiffOn_coords_param hφ chart_mem_maximalAtlas) z ⟨hz, trivial⟩).contDiffAt
    (mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩) fun _ hw => ⟨hw.1, trivial⟩)

/-- The coordinate vectors of a chart in standard coordinates. -/
theorem frame_eq_jacobianOf (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4))
    (hz : z ∈ domain φ) (hpos : 0 < z 3) (μ : Fin 4) :
    (frame φ z μ : EuclideanSpace ℝ (Fin 4)) =
      ∑ ν, jacobianOf (coords chart ∘ param φ) z μ ν • reorder (Pi.single ν 1) := by
  rw [frame_eq_sum hφ chart_mem_maximalAtlas hz trivial μ]
  refine Finset.sum_congr rfl fun ν _ => congrArg₂ _ ?_
    (frame_chart (nonneg_of_mem_domain (coords_mem_domain (mem_source_chart _))) ν)
  rw [jacobianOf, fderivWithin_change hz hpos]

/-- The change from an oriented chart to standard coordinates has positive Jacobian. -/
theorem det_jacobianOf_pos (hφ : IsOrientedChart orientation φ) (hz : z ∈ domain φ)
    (hpos : 0 < z 3) : 0 < (jacobianOf (coords chart ∘ param φ) z).det := by
  obtain ⟨b, hb, ho⟩ := hφ.2 z hz
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) := b
  have hdet : 0 < basis.det b' :=
    (Basis.orientation_eq_iff_det_pos basis b').1 (show b'.orientation = _ from ho).symm
  set J := jacobianOf (coords chart ∘ param φ) z
  have hM : basis.toMatrix b' = Jᵀ.submatrix (finCongr finrank_euclideanSpace_fin)
      (finCongr finrank_euclideanSpace_fin) := by
    ext i j
    rw [Basis.toMatrix_apply, show b' j = _ from (hb j).trans (frame_eq_jacobianOf hφ.1 hz hpos _)]
    simp [HalfSpace.basis, Matrix.transpose_apply, Pi.single_apply]
    rfl
  rw [Basis.det_apply, hM, Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at hdet
  exact hdet

/-- The flat metric in a chart is `J Jᵀ`. -/
theorem gram_flat_eq_mul (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4))
    (hz : z ∈ domain φ) (hpos : 0 < z 3) :
    gram (metric) φ z =
      jacobianOf (coords chart ∘ param φ) z * (jacobianOf (coords chart ∘ param φ) z)ᵀ := by
  ext μ ν
  refine (Manifold.halfSpaceFlatMetric_inner 4 _ _ _).trans ?_
  rw [frame_eq_jacobianOf hφ hz hpos, frame_eq_jacobianOf hφ hz hpos]
  simp only [← map_smul, ← map_sum, inner_reorder, Matrix.mul_apply, Matrix.transpose_apply]
  simp [Finset.sum_apply, Pi.single_apply]

/-- The jet of `Φ` in a chart is that in the standard one, moved by the change of coordinates. -/
theorem jet_higgsIn_eq_pullJet (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (EuclideanHalfSpace 4))
    (hz : z ∈ domain φ) (hpos : 0 < z 3) (i : (bundle G).ι) :
    jet ((poleFields t ht).higgsIn φ i) z =
      pullJet (jacobianOf (coords chart ∘ param φ) z) (hessianOf (coords chart ∘ param φ) z)
        (jet ((poleFields t ht).higgsIn chart i) (coords chart (param φ z))) := by
  set Φ := coords chart ∘ param φ with hΦ
  set f := (poleFields t ht).higgsIn chart i
  have hev : ∀ ν, (fun w => (poleFields t ht).higgsIn φ i w ν) =ᶠ[𝓝 z]
      fun w => ∑ l, jacobianOf Φ w ν l • f (Φ w) l := fun ν =>
    eventuallyEq_of_mem ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩) fun w hw => by
      refine (component_eq_sum _ hφ chart_mem_maximalAtlas hw.1 hw.2 trivial ν).trans
        (Finset.sum_congr rfl fun l _ => ?_)
      rw [jacobianOf, fderivWithin_change hw.1 hw.2]
      rfl
  refine Prod.ext (funext fun ν => (hev ν).self_of_nhds) (funext₂ fun μ ν => ?_)
  have hΦ2 : ContDiffAt ℝ 2 Φ z := (contDiffAt_change hφ hz hpos).of_le (by norm_cast)
  have hΦd : DifferentiableAt ℝ Φ z := hΦ2.differentiableAt (by norm_num)
  have hmem := coords_mem_domain (mem_source_chart (param φ z))
  have hpos' : 0 < Φ z 3 := (coords_param_pos_iff hφ chart_mem_maximalAtlas hz trivial).2 hpos
  have hfd : ∀ l, DifferentiableAt ℝ (fun v => f v l) (Φ z) := fun l => by
    have : (fun v => f v l) =ᶠ[𝓝 (Φ z)] fun v => (v 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) l :=
      eventuallyEq_of_mem ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpos')
        fun v (hv : 0 < v 3) => higgsIn_poleFields hv i l
    refine DifferentiableAt.congr_of_eventuallyEq ?_ this
    exact ((differentiableAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) (Φ z)).inv hpos'.ne').smul_const _
  change fderiv ℝ (fun w => (poleFields t ht).higgsIn φ i w ν) z (Pi.single μ 1) = _
  rw [(hev ν).fderiv_eq, fderiv_fun_sum fun l _ =>
      (differentiableAt_jacobianOf hΦ2 ν l).fun_smul ((hfd l).fun_comp' z hΦd),
    _root_.sum_apply]
  simp only [pullJet, pullTwo, jet]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_fun_smul (differentiableAt_jacobianOf hΦ2 ν l) ((hfd l).fun_comp' z hΦd),
    fderiv_fun_comp (f := Φ) z (hfd l) hΦd]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, _root_.smul_apply]
  rw [add_comm, pi_eq_sum_univ' (fderiv ℝ Φ z (Pi.single μ 1)), map_sum, Finset.smul_sum]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun κ _ => ?_)
  rw [map_smul, smul_smul, mul_comm]
  rfl

/-- The equations of the model in any oriented chart are those in the standard one, moved. -/
theorem equations_poleFields (hφ : IsOrientedChart orientation φ) (hz : z ∈ domain φ)
    (hpos : 0 < z 3) (i : (bundle G).ι) :
    jetEquations (gram (metric) φ z)
        (divCoeff (gram (metric) φ) (domain φ) z)
        (jet ((poleFields t ht).connectionIn φ i) z) (jet ((poleFields t ht).higgsIn φ i) z) =
      (pullTwo (jacobianOf (coords chart ∘ param φ) z)
          (jetEquations 1 0 0 (jet ((poleFields t ht).higgsIn chart i)
            (coords chart (param φ z)))).1,
        (jetEquations 1 0 0 (jet ((poleFields t ht).higgsIn chart i)
          (coords chart (param φ z)))).2) := by
  have h0 : jet ((poleFields t ht).connectionIn φ i) z = 0 := by
    refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
    · rw [connectionIn_poleFields]; rfl
    · simp [jet, connectionIn_poleFields]
  set Φ := coords chart ∘ param φ with hΦdef
  have hΦ : ContDiffAt ℝ 2 Φ z := (contDiffAt_change hφ.1 hz hpos).of_le (by norm_cast)
  have hpos' : 0 < Φ z 3 := (coords_param_pos_iff hφ.1 chart_mem_maximalAtlas hz trivial).2 hpos
  have hmem : Φ z ∈ domain chart := coords_mem_domain (mem_source_chart _)
  rw [h0, jet_higgsIn_eq_pullJet hφ.1 hz hpos i]
  refine equations_pull (det_jacobianOf_pos hφ hz hpos) ?_ (hessianOf_symm hΦ) (fun l => ?_) _
  · rw [gram_flat_eq_mul hφ.1 hz hpos, Matrix.mul_one]
  · have hsn : domain φ ∈ 𝓝 z :=
      mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩) inter_subset_left
    refine (divCoeff_pull (g' := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (s' := univ) hsn
      univ_mem hΦ (det_jacobianOf_pos hφ hz hpos) (fun _ _ => differentiableAt_const _)
      (by simp) ?_ l).trans ?_
    · filter_upwards [(isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩] with w hw
      rw [gram_flat_eq_mul hφ.1 hw.1 hw.2, Matrix.mul_one]
    · simp [divCoeff]

end Change

end HalfSpace

end KapustinWitten

end
