/-
The half space with the flat metric and its fields for the Kapustin–Witten equations.
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The half space model

The product bundle over the closed half space `y ≥ 0` of `ℝ⁴` of
`Canon.Lemmas.Gauge.NahmPole.HalfSpaceChart`.  A function `f` of the coordinates, smooth where `y > 0`, with values in
one-forms with coefficients in the Lie algebra, gives fields with connection zero and one-form `f`.

## Main results

* `KapustinWitten.HalfSpace.higgsIn_fields`: the components of the one-form are `f`.
-/

open Set Module
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.HalfSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (G : Submonoid 𝔸)

/-- The product bundle on the half space. -/
def bundle : Gauge.MatrixBundle.{0} (𝓡∂ 4) Half G where
  ι := PUnit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨PUnit.unit, trivial⟩
  transition _ _ _ := 1
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := G.one_mem
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ := one_mul 1

/-- The coordinates of an interior point, `y` last. -/
def position (x : interiorOpens Half) : Coord := reorder.symm ((𝓡∂ 4) x.1)

theorem position_pos (x : interiorOpens Half) : 0 < position x 3 := by
  have h : (𝓡∂ 4).IsInteriorPoint (x : Half) := x.2
  rw [ModelWithCorners.isInteriorPoint_iff] at h
  have h' : 0 < ((𝓡∂ 4) (x : Half)) 0 := by
    have h2 := interior_mono (extChartAt_target_subset_range (x : Half)) h
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h2
    simpa [chartAt_self_eq] using h2
  have h3 := reorder_apply_zero (position x)
  rw [position, ContinuousLinearEquiv.apply_symm_apply] at h3
  rw [position, ← h3]
  exact h'

variable {G}

/-- The one-form with components `f` in the coordinates. -/
def oneForm (f : Coord → Fin 4 → 𝔸) (x : interiorOpens Half) :
    TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 4)) 𝔸 0
    (∑ μ, ((ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).comp
      (reorder.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] Coord)).smulRight (f (position x) μ))

theorem oneForm_apply (f : Coord → Fin 4 → 𝔸) (x : interiorOpens Half)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 4)) :
    oneForm f x v = ∑ μ, reorder.symm (v 0) μ • f (position x) μ := by
  show (∑ μ, ((ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).comp
      (reorder.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] Coord)).smulRight (f (position x) μ)) (v 0) = _
  simp [sum_apply]

/-- The coordinate changes of the interior of the half space are the identity. -/
theorem tangentCoordChange_interior (x₀ x : interiorOpens Half)
    (v : EuclideanSpace ℝ (Fin 4)) : tangentCoordChange (𝓡∂ 4) x₀ x x v = v := by
  have h : extChartAt (𝓡∂ 4) x₀ = extChartAt (𝓡∂ 4) x := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
  rw [tangentCoordChange_def, h, ← tangentCoordChange_def,
    tangentCoordChange_self (mem_extChartAt_source x)]

/-- A one-form with smooth components where `y > 0` is smooth in the charts of the interior. -/
theorem contDiffOn_formInChartB_oneForm {f : Coord → Fin 4 → 𝔸}
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z 3}) (x₀ : interiorOpens Half) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x₀ (oneForm f))
      (extChartAt (𝓡∂ 4) x₀).target := by
  have hpos : ∀ q ∈ (extChartAt (𝓡∂ 4) x₀).target,
      position ((extChartAt (𝓡∂ 4) x₀).symm q) = reorder.symm q := fun q hq => by
    have h := (extChartAt (𝓡∂ 4) x₀).right_inv hq
    rw [Manifold.extChartAt_opens_apply] at h
    simp only [position]
    refine congrArg reorder.symm (Eq.trans ?_ h)
    simp [chartAt_self_eq]
  let K : (Fin 4 → 𝔸) →L[ℝ] (EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] 𝔸) :=
    ∑ μ, ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4))
        (F := 𝔸) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 4)) 𝔸
        ((ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).comp
          (reorder.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] Coord)))).comp
      (ContinuousLinearMap.proj μ)
  refine ((K.contDiff.comp_contDiffOn (hf.comp reorder.symm.contDiff.contDiffOn ?_))).congr
    fun q hq => ?_
  · intro q hq
    simp only [mem_ofPred_eq, ← hpos q hq]
    exact position_pos _
  · ext v
    show oneForm f _ (fun i => tangentCoordChange (𝓡∂ 4) x₀ _ _ (v i)) = _
    rw [funext fun i => tangentCoordChange_interior x₀ _ (v i), oneForm_apply, hpos q hq]
    simp [K, sum_apply]

/-- The fields with connection zero and one-form `f`. -/
def fields (f : Coord → Fin 4 → 𝔸) (hf : ContDiffOn ℝ ∞ f {z | 0 < z 3})
    (hmem : ∀ z μ, f z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : Fields (bundle G) where
  connection :=
    { form := fun _ _ => 0
      smoothOn := fun i x₀ => by
        refine (contDiffOn_const (c := 0)).congr fun q _ => ?_
        ext v
        rfl
      mem_lieAlgebra := fun _ _ _ _ t => by simp
      form_eq_zero := fun _ _ _ => rfl
      compatible := fun i j x _ v => by
        simp [interiorBundle, bundle]
        rfl }
  higgs := ⟨fun _ => oneForm f, fun _ x₀ => (contDiffOn_formInChartB_oneForm hf x₀).mono
      inter_subset_left,
    fun _ x v => by
      show oneForm f x v ∈ _
      rw [oneForm_apply f x v]
      exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (hmem _ μ),
    fun _ _ h => (h trivial).elim, fun _ _ _ _ _ => by simp [interiorBundle, bundle]⟩

variable {f : Coord → Fin 4 → 𝔸} {hf : ContDiffOn ℝ ∞ f {z | 0 < z 3}}
  {hmem : ∀ z μ, f z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)} {z : Coord}

/-- The components of the one-form of the fields are `f`. -/
theorem higgsIn_fields (hz : 0 < z 3) :
    (fields f hf hmem).higgsIn chart PUnit.unit z = f z := by
  funext μ
  have h : param chart z ∈ interiorOpens Half :=
    (param_mem_interior_iff chart_mem_maximalAtlas (by rw [domain_chart]; exact hz.le)).2 hz
  show component chart (oneForm f) z μ = _
  rw [component, dif_pos h, frame_chart hz.le]
  show oneForm f ⟨param chart z, h⟩ ![reorder (Pi.single μ 1)] = _
  refine (oneForm_apply f _ ![reorder (Pi.single μ 1)]).trans ?_
  have hp : position ⟨param chart z, h⟩ = z := by
    rw [position, coe_param_chart hz.le, ContinuousLinearEquiv.symm_apply_apply]
  simp [hp, Pi.single_apply]

/-- The connection of the fields is zero. -/
theorem connectionIn_fields :
    (fields f hf hmem).connectionIn chart PUnit.unit z = 0 := by
  funext μ
  simp only [Fields.connectionIn, component, Pi.zero_apply]
  split_ifs <;> rfl

end KapustinWitten.HalfSpace

end
