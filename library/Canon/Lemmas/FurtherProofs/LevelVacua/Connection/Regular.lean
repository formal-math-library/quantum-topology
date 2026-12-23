/-
The connection operator of a motion of a constant path kills the vacua.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Field
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.NormalOrder
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Regular
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.VectorField
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.FurtherProofs.LevelVacua.FlatSections

/-!
# Regular fields act by zero

A motion of a constant path is a meromorphic vector field of the curve.  By the normal ordering
of its Sugawara operator it acts on the vacua as minus `c / 12` times the residues of the series
of the projective connection against it, so the connection operator of such a motion is zero.

## Main results

* `LevelVacua.apply_connectionOperator_eq_zero_of_periods`.
* `LevelVacua.connectionOperator_eq_zero_of_isMotion_const`.
-/

open Set Filter Topology BordismB CFT LieAlgebra QuantumGroup FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LevelVacua

variable {D : LevelData} {S : MarkedSurface} {m : ℕ}

/-- The operator of a motion is, with the sign changed, the tuple of Sugawara operators of its
series divided by the coordinate. -/
theorem motionOperator_eq_neg_tupleOperator [DecidableEq (PointIndex S m)] (l : S.points → D.Label)
    (ℓ : PointIndex S m → LaurentSeries ℂ) : motionOperator D l ℓ = -tupleOperator
    (fun i => D.module (pointWeight D l i))
    (fun i => LaurentSeries.seriesOperator
        (exists_sugawaraOperator_apply_eq_zero D (pointWeight D l i))
        (HahnSeries.single (-1 : ℤ) (1 : ℂ) * ℓ i)) := by
  rw [motionOperator, tupleOperator_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.neg_apply,
    factorMap_tprod]
  rw [← MultilinearMap.map_update_neg]
  refine congrArg _ (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    rfl
  · rw [@Function.update_of_ne, @Function.update_of_ne] <;> first | exact hj | rfl

/-- **A motion of a constant path acts by zero on the vacua**, the forms without poles and without
periods on the Lagrangian subgroup off the points being zero. -/
theorem apply_connectionOperator_eq_zero_of_periods {c : PointedCurve S m}
    (hzero : letI := c.complexStructure.chartedSpace
      ∀ θ ∈ holomorphicForms S.surface.carrier,
        HasZeroPeriods S.surface θ (range c.point)ᶜ S.lagrangian → θ = 0)
    {l : S.points → D.Label} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion (fun _ => c) t V ℓ)
    (hσ : IsNormalisedConnectionAt c σ) {Φ : Module.Dual ℂ (StateSpace D l m)}
    (hΦ : Φ ∈ vacua D c l) (u : StateSpace D l m) :
    Φ (connectionOperator D l ℓ σ u) = 0 := by
  classical
  let := Classical.decEq (PointIndex S m)
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  have hC := c.complexStructure.hasRegularCharts
  have hs := c.complexStructure.contMDiffOn_chart
  have hVhol : ∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => coordinateDifferential (chartAt ℂ x) y (V y)) x := by
    intro x hx
    have he := chart_mem_atlas ℂ x
    have hxe := mem_chart_source ℂ x
    have hd := PointedCurve.differentiableAt_mfderiv_of_isMotion_const hV.1
      (IsManifold.chart_mem_maximalAtlas x)
      (contMDiffOn_symm_of_bijective (hs _ he) fun y hy =>
        bijective_coordinateDifferential_of_preservesAt
          (c.complexStructure.preservesAt_chart _ he y hy))
      (hs _ he) ((chartAt ℂ x).map_source hxe)
      (by rw [(chartAt ℂ x).left_inv hxe]; exact hx)
    refine ((mdifferentiableAt_iff_differentiableAt.2 hd).comp x
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) he hxe)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hxe] with y hy
    have hgen : ∀ z, z = y → coordinateDifferential (chartAt ℂ x) y (V y) =
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ x) z (V z) : ℂ) := by
      rintro z rfl
      rfl
    exact hgen _ ((chartAt ℂ x).left_inv hy)
  choose hpt η co hη hneg hco using hσ
  obtain ⟨base, T, hdata, hT⟩ := exists_isFieldData P hC hs hzero hVhol
    (fun i => isExpansionAtZero_of_isMotion_const hV i) hη
  have hΦ' : Φ ∈ (tupleRelations (fun i => D.rep (pointWeight D l i))
      P.expansions).dualAnnihilator := by
    rw [← conformalRelations_eq_tupleRelations]
    exact hΦ
  have h := Connection.apply_tupleOperator_eq_smul D.form_nondegenerate
    (Module.finBasis ℂ D.algebra)
    (fun i => D.rep (pointWeight D l i)) (fun i => D.isSmoothModule_rep _) (D.coxeter : ℂ)
    D.level_add_coxeter_ne_zero
    (fun i => exists_sugawaraOperator_apply_eq_zero D (pointWeight D l i)) hdata hneg
    (fun j k => by rw [hco j k]; simp only [hT]) hΦ' u
  rw [Fintype.card_fin] at h
  rw [connectionOperator, LinearMap.add_apply, map_add,
    motionOperator_eq_neg_tupleOperator, LinearMap.neg_apply, map_neg,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
  refine Eq.trans (congrArg (fun z => -z + _) h) ?_
  rw [LevelData.centralCharge]
  ring

/-- **A motion of a constant path acts by zero on the vacua.** -/
theorem connectionOperator_eq_zero_of_isMotion_const {c : PointedCurve S m} {l : S.points → D.Label}
    {t : ℝ} {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion (fun _ => c) t V ℓ)
    (hσ : IsNormalisedConnectionAt c σ) {Φ : Module.Dual ℂ (StateSpace D l m)}
    (hΦ : Φ ∈ vacua D c l) (u : StateSpace D l m) : Φ (connectionOperator D l ℓ σ u) = 0 :=
  apply_connectionOperator_eq_zero_of_periods
    (fun _ hθ h => eq_zero_of_hasZeroPeriods_compl c.complexStructure S.isIntegralLagrangian
      (finite_range _) hθ h) hV hσ hΦ u

end LevelVacua

end
