import Canon.Lemmas.Geometry.Manifold.JetBundle.Smooth
import Canon.Lemmas.Geometry.Manifold.ChartSlice
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The `1`-jets of functions on the line

The jet space `J^1(ℝ, ℝ)` has one chart, given by the identity charts of the line: the jet of `f`
at `x` has the coordinates `(x, f x, f' x)`, and the chart is a homeomorphism of `J^1(ℝ, ℝ)` with
its model, of dimension `3`. The jets with `f' x ≠ 0` form an open set and those with `f' x = 0`
a plane; both are slices of the chart, hence submanifolds. The jet prolongation of any function
is transverse to the first, and it is transverse to the second exactly when `f'' x ≠ 0` at every
`x` with `f' x = 0`.

## Main definitions

* `Manifold.JetSpace.lineChart`: the chart of `J^1(ℝ, ℝ)`.
* `Manifold.JetSpace.lineCoords`: the coordinates `(x, y, p)` of its model.
* `Manifold.JetSpace.lineDiffeomorph`: the diffeomorphism of `J^1(ℝ, ℝ)` with `ℝ³`.
* `Manifold.JetSpace.regularJets`, `Manifold.JetSpace.criticalJets`: the jets with slope `≠ 0`
  and with slope `0`, with their structures of charted space.
* `Manifold.JetSpace.lineStrataChartedSpace`: the two structures as one family.

## Main statements

* `Manifold.JetSpace.lineCoords_lineChart_jet`: the coordinates of the jet of `f` at `x`.
* `Manifold.JetSpace.isSmoothEmbedding_regularJets`,
  `Manifold.JetSpace.isSmoothEmbedding_criticalJets`: the two sets are submanifolds.
* `Manifold.JetSpace.hasMFDerivAt_jet_line`: the differential of a jet prolongation.
* `Manifold.JetSpace.isTransverse_jet_regularJets`,
  `Manifold.JetSpace.isTransverse_jet_criticalJets_iff`: transversality of a jet prolongation to
  them.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold.JetSpace

/-- The identity chart of the line belongs to its maximal atlas. -/
theorem refl_mem_maximalAtlas_real :
    OpenPartialHomeomorph.refl ℝ ∈ maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ :=
  chart_mem_maximalAtlas (0 : ℝ)

instance instNonemptyLine : Nonempty (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :=
  ⟨jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (ContMDiffMap.const 0) 0⟩

/-- The chart of `J^1(ℝ, ℝ)` given by the identity charts of the line. -/
def lineChart : OpenPartialHomeomorph (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) (Model ℝ ℝ 1) :=
  chart 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 refl_mem_maximalAtlas_real refl_mem_maximalAtlas_real

/-- The preferred chart of `J^1(ℝ, ℝ)` at every jet is the chart `lineChart`. -/
theorem chartAt_line (σ : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    chartAt (Model ℝ ℝ 1) σ = lineChart := rfl

/-- The chart of `J^1(ℝ, ℝ)` is defined on the whole jet space. -/
theorem lineChart_source : lineChart.source = univ := by
  refine eq_univ_of_forall fun σ => ?_
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 σ
  exact (jet_mem_chartSet_iff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x refl_mem_maximalAtlas_real
    refl_mem_maximalAtlas_real univ).2 ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- The chart of `J^1(ℝ, ℝ)` is onto its model. -/
theorem lineChart_target : lineChart.target = univ := by
  refine eq_univ_of_forall fun q => ?_
  change q ∈ chartTarget 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (OpenPartialHomeomorph.refl ℝ)
    (OpenPartialHomeomorph.refl ℝ) 1
  simp [chartTarget]

/-- The chart of `J^1(ℝ, ℝ)` belongs to the maximal atlas of the jet space. -/
theorem lineChart_mem_maximalAtlas :
    lineChart ∈ maximalAtlas 𝓘(ℝ, Model ℝ ℝ 1) ∞ (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :=
  mem_maximalAtlas_chart 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 _ _

/-- The slope of a point of the model of `J^1(ℝ, ℝ)`: the value at `1` of its term of
order `1`. -/
def slopeL : Model ℝ ℝ 1 →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ) ℝ fun _ => 1).comp
    ((symMultilinear ℝ ℝ 1).subtypeL.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun m : Fin 2 => symMultilinear ℝ ℝ m) 1).comp
        (ContinuousLinearMap.snd ℝ ℝ _)))

/-- The slope of a point of the model is the value at `1` of its term of order `1`. -/
theorem slopeL_apply (q : Model ℝ ℝ 1) : slopeL q = (q.2 1).1 fun _ => 1 := rfl

/-- The coordinates `(x, y, p)` of a point of the model of `J^1(ℝ, ℝ)`: the point, the value and
the slope. -/
def lineCoordsL : Model ℝ ℝ 1 →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod ((Model.valueL 1).prod slopeL)

/-- The coordinates of a point of the model are its base point, its value and its slope. -/
theorem lineCoordsL_apply (q : Model ℝ ℝ 1) :
    lineCoordsL q = (q.1, Model.value 1 q, slopeL q) := rfl

/-- The chart of `J^1(ℝ, ℝ)` takes the jet of `f` at `x` to the point with coordinates
`(x, f x, f' x)`. -/
theorem lineCoordsL_lineChart_jet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    lineCoordsL (lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)) = (x, f x, deriv f x) := by
  have hφ := refl_mem_maximalAtlas_real
  have h1 : (lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)).1 = x :=
    (coord_jet_fst 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f hφ hφ (mem_univ x) (mem_univ (f x))).trans (by simp)
  have h2 : Model.value 1 (lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)) = f x :=
    (value_coord_jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f hφ hφ (mem_univ x) (mem_univ (f x))).trans (by simp)
  have h3 := incl_coord_jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f hφ hφ (mem_univ x) (mem_univ (f x))
  have h4 := (Model.incl_snd 1 _ (1 : Fin 2)).symm.trans (congrFun (congrArg Prod.snd h3) 1)
  have h5 : slopeL (lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)) = deriv f x := by
    change ((coord 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (OpenPartialHomeomorph.refl ℝ) (OpenPartialHomeomorph.refl ℝ) 1
      (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)).2 1).1 (fun _ => 1) = deriv f x
    rw [h4]
    have hF : ((OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ, ℝ) ∘ f ∘
        ((OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ, ℝ)).symm) = f := by
      funext y; simp
    simp only [jetCoord, le_refl, if_true, hF, modelWithCornersSelf_coe, range_id]
    rw [iteratedFDerivWithin_one_apply uniqueDiffWithinAt_univ, fderivWithin_univ]
    have hx : (OpenPartialHomeomorph.refl ℝ).extend 𝓘(ℝ, ℝ) x = x := by simp
    rw [hx]
    rfl
  rw [lineCoordsL_apply, h1, h2, h5]

/-- A point of the model of `J^1(ℝ, ℝ)` is determined by its coordinates `(x, y, p)`. -/
theorem lineCoordsL_injective : Function.Injective lineCoordsL := by
  have key0 : ∀ B : ℝ [×0]→L[ℝ] ℝ, B 0 = 0 → B = 0 := fun B hB =>
    ContinuousMultilinearMap.ext fun v => by rw [Subsingleton.elim v 0]; exact hB
  have key1 : ∀ B : ℝ [×1]→L[ℝ] ℝ, (B fun _ => 1) = 0 → B = 0 := fun B hB =>
    ContinuousMultilinearMap.ext fun v => by
      have hv : v = fun i => v 0 • (1 : ℝ) := by
        funext i
        rw [Subsingleton.elim i 0, smul_eq_mul, mul_one]
      rw [hv, ContinuousMultilinearMap.map_smul_univ, hB, smul_zero]
      rfl
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [lineCoordsL_apply, Prod.mk_eq_zero, Prod.mk_eq_zero, Model.value_eq, slopeL_apply] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  exact Prod.ext h1 (funext (Fin.forall_fin_two.2
    ⟨Subtype.ext (key0 (q.2 0).1 h2), Subtype.ext (key1 (q.2 1).1 h3)⟩))

/-- Every triple `(x, y, p)` is the coordinates of a point of the model: of the jet at `x` of the
affine function `t ↦ y + p (t - x)`, read in the chart. -/
theorem lineCoordsL_surjective : Function.Surjective lineCoordsL := by
  rintro ⟨x, y, p⟩
  have hf : ContDiff ℝ ∞ fun t : ℝ => y + p * (t - x) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨_, hf.contMDiff⟩
  refine ⟨lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x), ?_⟩
  rw [lineCoordsL_lineChart_jet]
  simp [f]

instance instFiniteDimensionalModelLine : FiniteDimensional ℝ (Model ℝ ℝ 1) :=
  FiniteDimensional.of_injective (lineCoordsL : Model ℝ ℝ 1 →ₗ[ℝ] ℝ × ℝ × ℝ)
    lineCoordsL_injective

/-- The coordinates `(x, y, p)` of the model of `J^1(ℝ, ℝ)`, a linear isomorphism with `ℝ³`. -/
def lineCoords : Model ℝ ℝ 1 ≃L[ℝ] ℝ × ℝ × ℝ :=
  (LinearEquiv.ofBijective (lineCoordsL : Model ℝ ℝ 1 →ₗ[ℝ] ℝ × ℝ × ℝ)
    ⟨lineCoordsL_injective, lineCoordsL_surjective⟩).toContinuousLinearEquiv

/-- The linear isomorphism `lineCoords` takes a point of the model to its base point, its value
and its slope. -/
theorem lineCoords_apply (q : Model ℝ ℝ 1) :
    lineCoords q = (q.1, Model.value 1 q, slopeL q) := rfl

/-- The model of `J^1(ℝ, ℝ)` has dimension `3`. -/
theorem finrank_model_line : Module.finrank ℝ (Model ℝ ℝ 1) = 3 := by
  rw [lineCoords.toLinearEquiv.finrank_eq]
  simp

/-- The jet of `f` at `x` has the coordinates `(x, f x, f' x)`. -/
theorem lineCoords_lineChart_jet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    lineCoords (lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)) = (x, f x, deriv f x) :=
  lineCoordsL_lineChart_jet f x

/-- The slope of the jet of `f` at `x` is `f' x`. -/
theorem slopeL_lineChart_jet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    slopeL (lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x)) = deriv f x :=
  congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) (lineCoords_lineChart_jet f x)

/-- The point of the model with coordinates `(x, y, p)` has slope `p`. -/
theorem slopeL_lineCoords_symm (w : ℝ × ℝ × ℝ) : slopeL (lineCoords.symm w) = w.2.2 := by
  have h := lineCoords_apply (lineCoords.symm w)
  rw [lineCoords.apply_symm_apply] at h
  exact (congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) h).symm

/-- `J^1(ℝ, ℝ) ≅ ℝ³`: the diffeomorphism that takes the jet of `f` at `x` to `(x, f x, f' x)`. -/
def lineDiffeomorph : Diffeomorph 𝓘(ℝ, Model ℝ ℝ 1) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) (ℝ × ℝ × ℝ) ∞ where
  toFun σ := lineCoords (lineChart σ)
  invFun w := lineChart.symm (lineCoords.symm w)
  left_inv σ := by
    change lineChart.symm (lineCoords.symm (lineCoords (lineChart σ))) = σ
    rw [lineCoords.symm_apply_apply]
    exact lineChart.left_inv (lineChart_source ▸ mem_univ σ)
  right_inv w := by
    change lineCoords (lineChart (lineChart.symm (lineCoords.symm w))) = w
    rw [lineChart.right_inv (lineChart_target ▸ mem_univ _), lineCoords.apply_symm_apply]
  contMDiff_toFun := by
    have h := contMDiffOn_of_mem_maximalAtlas lineChart_mem_maximalAtlas
    rw [lineChart_source, contMDiffOn_univ] at h
    exact lineCoords.contDiff.contMDiff.comp h
  contMDiff_invFun := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas lineChart_mem_maximalAtlas
    rw [lineChart_target, contMDiffOn_univ] at h
    exact h.comp lineCoords.symm.contDiff.contMDiff

/-- The diffeomorphism of `J^1(ℝ, ℝ)` with `ℝ³` takes the jet of `f` at `x` to `(x, f x, f' x)`. -/
theorem lineDiffeomorph_jet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    lineDiffeomorph (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x) = (x, f x, deriv f x) :=
  lineCoords_lineChart_jet f x

/-- The third coordinate of a jet under the diffeomorphism with `ℝ³` is its slope. -/
theorem lineDiffeomorph_apply (σ : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    (lineDiffeomorph σ).2.2 = slopeL (lineChart σ) := rfl

/-! ### The jets of slope `0` -/

/-- The linear isomorphism of `ℝ² × ℝ` with the model of `J^1(ℝ, ℝ)`: `((x, y), p)` goes to the
point with coordinates `(x, y, p)`. -/
def criticalEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] Model ℝ ℝ 1 :=
  ((((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)).trans
      lineCoords.symm

/-- Under the isomorphism of the model with `ℝ² × ℝ` the last coordinate of a point is its slope. -/
theorem criticalEquiv_symm_snd (q : Model ℝ ℝ 1) : (criticalEquiv.symm q).2 = slopeL q := rfl

/-- Under the isomorphism of the model with `ℝ² × ℝ` the first two coordinates of a point are its
base point and its value. -/
theorem criticalEquiv_symm_fst (q : Model ℝ ℝ 1) :
    (criticalEquiv.symm q).1 = !₂[q.1, Model.value 1 q] := by
  ext i
  fin_cases i <;> rfl

/-- The critical jets: the `1`-jets of functions on the line with slope `0`, the slice
`p = 0` of the chart. -/
def criticalJets : Set (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :=
  chartSlice lineChart criticalEquiv univ

/-- A jet is critical exactly when its slope vanishes. -/
theorem mem_criticalJets_iff (σ : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    σ ∈ criticalJets ↔ slopeL (lineChart σ) = 0 := by
  simp [criticalJets, chartSlice, criticalEquiv_symm_snd]

/-- The jet of `f` at `x` is critical exactly when `f' x = 0`. -/
theorem jet_mem_criticalJets_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ criticalJets ↔ deriv f x = 0 := by
  rw [mem_criticalJets_iff, slopeL_lineChart_jet]

/-- The structure of charted space of the critical jets: one chart, the point and the value. -/
@[reducible]
def criticalChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) criticalJets :=
  chartSliceChartedSpace lineChart lineChart_source lineChart_target criticalEquiv isOpen_univ
    univ_nonempty

/-- The critical jets are a submanifold of `J^1(ℝ, ℝ)` of dimension `2`. -/
theorem isSmoothEmbedding_criticalJets :
    letI := criticalChartedSpace
    IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Model ℝ ℝ 1) ∞
      (Subtype.val : criticalJets → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :=
  isSmoothEmbedding_chartSlice lineChart_source lineChart_target lineChart_mem_maximalAtlas
    isOpen_univ univ_nonempty

/-! ### The jets of slope `≠ 0` -/

/-- A linear isomorphism of `ℝ³ × ℝ⁰` with the model of `J^1(ℝ, ℝ)`. -/
def regularEquiv : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] Model ℝ ℝ 1 :=
  (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 0))).trans
    (ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, finrank_model_line]))

/-- The coordinates of the jets of slope `≠ 0`. -/
def regularCoords : Set (EuclideanSpace ℝ (Fin 3)) := {u | slopeL (regularEquiv (u, 0)) ≠ 0}

/-- A point of the model has its coordinates in `regularCoords` exactly when its slope is not
zero. -/
theorem regularEquiv_symm_mem (q : Model ℝ ℝ 1) :
    (regularEquiv.symm q).1 ∈ regularCoords ↔ slopeL q ≠ 0 := by
  have h : ((regularEquiv.symm q).1, (0 : EuclideanSpace ℝ (Fin 0))) = regularEquiv.symm q :=
    Prod.ext rfl (Subsingleton.elim _ _)
  rw [regularCoords, mem_ofPred_eq, h, regularEquiv.apply_symm_apply]

/-- The coordinates of the jets of slope `≠ 0` form an open set. -/
theorem isOpen_regularCoords : IsOpen regularCoords :=
  isOpen_ne_fun (slopeL.continuous.comp (regularEquiv.continuous.comp
    (continuous_id.prodMk continuous_const))) continuous_const

/-- Some point has slope `≠ 0`: the one with coordinates `(0, 0, 1)`. -/
theorem regularCoords_nonempty : regularCoords.Nonempty :=
  ⟨(regularEquiv.symm (lineCoords.symm (0, 0, 1))).1, by
    rw [regularEquiv_symm_mem, slopeL_lineCoords_symm]; exact one_ne_zero⟩

/-- The regular jets: the `1`-jets of functions on the line with slope `≠ 0`, an open slice of
the chart. -/
def regularJets : Set (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :=
  chartSlice lineChart regularEquiv regularCoords

/-- A jet is regular exactly when its slope does not vanish. -/
theorem mem_regularJets_iff (σ : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    σ ∈ regularJets ↔ slopeL (lineChart σ) ≠ 0 := by
  rw [regularJets, chartSlice, mem_ofPred_eq, regularEquiv_symm_mem]
  exact and_iff_left (Subsingleton.elim _ _)

/-- The jet of `f` at `x` is regular exactly when `f' x ≠ 0`. -/
theorem jet_mem_regularJets_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ regularJets ↔ deriv f x ≠ 0 := by
  rw [mem_regularJets_iff, slopeL_lineChart_jet]

/-- The regular jets are the complement of the critical jets. -/
theorem regularJets_eq_compl : regularJets = criticalJetsᶜ := by
  ext σ
  rw [mem_regularJets_iff, mem_compl_iff, mem_criticalJets_iff]

/-- The regular jets are open in `J^1(ℝ, ℝ)`. -/
theorem isOpen_regularJets : IsOpen regularJets := by
  have hc : Continuous lineChart := by
    rw [← continuousOn_univ, ← lineChart_source]; exact lineChart.continuousOn
  have : regularJets = (fun σ => slopeL (lineChart σ)) ⁻¹' {0}ᶜ := by
    ext σ; rw [mem_regularJets_iff]; rfl
  rw [this]
  exact isOpen_compl_singleton.preimage (slopeL.continuous.comp hc)

/-- The structure of charted space of the regular jets: one chart. -/
@[reducible]
def regularChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) regularJets :=
  chartSliceChartedSpace lineChart lineChart_source lineChart_target regularEquiv
    isOpen_regularCoords regularCoords_nonempty

/-- The regular jets are a submanifold of `J^1(ℝ, ℝ)` of dimension `3`. -/
theorem isSmoothEmbedding_regularJets :
    letI := regularChartedSpace
    IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, Model ℝ ℝ 1) ∞
      (Subtype.val : regularJets → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) :=
  isSmoothEmbedding_chartSlice lineChart_source lineChart_target lineChart_mem_maximalAtlas
    isOpen_regularCoords regularCoords_nonempty

/-! ### The jet prolongation -/

/-- The differential at `x` of the jet prolongation `j¹f`, read in the chart: the vector with
coordinates `(1, f' x, f'' x)`. -/
def jetDerivL (f : ℝ → ℝ) (x : ℝ) : ℝ →L[ℝ] Model ℝ ℝ 1 :=
  (lineCoords.symm : ℝ × ℝ × ℝ →L[ℝ] Model ℝ ℝ 1).comp
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((1 : ℝ), deriv f x, deriv (deriv f) x))

/-- The slope of the vector `jetDerivL f x t` is `t * f'' x`. -/
theorem slopeL_jetDerivL (f : ℝ → ℝ) (x t : ℝ) :
    slopeL (jetDerivL f x t) = t * deriv (deriv f) x := by
  simp [jetDerivL, slopeL_lineCoords_symm]

/-- The jet prolongation `j¹f : ℝ → J^1(ℝ, ℝ)` of a smooth function has the differential
`(1, f' x, f'' x)` at `x`. -/
theorem hasMFDerivAt_jet_line (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model ℝ ℝ 1) (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f) x (jetDerivL f x) := by
  refine hasMFDerivAt_of_hasFDerivAt_chart_comp lineChart_source chartAt_line ?_
  have hf : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  have hf' := contDiff_infty_iff_deriv.1 hf
  have hf'' := contDiff_infty_iff_deriv.1 hf'.2
  have hγ : HasDerivAt (fun y : ℝ => (y, f y, deriv f y))
      ((1 : ℝ), deriv f x, deriv (deriv f) x) x :=
    (hasDerivAt_id x).prodMk ((hf'.1 x).hasDerivAt.prodMk (hf''.1 x).hasDerivAt)
  have he : (fun y => lineChart (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f y)) =
      fun y => lineCoords.symm (y, f y, deriv f y) := by
    funext y
    rw [← lineCoords_lineChart_jet f y, lineCoords.symm_apply_apply]
  rw [he]
  exact (lineCoords.symm : ℝ × ℝ × ℝ →L[ℝ] Model ℝ ℝ 1).hasFDerivAt.comp x hγ.hasFDerivAt

/-- The line spanned by `L 1` and the kernel of a nonzero linear form `ℓ` span the space exactly
when `ℓ (L 1) ≠ 0`. -/
theorem range_sup_ker_eq_top_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (L : ℝ →ₗ[ℝ] V)
    (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    LinearMap.range L ⊔ LinearMap.ker ℓ = ⊤ ↔ ℓ (L 1) ≠ 0 := by
  constructor
  · intro h h0
    refine hℓ (LinearMap.ker_eq_top.1 (top_unique (h.symm.le.trans (sup_le ?_ le_rfl))))
    rintro _ ⟨t, rfl⟩
    have ht : L t = t • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.mem_ker, ht, map_smul, h0, smul_zero]
  · intro h
    refine eq_top_iff.2 fun w _ => ?_
    have hw : w = L (ℓ w / ℓ (L 1)) + (w - L (ℓ w / ℓ (L 1))) := by abel
    rw [hw]
    refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
    have ht : L (ℓ w / ℓ (L 1)) = (ℓ w / ℓ (L 1)) • L 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.mem_ker, map_sub, ht, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

/-- In the model of `J^1(ℝ, ℝ)` the plane of the critical jets, the image of `ℝ² × 0`, is the
kernel of the slope. -/
theorem map_criticalEquiv_range_inl :
    Submodule.map (criticalEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] Model ℝ ℝ 1)
      (LinearMap.range (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) =
      LinearMap.ker (slopeL : Model ℝ ℝ 1 →ₗ[ℝ] ℝ) := by
  ext q
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    change slopeL (criticalEquiv (u, 0)) = 0
    rw [← criticalEquiv_symm_snd, criticalEquiv.symm_apply_apply]
  · intro hq
    refine ⟨criticalEquiv.symm q, ⟨(criticalEquiv.symm q).1, Prod.ext rfl ?_⟩,
      criticalEquiv.apply_symm_apply q⟩
    exact (criticalEquiv_symm_snd q).trans hq |>.symm

/-- The jet prolongation `j¹f` of a smooth function on the line is transverse to the critical
jets exactly when `f'' x ≠ 0` at every `x` with `f' x = 0`. -/
theorem isTransverse_jet_criticalJets_iff (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    letI := criticalChartedSpace
    IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, Model ℝ ℝ 1) (𝓡 2) (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f)
      (Subtype.val : criticalJets → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) ↔
      ∀ x, deriv f x = 0 → deriv (deriv f) x ≠ 0 := by
  have hℓ : (slopeL : Model ℝ ℝ 1 →ₗ[ℝ] ℝ) ≠ 0 := fun h => by
    have h1 := slopeL_lineCoords_symm (0, 0, 1)
    have h2 : slopeL (lineCoords.symm (0, 0, 1)) = 0 := LinearMap.congr_fun h _
    rw [h2] at h1
    exact zero_ne_one h1
  refine (isTransverse_chartSlice_iff (A := criticalEquiv) 𝓘(ℝ, ℝ) lineChart_source
    lineChart_target chartAt_line isOpen_univ univ_nonempty
    fun x => (hasMFDerivAt_jet_line f x).mdifferentiableAt).trans (forall_congr' fun x => ?_)
  change jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x ∈ criticalJets → _ ↔ _
  rw [jet_mem_criticalJets_iff, (hasMFDerivAt_jet_line f x).mfderiv, map_criticalEquiv_range_inl]
  refine imp_congr_right fun _ => ?_
  have key := range_sup_ker_eq_top_iff (jetDerivL f x : ℝ →ₗ[ℝ] Model ℝ ℝ 1) _ hℓ
  have h1 : (slopeL : Model ℝ ℝ 1 →ₗ[ℝ] ℝ) ((jetDerivL f x : ℝ →ₗ[ℝ] Model ℝ ℝ 1) 1) =
      deriv (deriv f) x := (slopeL_jetDerivL f x 1).trans (one_mul _)
  rw [h1] at key
  exact key

/-- The jet prolongation `j¹f` of a smooth function on the line is transverse to the regular
jets, an open set. -/
theorem isTransverse_jet_regularJets (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    letI := regularChartedSpace
    IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, Model ℝ ℝ 1) (𝓡 3) (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f)
      (Subtype.val : regularJets → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) := by
  refine (isTransverse_chartSlice_iff (A := regularEquiv) 𝓘(ℝ, ℝ) lineChart_source
    lineChart_target chartAt_line isOpen_regularCoords regularCoords_nonempty
    fun x => (hasMFDerivAt_jet_line f x).mdifferentiableAt).2 fun x _ => ?_
  refine eq_top_iff.2 fun q _ => Submodule.mem_sup_right ?_
  refine ⟨regularEquiv.symm q, ⟨(regularEquiv.symm q).1, Prod.ext rfl (Subsingleton.elim _ _)⟩,
    regularEquiv.apply_symm_apply q⟩

/-! ### The two strata -/

/-- The regular jets are the jets `j¹f(x)` with `f' x ≠ 0`. -/
theorem regularJets_eq : regularJets = {σ | ∃ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x = σ ∧ deriv f x ≠ 0} := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 σ
    exact ⟨f, x, rfl, (jet_mem_regularJets_iff f x).1 hσ⟩
  · rintro ⟨f, x, rfl, h⟩
    exact (jet_mem_regularJets_iff f x).2 h

/-- The critical jets are the jets `j¹f(x)` with `f' x = 0`. -/
theorem criticalJets_eq : criticalJets = {σ | ∃ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ),
    jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f x = σ ∧ deriv f x = 0} := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 σ
    exact ⟨f, x, rfl, (jet_mem_criticalJets_iff f x).1 hσ⟩
  · rintro ⟨f, x, rfl, h⟩
    exact (jet_mem_criticalJets_iff f x).2 h

section Strata

variable {S : Fin 2 → Set (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1)}

/-- The structures of charted space of a pair of sets of jets, the first the regular jets and the
second the critical jets: their dimensions are `3` and `2`. -/
@[reducible]
def lineStrataChartedSpace (h : S = ![regularJets, criticalJets]) :
    ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (![3, 2] i))) (S i)
  | 0 => h ▸ regularChartedSpace
  | 1 => h ▸ criticalChartedSpace

/-- The regular jets and the critical jets are submanifolds of `J^1(ℝ, ℝ)`. -/
theorem isSmoothEmbedding_lineStrata (h : S = ![regularJets, criticalJets]) (i : Fin 2) :
    letI := lineStrataChartedSpace h i
    IsSmoothEmbedding (𝓡 (![3, 2] i)) 𝓘(ℝ, Model ℝ ℝ 1) ∞
      (Subtype.val : S i → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) := by
  subst h
  fin_cases i
  · exact isSmoothEmbedding_regularJets
  · exact isSmoothEmbedding_criticalJets

/-- The regular jets and the critical jets are disjoint. -/
theorem pairwise_disjoint_lineStrata (h : S = ![regularJets, criticalJets]) :
    Pairwise fun i j => Disjoint (S i) (S j) := by
  subst h
  have h : Disjoint regularJets criticalJets := by
    rw [regularJets_eq_compl]; exact disjoint_compl_left
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h
  · exact h.symm
  · exact absurd rfl hij

/-- Every jet is regular or critical. -/
theorem iUnion_lineStrata (h : S = ![regularJets, criticalJets]) : ⋃ i, S i = univ := by
  subst h
  refine eq_univ_of_forall fun σ => mem_iUnion.2 ?_
  by_cases hσ : σ ∈ criticalJets
  · exact ⟨1, hσ⟩
  · exact ⟨0, by
      rw [show (![regularJets, criticalJets] : Fin 2 → Set _) 0 = regularJets from rfl,
        regularJets_eq_compl]
      exact hσ⟩

/-- The jet prolongation `j¹f` of a smooth function on the line is transverse to the regular
jets. -/
theorem isTransverse_jet_lineStrata_zero (h : S = ![regularJets, criticalJets])
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    letI := lineStrataChartedSpace h 0
    IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, Model ℝ ℝ 1) (𝓡 (![3, 2] 0)) (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f)
      (Subtype.val : S 0 → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) := by
  subst h
  exact isTransverse_jet_regularJets f

/-- The tangent space of the regular jets at each of their points is the tangent space of
`J^1(ℝ, ℝ)`: the differential of their inclusion is onto. -/
theorem surjective_mfderiv_val_lineStrata_zero (h : S = ![regularJets, criticalJets]) (p : S 0) :
    letI := lineStrataChartedSpace h 0
    Function.Surjective (mfderiv (𝓡 (![3, 2] 0)) 𝓘(ℝ, Model ℝ ℝ 1)
      (Subtype.val : S 0 → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1) p) := by
  subst h
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (chartSlice lineChart regularEquiv regularCoords) := regularChartedSpace
  have hd := (hasMFDerivAt_chartSlice_val (A := regularEquiv) lineChart_source lineChart_target
    chartAt_line isOpen_regularCoords regularCoords_nonempty p).mfderiv
  intro (q : Model ℝ ℝ 1)
  refine ⟨(regularEquiv.symm q).1, ?_⟩
  have h2 : ((regularEquiv.symm q).1, (0 : EuclideanSpace ℝ (Fin 0))) = regularEquiv.symm q :=
    Prod.ext rfl (Subsingleton.elim _ _)
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Model ℝ ℝ 1 =>
    L (regularEquiv.symm q).1) hd).trans ?_
  change regularEquiv ((regularEquiv.symm q).1, 0) = q
  rw [h2, regularEquiv.apply_symm_apply]

/-- In the coordinates of `J^1(ℝ, ℝ)` the differential of the jet prolongation `j¹f` at `x` takes
`1` to `(1, f' x, f'' x)`. -/
theorem lineCoords_mfderiv_jet (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) :
    lineCoords (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model ℝ ℝ 1) (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f) x (1 : ℝ)) =
      (1, deriv f x, deriv (deriv f) x) := by
  rw [(hasMFDerivAt_jet_line f x).mfderiv]
  change lineCoords (lineCoords.symm ((1 : ℝ) • ((1 : ℝ), deriv f x, deriv (deriv f) x))) = _
  rw [lineCoords.apply_symm_apply, one_smul]

/-- The jet prolongation `j¹f` of a smooth function on the line is transverse to the regular
jets and to the critical jets exactly when `f'' x ≠ 0` at every `x` with `f' x = 0`. -/
theorem forall_isTransverse_jet_lineStrata_iff (h : S = ![regularJets, criticalJets])
    (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :
    (∀ i, letI := lineStrataChartedSpace h i
      IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, Model ℝ ℝ 1) (𝓡 (![3, 2] i)) (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f)
        (Subtype.val : S i → JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 1)) ↔
      ∀ x, deriv f x = 0 → deriv (deriv f) x ≠ 0 := by
  subst h
  rw [Fin.forall_fin_two]
  exact (and_iff_right (isTransverse_jet_regularJets f)).trans
    (isTransverse_jet_criticalJets_iff f)

end Strata

end Manifold.JetSpace
