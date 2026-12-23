/-
Charts of a product charted over the half-space: extended charts, changes of coordinates and
differentials.
-/
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Charts of a product charted over the half-space

A space `P` charted over `[0, ∞) × ℝᵐ`, such as `[0, 1] × Y` for a manifold `Y` of dimension
`m`, is charted over the half-space of dimension `m + 1` as `Manifold.ProdOverHalfSpace m P`:
its charts are those of `P` followed by `(t, v) ↦ (t, v 0, …, v (m - 1))`.  This file computes
with these charts.

* `Manifold.ProdOverHalfSpace.modelEquiv m`: the linear isomorphism
  `(a, u) ↦ (a 0, u 0, …, u (m - 1))` from `ℝ¹ × ℝᵐ` to `ℝᵐ⁺¹`.
* `Manifold.ProdOverHalfSpace.extChartAt_apply`: an extended chart of `ProdOverHalfSpace m P`
  is the extended chart of `P` followed by `modelEquiv m`.
* `Manifold.ProdOverHalfSpace.tangentCoordChange_eq`: the changes of coordinates of the tangent
  bundle are those of `P`, conjugated by `modelEquiv m`.
* `Manifold.ProdOverHalfSpace.hasMFDerivAt_ofProd`, `hasMFDerivAt_toProd`: the differential of
  the identity map from `P` is `modelEquiv m`, and that of its inverse is the inverse.
* `Manifold.ProdOverHalfSpace.transChart_mem_maximalAtlas`: a chart of the smooth structure of
  `P`, followed by the identification of the models, is a chart of the smooth structure of
  `ProdOverHalfSpace m P`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold.ProdOverHalfSpace

/-- The linear isomorphism `ℝ¹ × ℝᵐ ≃ ℝᵐ⁺¹` that puts the coordinate of the line first:
`(a, u) ↦ (a 0, u 0, …, u (m - 1))`. -/
def modelEquiv (m : ℕ) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.cons (p.1 0) p.2.ofLp)
      invFun := fun x => (WithLp.toLp 2 fun _ => x 0, WithLp.toLp 2 (Fin.tail x.ofLp))
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => Prod.ext (by ext i; simp [Subsingleton.elim i 0]) (by simp)
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail] }

/-- The first coordinate of `modelEquiv m (a, u)` is the coordinate of `a`. -/
@[simp]
theorem modelEquiv_apply_zero (m : ℕ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) : modelEquiv m p 0 = p.1 0 :=
  rfl

/-- The later coordinates of `modelEquiv m (a, u)` are those of `u`. -/
@[simp]
theorem modelEquiv_apply_succ (m : ℕ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    modelEquiv m p j.succ = p.2 j :=
  rfl

variable {m : ℕ} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) P]

/-- The point of `P` underlying a point of `ProdOverHalfSpace m P`. -/
abbrev toProd (p : ProdOverHalfSpace m P) : P :=
  (ModelChange.equiv _ P _).symm p

/-- The point of `ProdOverHalfSpace m P` given by a point of `P`. -/
abbrev ofProd (p : P) : ProdOverHalfSpace m P :=
  ModelChange.equiv _ P _ p

/-- An extended chart of `ProdOverHalfSpace m P` is the extended chart of `P` followed by
`modelEquiv m`. -/
theorem extChartAt_apply (p q : ProdOverHalfSpace m P) :
    extChartAt (𝓡∂ (m + 1)) p q =
      modelEquiv m (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p) (toProd q)) :=
  rfl

/-- The inverse of `halfSpaceProdHomeomorph m` after the inverse of the model of the
half-space is the inverse of the product model after the inverse of `modelEquiv m`. -/
theorem symm_model_symm (z : EuclideanSpace ℝ (Fin (m + 1))) :
    (halfSpaceProdHomeomorph m).symm ((𝓡∂ (m + 1)).symm z) =
      ((𝓡∂ 1).prod (𝓡 m)).symm ((modelEquiv m).symm z) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext i
    simp [halfSpaceProdHomeomorph, modelEquiv, modelWithCornersEuclideanHalfSpace,
      Subsingleton.elim i 0]
  · ext j
    simp [halfSpaceProdHomeomorph, modelEquiv, modelWithCornersEuclideanHalfSpace, Fin.tail]

/-- The inverse of an extended chart of `ProdOverHalfSpace m P` is the inverse of `modelEquiv m`
followed by the inverse of the extended chart of `P`. -/
theorem extChartAt_symm_apply (p : ProdOverHalfSpace m P) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    toProd ((extChartAt (𝓡∂ (m + 1)) p).symm z) =
      (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p)).symm ((modelEquiv m).symm z) := by
  change (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) (toProd p)).symm
      ((halfSpaceProdHomeomorph m).symm ((𝓡∂ (m + 1)).symm z)) = _
  rw [symm_model_symm]
  rfl

/-- The extended charts of `ProdOverHalfSpace m P` have the domains of those of `P`. -/
theorem mem_extChartAt_source_iff (p q : ProdOverHalfSpace m P) :
    q ∈ (extChartAt (𝓡∂ (m + 1)) p).source ↔
      toProd q ∈ (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p)).source := by
  rw [_root_.extChartAt_source, _root_.extChartAt_source]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- The model of the half-space has the range of the product model, carried over by
`modelEquiv m`. -/
theorem range_model :
    range (𝓡∂ (m + 1)) = (modelEquiv m).symm ⁻¹' range ((𝓡∂ 1).prod (𝓡 m)) := by
  ext z
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace,
    range_modelWithCornersEuclideanHalfSpace]
  simp [modelEquiv]

/-- The changes of coordinates of the tangent bundle of `ProdOverHalfSpace m P` are those of
`P`, conjugated by `modelEquiv m`. -/
theorem tangentCoordChange_eq [IsManifold ((𝓡∂ 1).prod (𝓡 m)) 1 P]
    (p q z : ProdOverHalfSpace m P)
    (hz : toProd z ∈ (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p)).source ∩
      (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd q)).source) :
    tangentCoordChange (𝓡∂ (m + 1)) p q z =
      ((modelEquiv m : _ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))).comp
        (tangentCoordChange ((𝓡∂ 1).prod (𝓡 m)) (toProd p) (toProd q) (toProd z))).comp
        ((modelEquiv m).symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _) := by
  rw [tangentCoordChange_def]
  have h1 := hasFDerivWithinAt_tangentCoordChange (I := (𝓡∂ 1).prod (𝓡 m)) hz
  have hfun : (extChartAt (𝓡∂ (m + 1)) q ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) =
      modelEquiv m ∘ (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd q) ∘
        (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p)).symm) ∘ (modelEquiv m).symm := by
    funext w
    simp only [Function.comp_apply, extChartAt_apply, extChartAt_symm_apply]
  have hpt : (modelEquiv m).symm (extChartAt (𝓡∂ (m + 1)) p z) =
      extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p) (toProd z) := by
    rw [extChartAt_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h2 : HasFDerivWithinAt ((extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd q) ∘
      (extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p)).symm) ∘ (modelEquiv m).symm)
      ((tangentCoordChange ((𝓡∂ 1).prod (𝓡 m)) (toProd p) (toProd q) (toProd z)).comp
        ((modelEquiv m).symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _))
      (range (𝓡∂ (m + 1))) (extChartAt (𝓡∂ (m + 1)) p z) := by
    refine HasFDerivWithinAt.comp _ (by rw [hpt]; exact h1)
      (modelEquiv m).symm.hasFDerivWithinAt ?_
    rw [range_model]
    exact mapsTo_preimage _ _
  have h3 := (modelEquiv m).hasFDerivAt.comp_hasFDerivWithinAt
    (extChartAt (𝓡∂ (m + 1)) p z) h2
  rw [hfun]
  exact h3.fderivWithin ((𝓡∂ (m + 1)).uniqueDiffOn _ (mem_range_self _))

/-- The differential of the identity map from `P` to `ProdOverHalfSpace m P` is
`modelEquiv m`. -/
theorem hasMFDerivAt_ofProd (p : P) :
    HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (ofProd : P → ProdOverHalfSpace m P) p
      (modelEquiv m).toContinuousLinearMap := by
  refine ⟨(ModelChange.homeomorph _ P _).continuous.continuousAt, ?_⟩
  have h : HasFDerivWithinAt (modelEquiv m) (modelEquiv m).toContinuousLinearMap
      (range ((𝓡∂ 1).prod (𝓡 m))) (extChartAt ((𝓡∂ 1).prod (𝓡 m)) p p) :=
    (modelEquiv m).hasFDerivWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := (𝓡∂ 1).prod (𝓡 m)) p] with u hu
    change extChartAt (𝓡∂ (m + 1)) (ofProd p)
      (ofProd ((extChartAt ((𝓡∂ 1).prod (𝓡 m)) p).symm u)) = modelEquiv m u
    rw [extChartAt_apply]
    exact congrArg _ ((extChartAt ((𝓡∂ 1).prod (𝓡 m)) p).right_inv hu)
  · change extChartAt (𝓡∂ (m + 1)) (ofProd p)
      (ofProd ((extChartAt ((𝓡∂ 1).prod (𝓡 m)) p).symm
        (extChartAt ((𝓡∂ 1).prod (𝓡 m)) p p))) = modelEquiv m _
    rw [extChartAt_apply]
    exact congrArg _ ((extChartAt ((𝓡∂ 1).prod (𝓡 m)) p).right_inv
      (mem_extChartAt_target p))

/-- The differential of the identity map from `ProdOverHalfSpace m P` to `P` is the inverse of
`modelEquiv m`. -/
theorem hasMFDerivAt_toProd (p : ProdOverHalfSpace m P) :
    HasMFDerivAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) (toProd : ProdOverHalfSpace m P → P) p
      (modelEquiv m).symm.toContinuousLinearMap := by
  refine ⟨(ModelChange.homeomorph _ P _).symm.continuous.continuousAt, ?_⟩
  have h : HasFDerivWithinAt (modelEquiv m).symm (modelEquiv m).symm.toContinuousLinearMap
      (range (𝓡∂ (m + 1))) (extChartAt (𝓡∂ (m + 1)) p p) :=
    (modelEquiv m).symm.hasFDerivWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (m + 1)) p] with u hu
    change extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p)
      (toProd ((extChartAt (𝓡∂ (m + 1)) p).symm u)) = (modelEquiv m).symm u
    have h1 := extChartAt_apply p ((extChartAt (𝓡∂ (m + 1)) p).symm u)
    rw [(extChartAt (𝓡∂ (m + 1)) p).right_inv hu] at h1
    rw [ContinuousLinearEquiv.eq_symm_apply]
    exact h1.symm
  · change extChartAt ((𝓡∂ 1).prod (𝓡 m)) (toProd p)
      (toProd ((extChartAt (𝓡∂ (m + 1)) p).symm (extChartAt (𝓡∂ (m + 1)) p p))) =
        (modelEquiv m).symm _
    have h1 := extChartAt_apply p
      ((extChartAt (𝓡∂ (m + 1)) p).symm (extChartAt (𝓡∂ (m + 1)) p p))
    rw [(extChartAt (𝓡∂ (m + 1)) p).right_inv (mem_extChartAt_target p)] at h1
    rw [ContinuousLinearEquiv.eq_symm_apply]
    exact h1.symm

/-- A chart of `P`, followed by `halfSpaceProdHomeomorph m`, as a chart of
`ProdOverHalfSpace m P`. -/
def transChart (e : OpenPartialHomeomorph P (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin m)))) :
    OpenPartialHomeomorph (ProdOverHalfSpace m P) (EuclideanHalfSpace (m + 1)) :=
  e ≫ₕ (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph

/-- The domain of `transChart e` is the domain of `e`. -/
theorem mem_transChart_source (e : OpenPartialHomeomorph P (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin m)))) (p : ProdOverHalfSpace m P) :
    p ∈ (transChart e).source ↔ toProd p ∈ e.source :=
  ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- The value of `transChart e` is the value of `e`, carried to the half-space. -/
theorem transChart_apply (e : OpenPartialHomeomorph P (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin m)))) (p : ProdOverHalfSpace m P) :
    transChart e p = halfSpaceProdHomeomorph m (e (toProd p)) :=
  rfl

/-- A chart of the `C^n` structure of `P`, followed by `halfSpaceProdHomeomorph m`, is a chart
of the `C^n` structure of `ProdOverHalfSpace m P`. -/
theorem transChart_mem_maximalAtlas {n : WithTop ℕ∞} [IsManifold ((𝓡∂ 1).prod (𝓡 m)) n P]
    {e : OpenPartialHomeomorph P (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m)))}
    (he : e ∈ IsManifold.maximalAtlas ((𝓡∂ 1).prod (𝓡 m)) n P) :
    transChart e ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) n (ProdOverHalfSpace m P) := by
  rw [IsManifold.maximalAtlas, mem_maximalAtlas_iff]
  rintro e' ⟨e₁, he₁, rfl⟩
  have h1 := (contDiffGroupoid n ((𝓡∂ 1).prod (𝓡 m))).compatible_of_mem_maximalAtlas he
    ((contDiffGroupoid n ((𝓡∂ 1).prod (𝓡 m))).subset_maximalAtlas he₁)
  have h2 := (contDiffGroupoid n ((𝓡∂ 1).prod (𝓡 m))).compatible_of_mem_maximalAtlas
    ((contDiffGroupoid n ((𝓡∂ 1).prod (𝓡 m))).subset_maximalAtlas he₁) he
  constructor
  · have := ModelChange.conj_mem_contDiffGroupoid (I' := 𝓡∂ (m + 1))
      (ψ := (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph)
      (contMDiffOn_halfSpaceProdHomeomorph m n _) (contMDiffOn_halfSpaceProdHomeomorph_symm m n _)
      h1
    rwa [← ModelChange.trans_symm_trans_trans] at this
  · have := ModelChange.conj_mem_contDiffGroupoid (I' := 𝓡∂ (m + 1))
      (ψ := (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph)
      (contMDiffOn_halfSpaceProdHomeomorph m n _) (contMDiffOn_halfSpaceProdHomeomorph_symm m n _)
      h2
    rwa [← ModelChange.trans_symm_trans_trans] at this

end Manifold.ProdOverHalfSpace
