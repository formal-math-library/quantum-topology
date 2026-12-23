/-
The models of the products of manifolds of dimensions zero, one and two with a closed manifold.
-/
import Canon.Manifold.ModelChangeEuclidean

/-!
# Models of products with a closed manifold

A product of a manifold of dimension zero with a manifold modelled on `ℝ^k` is modelled on `ℝ^k`,
and the product of a 2-manifold with corners, modelled on `[0, ∞) × [0, ∞)`, with such a manifold
is modelled on `[0, ∞) × ([0, ∞) × ℝ^(k-1))`.  The identifications of the model spaces are smooth
in both directions.

## Main definitions

* `HandleCalculus.ClosedFactor.pointsProdModel k`: `ℝ^0 × ℝ^k ≃ ℝ^k`.
* `HandleCalculus.ClosedFactor.squareProdModel k`: `([0, ∞) × [0, ∞)) × ℝ^k ≃ [0, ∞) × ([0, ∞) ×
    ℝ^k)`, the second
  factor read as the half-space of dimension `k + 1`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace HandleCalculus.ClosedFactor

open Manifold

/-- The projection `ℝ^0 × ℝ^k ≃ ℝ^k`. -/
def pointsProdModel (k : ℕ) :
    ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin k)) ≃ₜ
      EuclideanSpace ℝ (Fin k) where
  toFun p := p.2
  invFun v := (0, v)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_const.prodMk continuous_id

/-- The projection `ℝ^0 × ℝ^k ≃ ℝ^k` is smooth. -/
theorem contMDiffOn_pointsProdModel (k : ℕ) (n : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin k)))) :
    ContMDiffOn ((𝓡 0).prod (𝓡 k)) (𝓡 k) n (pointsProdModel k) s :=
  contMDiffOn_of_model_eq (U := univ) (Φ := Prod.snd)
    (pointsProdModel k).continuous.continuousOn contDiff_snd.contDiffOn (subset_univ _)
    fun _ _ => rfl

/-- The inverse of the projection `ℝ^0 × ℝ^k ≃ ℝ^k` is smooth. -/
theorem contMDiffOn_pointsProdModel_symm (k : ℕ) (n : WithTop ℕ∞)
    (s : Set (EuclideanSpace ℝ (Fin k))) :
    ContMDiffOn (𝓡 k) ((𝓡 0).prod (𝓡 k)) n (pointsProdModel k).symm s :=
  contMDiffOn_of_model_eq (U := univ)
    (Φ := fun v : EuclideanSpace ℝ (Fin k) => ((0 : EuclideanSpace ℝ (Fin 0)), v))
    (pointsProdModel k).symm.continuous.continuousOn (contDiff_const.prodMk contDiff_id).contDiffOn
    (subset_univ _) fun _ _ => rfl

/-- The hypothesis of `ModelChange` for `pointsProdModel k`, which is defined everywhere. -/
theorem chartAt_mem_source_pointsProdModel (k : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin k))) P] (x : P) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin k))) x x ∈
      (pointsProdModel k).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A space charted over `ℝ^0 × ℝ^k`, charted instead over `ℝ^k`. -/
abbrev PointsProdOverEuclidean (k : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin k))) P] : Type _ :=
  ModelChange (pointsProdModel k).toOpenPartialHomeomorph P
    (chartAt_mem_source_pointsProdModel k P)

namespace PointsProdOverEuclidean

variable (k : ℕ) (P : Type*) [TopologicalSpace P]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin k))) P]

instance instIsManifold {n : WithTop ℕ∞} [IsManifold ((𝓡 0).prod (𝓡 k)) n P] :
    IsManifold (𝓡 k) n (PointsProdOverEuclidean k P) :=
  ModelChange.isManifold ((𝓡 0).prod (𝓡 k)) (𝓡 k)
    (ψ := (pointsProdModel k).toOpenPartialHomeomorph)
    (contMDiffOn_pointsProdModel k n _) (contMDiffOn_pointsProdModel_symm k n _) P _

/-- The identity of `P`, as a diffeomorphism onto `PointsProdOverEuclidean k P`. -/
def diffeomorph (n : WithTop ℕ∞) [IsManifold ((𝓡 0).prod (𝓡 k)) n P] :
    P ≃ₘ^n⟮(𝓡 0).prod (𝓡 k), 𝓡 k⟯ PointsProdOverEuclidean k P :=
  ModelChange.diffeomorph ((𝓡 0).prod (𝓡 k)) (𝓡 k)
    (ψ := (pointsProdModel k).toOpenPartialHomeomorph)
    (contMDiffOn_pointsProdModel k n _) (contMDiffOn_pointsProdModel_symm k n _) P _

end PointsProdOverEuclidean

/-- The identification of `([0, ∞) × [0, ∞)) × ℝ^k` with `[0, ∞) × ([0, ∞) × ℝ^k)`, the second
factor read as the half-space of dimension `k + 1`. -/
def squareProdModel (k : ℕ) :
    ModelProd (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1)))
        (EuclideanSpace ℝ (Fin k)) ≃ₜ
      ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (k + 1)) :=
  (Homeomorph.prodAssoc (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1))
    (EuclideanSpace ℝ (Fin k))).trans
    ((Homeomorph.refl (EuclideanHalfSpace 1)).prodCongr (halfSpaceProdHomeomorph k))

/-- The identification of the two models with a factor `ℝ^k` is smooth. -/
theorem contMDiffOn_squareProdModel (k : ℕ) (n : WithTop ℕ∞)
    (s : Set (ModelProd (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1)))
      (EuclideanSpace ℝ (Fin k)))) :
    ContMDiffOn (((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)) ((𝓡∂ 1).prod (𝓡∂ (k + 1))) n
      (squareProdModel k) s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (0 + 1))) ×
        EuclideanSpace ℝ (Fin k) =>
      (p.1.1, WithLp.toLp 2 (Fin.cons (p.1.2.ofLp 0) p.2.ofLp : Fin (k + 1) → ℝ)))
    (squareProdModel k).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_piLp' 2 fun i => ?_)).contDiffOn
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact (contDiff_piLp_apply 2 (i := (0 : Fin (0 + 1)))).comp (contDiff_snd.comp contDiff_fst)
  · simp only [Fin.cons_succ]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

/-- The inverse of the identification of the two models with a factor `ℝ^k` is smooth. -/
theorem contMDiffOn_squareProdModel_symm (k : ℕ) (n : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (k + 1)))) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (k + 1))) (((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)) n
      (squareProdModel k).symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (k + 1)) =>
      ((q.1, (WithLp.toLp 2 fun _ => q.2.ofLp 0 : EuclideanSpace ℝ (Fin (0 + 1)))),
        (WithLp.toLp 2 (Fin.tail q.2.ofLp) : EuclideanSpace ℝ (Fin k))))
    (squareProdModel k).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ((contDiff_fst.prodMk ?_).prodMk ?_).contDiffOn
  · exact contDiff_piLp' 2 fun _ =>
      (contDiff_piLp_apply 2 (i := (0 : Fin (k + 1)))).comp contDiff_snd
  · exact contDiff_piLp' 2 fun j =>
      (contDiff_piLp_apply 2 (i := j.succ)).comp contDiff_snd

/-- The hypothesis of `ModelChange` for `squareProdModel k`, which is defined everywhere. -/
theorem chartAt_mem_source_squareProdModel (k : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1)))
      (EuclideanSpace ℝ (Fin k))) P] (x : P) :
    chartAt (ModelProd (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1)))
        (EuclideanSpace ℝ (Fin k))) x x ∈
      (squareProdModel k).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A space charted over `([0, ∞) × [0, ∞)) × ℝ^k`, charted instead over the product of the
half-line and the half-space of dimension `k + 1`. -/
abbrev SquareProdOverCorner (k : ℕ) (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1)))
      (EuclideanSpace ℝ (Fin k))) P] : Type _ :=
  ModelChange (squareProdModel k).toOpenPartialHomeomorph P
    (chartAt_mem_source_squareProdModel k P)

namespace SquareProdOverCorner

variable (k : ℕ) (P : Type*) [TopologicalSpace P]
  [ChartedSpace (ModelProd (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1)))
    (EuclideanSpace ℝ (Fin k))) P]

instance instIsManifold {n : WithTop ℕ∞}
    [IsManifold (((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)) n P] :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ (k + 1))) n (SquareProdOverCorner k P) :=
  ModelChange.isManifold (((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)) ((𝓡∂ 1).prod (𝓡∂ (k + 1)))
    (ψ := (squareProdModel k).toOpenPartialHomeomorph)
    (contMDiffOn_squareProdModel k n _) (contMDiffOn_squareProdModel_symm k n _) P _

/-- The identity of `P`, as a diffeomorphism onto `SquareProdOverCorner k P`. -/
def diffeomorph (n : WithTop ℕ∞) [IsManifold (((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)) n P] :
    P ≃ₘ^n⟮((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k), (𝓡∂ 1).prod (𝓡∂ (k + 1))⟯
      SquareProdOverCorner k P :=
  ModelChange.diffeomorph (((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)) ((𝓡∂ 1).prod (𝓡∂ (k + 1)))
    (ψ := (squareProdModel k).toOpenPartialHomeomorph)
    (contMDiffOn_squareProdModel k n _) (contMDiffOn_squareProdModel_symm k n _) P _

end SquareProdOverCorner

end HandleCalculus.ClosedFactor
