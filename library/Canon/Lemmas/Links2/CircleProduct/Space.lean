/-
The product of the circle and a closed manifold, charted over Euclidean space.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.ModelChange
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The space `S¹ × X`

Mathlib charts the product `S¹ × X` of the circle and a manifold `X` of dimension `d` over the
product `ℝ¹ × ℝ^d`.  Here it is charted over `ℝ^(d + 1)`.

## Main definitions

* `Published2.CircleProduct.coord d`: the coordinates of `ℝ¹ × ℝ^d`, as a point of `ℝ^(d + 1)`.
* `Published2.CircleProduct.Space X`: the space `S¹ × X`, charted over `ℝ^(d + 1)`.
* `Published2.CircleProduct.toProd X`: the identity map from `Space X` to `S¹ × X`.
-/

noncomputable section

open Set BordismB
open scoped Manifold ContDiff

namespace Published2.CircleProduct

variable {d : ℕ}

/-- The coordinates of `ℝ¹ × ℝ^d`, those of the second factor first. -/
def coord (d : ℕ) : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans EuclideanSpace.finAddEquivProd.symm

/-- The change of model from `ℝ¹ × ℝ^d` to `ℝ^(d + 1)`. -/
def model (d : ℕ) :
    OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin (d + 1))) :=
  (coord d).toHomeomorph.toOpenPartialHomeomorph

/-- The change of model is smooth. -/
theorem contMDiffOn_model (d : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn ((𝓡 1).prod (𝓡 d)) (𝓡 (d + 1)) n (model d) (model d).source :=
  Manifold.contMDiffOn_of_model_eq (Φ := coord d) (U := univ) (coord d).continuous.continuousOn
    (coord d).contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse change of model is smooth. -/
theorem contMDiffOn_model_symm (d : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn (𝓡 (d + 1)) ((𝓡 1).prod (𝓡 d)) n (model d).symm (model d).target :=
  Manifold.contMDiffOn_of_model_eq (Φ := (coord d).symm) (U := univ)
    (coord d).symm.continuous.continuousOn (coord d).symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

variable (X : ClosedOrientedManifold d)

/-- The change of model is defined everywhere. -/
theorem chartAt_mem_source (x : Circle × X.carrier) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin d))) x x ∈
      (model d).source :=
  mem_univ _

/-- The space `S¹ × X`, charted over `ℝ^(d + 1)`. -/
abbrev Space : Type :=
  Manifold.ModelChange (model d) (Circle × X.carrier) (chartAt_mem_source X)

instance {n : WithTop ℕ∞} [IsManifold ((𝓡 1).prod (𝓡 d)) n (Circle × X.carrier)] :
    IsManifold (𝓡 (d + 1)) n (Space X) :=
  Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 d)) (𝓡 (d + 1)) (contMDiffOn_model d n)
    (contMDiffOn_model_symm d n) _ _

/-- The identity map, from the space charted over `ℝ^(d + 1)` to the product. -/
def toProd : Space X ≃ₘ^∞⟮𝓡 (d + 1), (𝓡 1).prod (𝓡 d)⟯ Circle × X.carrier :=
  (Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 d)) (𝓡 (d + 1)) (contMDiffOn_model d ∞)
    (contMDiffOn_model_symm d ∞) _ _).symm

end Published2.CircleProduct
