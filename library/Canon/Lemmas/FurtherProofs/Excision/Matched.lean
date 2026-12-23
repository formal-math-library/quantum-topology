/-
Metrics and fields on the two sides of an excision along tori that fit.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism

/-!
# Metrics and fields that fit

Let `(Y', K')` arise from `(Y, K)` by excision along two tori.  Metrics and unit fields of the two
bifolds fit if they are flat and straight near the tori and the identification of the complements
carries them into each other.  Over such metrics and fields the standard cobordism has a metric and
an almost complex structure.

## Main definitions

* `FarTopology.Excision.TorusExcision.IsMatched`: metrics and fields that fit.
* `FarTopology.Excision.CobordismFrame`: bifold structure, metric, ends and almost complex structure
  of a cobordism.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace FarTopology.Excision

section Bifold

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {K : Set Y} {K' : Set Y'}
  {A : BifoldAtlas 3 (𝓡 3) Y K} {A' : BifoldAtlas 3 (𝓡 3) Y' K'} {g : BifoldMetric A}
  {g' : BifoldMetric A'}

/-- Up to the height one the collars `c` carry the flat metric of the angles and the height to `g`
and the direction of the height to `ξ`. -/
def IsFlatNear (c : Fin 2 → TorusLine → Y) (ξ : OrbifoldField g) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, ∀ k q, |q 2| ≤ 1 → A.chart i x = c k (torusCoord q) →
    (∀ v w : Coord 3, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x v =
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q w →
      ∑ μ, ∑ ν, g.gram i x μ ν * v μ * v ν = ‖w‖ ^ 2) ∧
    mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x (ξ.toFun i x) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q (EuclideanSpace.single 2 (1 : ℝ))

/-- Off the set `T` isometries of the charts that carry `ξ` to `ξ'` lie over the map `e`. -/
def IsCovered (e : Y → Y') (T : Set Y) (ξ : OrbifoldField g) (ξ' : OrbifoldField g') : Prop :=
  ∀ i j, ∀ x ∈ A.domain i, ∀ x' ∈ A'.domain j, A.chart i x ∉ T → A'.chart j x' = e (A.chart i x) →
    ∃ (U : Set (Coord 3)) (ψ : Coord 3 → Coord 3), IsOpen U ∧ x ∈ U ∧ U ⊆ A.domain i ∧ ψ x = x' ∧
      MapsTo ψ U (A'.domain j) ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, A'.chart j (ψ r) = e (A.chart i r) ∧
        (jacobian ψ r).transpose * g'.gram j (ψ r) * jacobian ψ r = g.gram i r ∧
        fderiv ℝ ψ r (ξ.toFun i r) = ξ'.toFun j (ψ r)

end Bifold

variable {X X' : TwistedLink} {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
  {A' : BifoldAtlas 3 (𝓡 3) X'.Y X'.link} {g : BifoldMetric A} {g' : BifoldMetric A'}
  {ξ : OrbifoldField g} {ξ' : OrbifoldField g'}

/-- The metrics and fields of the two sides of an excision are flat near the tori, and the
identification of the complements carries them into each other. -/
structure TorusExcision.IsMatched (D : TorusExcision X X') (ξ : OrbifoldField g)
    (ξ' : OrbifoldField g') : Prop where
  isFlatNear : IsFlatNear D.collar ξ
  isFlatNear' : IsFlatNear D.collar' ξ'
  isCovered : IsCovered D.cut D.tori ξ ξ'
  isCovered' : IsCovered D.uncut D.symm.tori ξ' ξ

theorem TorusExcision.IsMatched.symm {D : TorusExcision X X'} (h : D.IsMatched ξ ξ') :
    D.symm.IsMatched ξ' ξ :=
  ⟨h.isFlatNear', h.isFlatNear, h.isCovered', h.isCovered⟩

/-- The geometric half of the data of a cobordism: a bifold structure with convex domains, a metric,
cylindrical ends and an almost complex structure that restricts to the fields `ξ` and `ξ'`. -/
structure CobordismFrame (ξ : OrbifoldField g) (ξ' : OrbifoldField g') {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] (left : ℝ × X.Y → W)
    (right : ℝ × X'.Y → W) (S₄ : Set W) where
  atlas : BifoldAtlas 4 (𝓡 4) W S₄
  convex_domain (i : atlas.Index) : Convex (E := EuclideanSpace ℝ (Fin 4)) ℝ (atlas.domain i)
  isOriented : atlas.IsOriented
  metric : BifoldMetric atlas
  leftEnd : CylindricalEnd metric g left (Iio (-1))
  rightEnd : CylindricalEnd metric g' right (Ioi 1)
  complexField : ComplexField metric
  hasField_left : leftEnd.HasField complexField ξ
  hasField_right : rightEnd.HasField complexField ξ'

end FarTopology.Excision
