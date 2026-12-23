/-
Orbibundles over an orbifold atlas with an action of the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart

/-!
# Orbibundles

An orbibundle over a space with an orbifold atlas is the space of pairs of a point and a vector of
a complex vector space over it, up to isomorphism.  Over the chart at each point it is the
quotient of a product by a linear action of the group of the chart.  The complex numbers act on
it with positive weights on the coordinates, so the total space retracts onto the zero section.

## Main definitions

* `GromovWitten.weightScale`: the action of the complex numbers with weights.
* `GromovWitten.OrbibundleChart`: a chart over a part of a chart of the base.
* `GromovWitten.Orbibundle`: an orbibundle over an atlas.
* `GromovWitten.Orbibundle.stabilizerCard`: the order of the group of automorphisms of a vector.
* `GromovWitten.Orbibundle.IsRegularZero`: a non-degenerate zero of a map of orbibundles.
-/

open Set StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten

variable {D v f : ℕ}

/-- The action of a complex number on the vectors, with weights on the coordinates. -/
def weightScale (w : Fin v → ℕ) (t : ℂ) (y : Fin v → ℂ) : Fin v → ℂ := fun i => t ^ w i * y i

variable {B : Type u} [TopologicalSpace B]

/-- A chart of an orbibundle of rank `v` over a part of a chart of the base. -/
structure OrbibundleChart {V : Type u} [TopologicalSpace V] (proj : V → B)
    (c : OrbifoldChart D B) (v : ℕ) where
  /-- The part of the domain of the chart of the base. -/
  source : Set (Fin D → ℂ)
  isOpen_source : IsOpen source
  convex_source : Convex ℝ source
  zero_mem : 0 ∈ source
  source_subset : source ⊆ c.source
  act_mem : ∀ γ, ∀ u ∈ source, c.act γ u ∈ source
  /-- The action on the vectors. -/
  rep : c.G →* ((Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ))
  /-- The point of the total space. -/
  toFun : (Fin D → ℂ) × (Fin v → ℂ) → V
  continuousOn : ContinuousOn toFun (source ×ˢ univ)
  isOpen_image : ∀ O ⊆ source ×ˢ univ, IsOpen O → IsOpen (toFun '' O)
  eq_iff : ∀ u ∈ source, ∀ u' ∈ source, ∀ y y',
    toFun (u, y) = toFun (u', y') ↔ ∃ γ, c.act γ u = u' ∧ rep γ y = y'
  proj_apply : ∀ u ∈ source, ∀ y, proj (toFun (u, y)) = c.toFun u

/-- An **orbibundle** over an atlas, with an action of the complex numbers with weights `w`. -/
structure Orbibundle (chart : B → OrbifoldChart D B) (w : Fin v → ℕ) where
  /-- The total space. -/
  Total : Type u
  [topologicalSpace : TopologicalSpace Total]
  /-- The projection. -/
  proj : C(Total, B)
  /-- The zero section. -/
  zero : C(B, Total)
  /-- The action of the complex numbers. -/
  scale : ℂ → Total → Total
  /-- The chart over the chart at a point. -/
  chartAt : ∀ b, OrbibundleChart proj (chart b) v
  apply_zero : ∀ b, (chart b).toFun 0 = b
  /-- Every vector over the point lies in the chart. -/
  exists_eq : ∀ x, ∃ y, (chartAt (proj x)).toFun (0, y) = x
  zero_apply : ∀ b, ∀ u ∈ (chartAt b).source, zero ((chart b).toFun u) = (chartAt b).toFun (u, 0)
  scale_apply : ∀ b, ∀ u ∈ (chartAt b).source, ∀ t y,
    scale t ((chartAt b).toFun (u, y)) = (chartAt b).toFun (u, weightScale w t y)
  /-- Two charts differ on a fibre by a linear map. -/
  exists_linear : ∀ b b', ∀ u ∈ (chartAt b).source, ∀ u' ∈ (chartAt b').source,
    (chart b).toFun u = (chart b').toFun u' → ∃ A : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ),
      ∀ y, (chartAt b).toFun (u, y) = (chartAt b').toFun (u', A y)
  weight_pos : ∀ i, 0 < w i

namespace Orbibundle

variable {chart : B → OrbifoldChart D B} {w : Fin v → ℕ} {w' : Fin f → ℕ}

instance (E : Orbibundle chart w) : TopologicalSpace E.Total :=
  E.topologicalSpace

/-- The order of the group of automorphisms of a vector. -/
def stabilizerCard (E : Orbibundle chart w) (x : E.Total) : ℕ :=
  Nat.card {γ : (chart (E.proj x)).G //
    (E.chartAt (E.proj x)).rep γ (E.exists_eq x).choose = (E.exists_eq x).choose}

/-- **A non-degenerate zero** `x` of a map between orbibundles.  In the charts the map is given by
a function `L` of a point and a vector, which has at `x` an isolated zero of degree one. -/
def IsRegularZero (E : Orbibundle chart w) (F : Orbibundle chart w') (Ψ : E.Total → F.Total)
    (x : E.Total) : Prop :=
  ∃ (y : Fin v → ℂ) (N : Set ((Fin D → ℂ) × (Fin v → ℂ)))
    (L : (Fin D → ℂ) × (Fin v → ℂ) → (Fin f → ℂ)),
    (E.chartAt (E.proj x)).toFun (0, y) = x ∧ IsOpen N ∧ (0, y) ∈ N ∧
      N ⊆ ((E.chartAt (E.proj x)).source ∩ (F.chartAt (E.proj x)).source) ×ˢ univ ∧
      ContinuousOn L N ∧ HasDegreeOneAt L (0, y) ∧
      ∀ q ∈ N, Ψ ((E.chartAt (E.proj x)).toFun q) = (F.chartAt (E.proj x)).toFun (q.1, L q)

end Orbibundle

end GromovWitten
