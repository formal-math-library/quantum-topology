/-
The orbifold of the curves at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Degree
import Canon.Lemmas.GromovWitten.FixedMaps.GraphIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.ProductOrbifold
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle
import Canon.Lemmas.GromovWitten.VirtualClass.SidesChart

/-!
# The orbifold of the curves at the vertices of a fixed map

The curves at the vertices of a fixed map over `0` and those over `∞` form two products of moduli
spaces.  The charts of curves give an atlas of the product of both.

## Main definitions

* `GromovWitten.FixedMaps.graphAtlas`: the charts.

## Main results

* `GromovWitten.FixedMaps.isOrbifoldAtlas_graphAtlas`: they are an atlas.
-/

open AlgebraicTopology FurtherTheory Function ModuliIntersectionData Set StableMappingClass
open StableMappingClass.Moduli StableMappingClass.Recon GromovWitten.TorusKnotBrane
open StableNodalCurve (Moduli)

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e) {N : ℕ} (ι : Fin N → Fin a ⊕ Fin b)

/-- The small copies of the moduli spaces of the curves at some vertices of a graph. -/
abbrev SideModuli : Type :=
  ∀ i, SmallModuli (Γ.genus (ι i)) (numPoints Γ ![] (ι i))

/-- The charts of curves at these vertices. -/
def sideChart (y : SideModuli Γ ι) :=
  OrbifoldChart.pi fun i => (curveAtlas (two_lt_numPoints Γ ![] (ι i))
    ((toSmallModuli _ _).symm (y i))).mapHomeomorph (toSmallModuli _ _)

/-- The number of automorphisms of the curves at these vertices. -/
def sideWeight (y : SideModuli Γ ι) : ℕ :=
  ∏ i, curveWeight (two_lt_numPoints Γ ![] (ι i)) ((toSmallModuli _ _).symm (y i))

/-- The charts of curves at some vertices are an atlas. -/
theorem isOrbifoldAtlas_sideChart : IsOrbifoldAtlas (sideWeight Γ ι) (sideChart Γ ι) :=
  .pi fun i => (isOrbifoldAtlas_curveAtlas (two_lt_numPoints Γ ![] (ι i))).mapHomeomorph _

/-- The charts of curves at all vertices, those over `0` and those over `∞`. -/
def graphAtlas (y : SideModuli Γ .inl × SideModuli Γ .inr) :=
  (sideChart Γ .inl y.1).prod (sideChart Γ .inr y.2)

/-- The number of automorphisms of the curves at all vertices. -/
def graphWeight (y : SideModuli Γ .inl × SideModuli Γ .inr) : ℕ :=
  sideWeight Γ .inl y.1 * sideWeight Γ .inr y.2

/-- **The charts of curves at all vertices are an atlas.** -/
theorem isOrbifoldAtlas_graphAtlas : IsOrbifoldAtlas (graphWeight Γ) (graphAtlas Γ) :=
  (isOrbifoldAtlas_sideChart Γ .inl).prod (isOrbifoldAtlas_sideChart Γ .inr)

end GromovWitten.FixedMaps
