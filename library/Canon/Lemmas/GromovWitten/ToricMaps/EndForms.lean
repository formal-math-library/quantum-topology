/-
Differentials on the spheres of a graph of maps with poles at the ends.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.DomainBundles
import Canon.Lemmas.GromovWitten.ToricMaps.Graph
import Canon.Lemmas.GromovWitten.ToricMaps.TangentPoles
import Canon.Lemmas.GromovWitten.ToricSpace.TorusField

/-!
# Differentials with poles at the ends of the spheres

A stable map that the torus fixes is given along a graph.  On the sphere of an edge `k` it is the
map `coverMap k`.  The differentials on these spheres with values in the pulled back cotangent
bundle, and with simple poles at the ends `0` and `∞`, have residues there.  They belong to a
regular differential of the whole curve if the residues at every vertex add up to zero.

## Main definitions

* `GromovWitten.ToricTriangulation.tangentResidue`: the residue at a pole.
* `GromovWitten.ToricTriangulation.MapGraph.sphereForms`: the differentials on a sphere.
* `GromovWitten.ToricTriangulation.MapGraph.endResidue`: the residue at an end.
* `GromovWitten.ToricTriangulation.MapGraph.coverForms`: the differentials on the spheres whose
  residues at every vertex add up to zero.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation

open FixedMaps (endPoint)

section

variable {X : ToricTriangulation} {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {S : Set Y}
  {f : Y → X.ComplexPoints} {σ : Fin X.numTriangles} {x : Y}

/-- The **residue** of a differential with values in the cotangent bundle at a pole `x`, in the
frame of a triangle. -/
def tangentResidue (hx : x ∈ S) (hσ : f x ∈ (chart σ).source) (l : Fin 3) :
    tangentPoleForms S f →ₗ[ℂ] ℂ where
  toFun θ := (θ.2.2.2 σ l x hx hσ).choose
  map_add' θ η := ((θ + η).2.2.2 σ l x hx hσ).choose_spec.unique
    ((θ.2.2.2 σ l x hx hσ).choose_spec.add (η.2.2.2 σ l x hx hσ).choose_spec)
  map_smul' c θ := ((c • θ).2.2.2 σ l x hx hσ).choose_spec.unique
    ((θ.2.2.2 σ l x hx hσ).choose_spec.smul c)

theorem hasSimpleResidue_tangentResidue (hx : x ∈ S) (hσ : f x ∈ (chart σ).source) (l : Fin 3)
    (θ : tangentPoleForms S f) : HasSimpleResidue (θ.1 σ l) x (tangentResidue hx hσ l θ) :=
  (θ.2.2.2 σ l x hx hσ).choose_spec

end

theorem endPoint_mem (s : Bool) :
    endPoint s ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) := by
  cases s <;> simp [endPoint]

namespace MapGraph

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} (L : X.MapGraph V E n)

/-- The **differentials on the sphere of an edge** with values in the pulled back cotangent bundle
and with simple poles at the ends. -/
abbrev sphereForms (k : E) :
    Submodule ℂ (Fin X.numTriangles → Fin 3 → atlas ℂ (OnePoint ℂ) → ℂ → ℂ) :=
  tangentPoleForms {((0 : ℂ) : OnePoint ℂ), ∞} (L.coverMap k)

/-- The frame of the triangle of a vertex is defined at the ends of edges there. -/
theorem coverMap_endPoint_mem_source (s : E × Bool) :
    L.coverMap s.1 (endPoint s.2) ∈ (chart (L.place (L.ends s.1 s.2))).source := by
  rw [coverMap_endPoint, fixedPoint_mem_source]

/-- The **residue at an end** of an edge, in the frame of the triangle of its vertex. -/
def endResidue (s : E × Bool) (l : Fin 3) : L.sphereForms s.1 →ₗ[ℂ] ℂ :=
  tangentResidue (endPoint_mem s.2) (L.coverMap_endPoint_mem_source s) l

theorem hasSimpleResidue_endResidue (s : E × Bool) (l : Fin 3) (θ : L.sphereForms s.1) :
    HasSimpleResidue (θ.1 (L.place (L.ends s.1 s.2)) l) (endPoint s.2) (L.endResidue s l θ) :=
  hasSimpleResidue_tangentResidue _ _ l θ

variable [Fintype E] [DecidableEq V]

/-- The **sums of the residues** at the vertices. -/
def vertexResidues : (∀ k, L.sphereForms k) →ₗ[ℂ] V → Fin 3 → ℂ :=
  LinearMap.pi fun v => LinearMap.pi fun l =>
    ∑ s ∈ L.edgeEnds v, L.endResidue s l ∘ₗ LinearMap.proj s.1

theorem vertexResidues_apply (η : ∀ k, L.sphereForms k) (v : V) (l : Fin 3) :
    L.vertexResidues η v l = ∑ s ∈ L.edgeEnds v, L.endResidue s l (η s.1) := by
  simp [vertexResidues]

/-- The **differentials on the spheres** with simple poles at the ends and with values in the pulled
back cotangent bundle, whose residues at every vertex add up to zero. -/
def coverForms : Submodule ℂ (∀ k, L.sphereForms k) :=
  LinearMap.ker L.vertexResidues

variable {L} in
theorem mem_coverForms {η : ∀ k, L.sphereForms k} :
    η ∈ L.coverForms ↔ ∀ v l, ∑ s ∈ L.edgeEnds v, L.endResidue s l (η s.1) = 0 := by
  simp only [coverForms, LinearMap.mem_ker, funext_iff, vertexResidues_apply, Pi.zero_apply]

end MapGraph

end GromovWitten.ToricTriangulation
