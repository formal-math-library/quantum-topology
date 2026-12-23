/-
The stable maps in the chart of a numbered graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GraphCharts
import Canon.Lemmas.GromovWitten.VirtualClass.GraphMap
import Canon.Lemmas.GromovWitten.VirtualClass.SymmetricCoordinates

/-!
# The chart of a graph

A numbered graph of the stable maps that a torus fixes has a chart: a vector of the chart at every
vertex for which the residues vanish and the branch points lie in the unit disc.  The polar maps of
these vectors are glued to a stable map.

## Main definitions

* `GromovWitten.FixedMaps.GraphChart`: the chart.
* `GromovWitten.FixedMaps.IsChartMap`: the stable maps of its points.
-/

open Set StableMappingClass.Moduli StableMappingClass.Recon GromovWitten.TorusKnotBrane
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Nat

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- Coordinates at the marked points of stable curves that do not depend on the labels. -/
def markCoordinates (g n N : ℕ) : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ :=
  (exists_isMarkCoordinates_symmetric g n N).choose

theorem isMarkCoordinates_markCoordinates (g n N : ℕ) :
    IsMarkCoordinates (N + 1) (markCoordinates g n N) :=
  (exists_isMarkCoordinates_symmetric g n N).choose_spec.1

theorem markCoordinates_relabelMarks {g n N : ℕ} (σ : Equiv.Perm (Fin n)) (C : StableNodalCurve g n)
    (i : Fin n) : markCoordinates g n N (relabelMarks σ C) (σ i) = markCoordinates g n N C i :=
  (exists_isMarkCoordinates_symmetric g n N).choose_spec.2 σ C i

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e) (hd : 0 < d)

/-- The degrees of the covers divide `d !`. -/
theorem degree_dvd_factorial (k : Fin e) : (Γ.degree k : ℕ) ∣ d ! := by
  refine Nat.dvd_factorial (Γ.degree_pos k) (le_of_le_of_eq ?_ Γ.degree_sum)
  exact Finset.single_le_sum (f := fun k => (Γ.degree k : ℕ)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)

/-- The chart at a vertex of the graph, with its polar maps. -/
def graphModel (v : Fin a ⊕ Fin b) :
    VertexModel (Γ.genus v) (numPoints Γ ![] v) d ! (branchNumber Γ v)
      fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i :=
  vertexModel hd d.factorial_pos (degree_dvd_factorial Γ) (isMarkCoordinates_markCoordinates _ _ _)

/-- **The chart of a graph**: vectors at the vertices for which the residues are zero and the branch
points lie in the unit disc. -/
def GraphChart : Type 1 :=
  {y : ∀ v, (graphModel Γ hd v).bundle.Total // ∀ v, y v ∈ (graphModel Γ hd v).zeros ∧
    ∀ z ∈ (graphModel Γ hd v).branch (y v), ‖z‖ < 1}

instance : TopologicalSpace (GraphChart Γ hd) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

variable {Γ hd}

/-- The **stable map of a point** of the chart: it is glued from the polar maps that belong to the
vectors at the vertices, along roots with the given velocities. -/
def IsChartMap (y : GraphChart Γ hd) (f : StableMap g 0 d) : Prop :=
  ∃ (P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i)
    (t : ∀ v, Fin (slots Γ ![] v).length → ℂ) (R : ℝ)
    (D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier) (j : _), 1 < R ∧
      (∀ v, (graphModel Γ hd v).IsMap (y.1 v) (P v) (t v)) ∧ (∀ v, (P v).IsRoots R (D v)) ∧
        (∀ v i, curveDeriv (D v i) 0 1 = t v i) ∧ IsGraphGlued Γ f P R D j

end GromovWitten.FixedMaps
