/-
Families of slopes on the tori of a tree of pairs of pants times the circle and solid tori.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code
import Canon.Lemmas.FurtherProofs.GraphManifold.CoherentSlopes

/-!
# Slopes of codes of graph manifolds

A rooted tree of pieces has a set of slopes on its boundary torus: those that belong to a family of
slopes on all tori that fit together round every pair of pants.  The slope of a solid torus is its
meridian.  For a closed tree it is asked whether there is such a family.

## Main definitions

* `GraphManifold.Gluing.toGL`: the action of a gluing on slopes.
* `GraphManifold.Code.slopes`: the slopes on the boundary torus of a rooted tree.
* `GraphManifold.Code.longitude`: the rational longitude of a rooted tree.
* `GraphManifold.ClosedCode.HasSlopes`: closed trees with a family of slopes that fit together.
-/

open scoped OnePoint MatrixGroups

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The real matrix that carries a slope on the first torus of a gluing to the same slope on the
second torus. -/
def Gluing.toGL (A : Gluing) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero (A.1.transpose.map (Int.cast : ℤ → ℝ)) (by
    have h : A.1.transpose.det ≠ 0 := by simp [A.2]
    rw [Matrix.det_fin_two] at h ⊢
    simp only [Matrix.map_apply]
    exact_mod_cast h)

/-- The slopes on the boundary torus of the manifolds of a rooted tree that belong to a family of
slopes on all tori which fit together at every node.  If `filled` holds, the boundary torus is to be
filled along the slope. -/
def Code.slopes : Code → Prop → Set (OnePoint ℝ)
  | .solid, _ => {((0 : ℝ) : OnePoint ℝ)}
  | .node A s B t, filled => {r | ∃ x y : OnePoint ℝ,
      A.toGL • x ∈ s.slopes False ∧ B.toGL • y ∈ t.slopes False ∧
        IsCoherent {j | j = 0 ∧ filled ∨ j = 1 ∧ s = .solid ∨ j = 2 ∧ t = .solid} ![r, x, y]}

/-- The rational longitude of the manifolds of a rooted tree: the slope on the boundary torus that
vanishes in the first homology with rational coefficients. -/
def Code.longitude : Code → OnePoint ℝ
  | .solid => ((0 : ℝ) : OnePoint ℝ)
  | .node A s B t => Option.map₂ (fun x y : ℝ => -(x + y)) (A.toGL⁻¹ • s.longitude)
      (B.toGL⁻¹ • t.longitude)

/-- The tori of the closed tree have a family of slopes which fit together at every node. -/
def ClosedCode.HasSlopes (c : ClosedCode) : Prop :=
  ∃ r ∈ c.left.slopes (c.right = .solid), c.gluing.toGL • r ∈ c.right.slopes (c.left = .solid)

end FurtherProofs.GraphManifold
