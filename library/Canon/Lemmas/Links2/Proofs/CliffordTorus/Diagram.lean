/-
The diagram of the three-sphere on the Clifford torus: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Published2.GenusOneDiagram

/-!
# The diagram of the three-sphere on the Clifford torus

The proofs use one pointed Heegaard diagram of genus one of the three-sphere: the meridian and the
longitude at the angle `π`, with a fixed basepoint.  The official notion has a diagram for every
meridian, every longitude and every basepoint off these two circles.  The diagram of the proofs is
the official one exactly for the values named here.

## Main statement

* `Published2.Links.CliffordTorus.sphere_eq_diagram_iff`: for which values the two agree.
-/

open scoped Real
open HeegaardFloer FloerAnalysis

namespace Published2.Links.CliffordTorus

/-- The official diagram of the three-sphere with the longitude at `a`, the meridian at `b` and the
basepoint `p` is the diagram of the proofs if and only if `a` and `b` are the half turn and `p` is
the point with the angles `0` and `-π / 2`. -/
theorem sphere_eq_diagram_iff {a b : Circle} {p : AngleTorus} (ha : p.1 ≠ a) (hb : p.2 ≠ b) :
    GenusOneDiagram.sphere a b p ha hb = CliffordDiagram.diagram ↔
      a = Circle.exp π ∧ b = Circle.exp π ∧ p = AngleTorus.mk 1 (Circle.exp (-(π / 2))) := by
  constructor
  · intro h
    have h' := PointedDiagram.mk.inj h
    simp only [heq_eq_eq, true_and] at h'
    exact ⟨congrArg Prod.fst (congrFun (congrFun h'.2.1 0) 1),
      congrArg Prod.snd (congrFun (congrFun h'.1 0) 1), congrFun h'.2.2 0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end Published2.Links.CliffordTorus
