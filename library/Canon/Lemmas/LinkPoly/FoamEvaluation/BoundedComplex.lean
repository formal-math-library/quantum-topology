/-
The complex of a diagram is a bounded complex of graded modules over the symmetric polynomials.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading
import Canon.LinkPoly.FoamEvaluation.Complex

/-!
# Bounded complexes of graded modules

The chains of a diagram are graded modules over the symmetric polynomials, whose variables have
degree `2`, and they are zero in all but finitely many homological degrees.

## Main results

* `GlFoam.DrawnDiagram.smul_mem_chainPart`: symmetric polynomials move up the degrees of chains.
* `GlFoam.DrawnDiagram.finite_setOf_nontrivial_chain`: the complex is bounded.
-/

namespace GlFoam.DrawnDiagram

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} [CommRing k] (D : DrawnDiagram)

set_option synthInstance.maxHeartbeats 100000 in
-- the action on the chains is found late
/-- **The chains are graded modules over the symmetric polynomials**, the variables having degree
`2`: a homogeneous symmetric polynomial of degree `e` moves up the degree of a chain by `2e`. -/
theorem smul_mem_chainPart {i j : ℤ} {e : ℕ} {q : SymPoly N k} (hq : q.1.IsHomogeneous e)
    {x : D.Chain N k i} (hx : x ∈ D.chainPart N k i j) :
    (q • x : D.Chain N k i) ∈ D.chainPart N k i (j + 2 * e) := fun r hr => by
  have h := StateSpace.smul_mem_part N k hq (hx r hr)
  rwa [← add_sub_right_comm] at h

variable (N k) in
/-- **The complex of a diagram is bounded**: its chains are zero in all but finitely many
homological degrees. -/
theorem finite_setOf_nontrivial_chain : {i : ℤ | Nontrivial (D.Chain N k i)}.Finite := by
  refine (Set.finite_range D.stateDegree).subset fun i hi => ?_
  by_contra h
  have : IsEmpty {r : D.State // D.stateDegree r = i} := ⟨fun r => h ⟨r.1, r.2⟩⟩
  exact not_subsingleton_iff_nontrivial.2 hi inferInstance

end GlFoam.DrawnDiagram
