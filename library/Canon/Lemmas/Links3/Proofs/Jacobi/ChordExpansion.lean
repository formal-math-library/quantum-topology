/-
Resolving the vertices of a diagram on a circle gives the class of its expansions.
-/
import Canon.Lemmas.Checks.Jacobi.SymmetrizedWheel
import Canon.Lemmas.Jacobi.Turn
import Canon.Published3.Jacobi.ChordExpansion

/-!
# The resolution of the trivalent vertices of a diagram on a circle

The proof that chord diagrams and Jacobi diagrams on a circle span the same space resolves the
trivalent vertices of a diagram one by one by STU relations, at chosen edges, and adds up the
classes of the chord diagrams at the end. The result is the class of every expansion of the diagram
into chord diagrams.

## Main results

* `Published3.Links.ofChordSpace_resolveAux_eq_sum`: the comparison.
-/

namespace Published3.Links

open _root_.Jacobi Finsupp

/-- When all trivalent vertices of the diagram `D` on a circle are resolved by STU relations, the
result is the class of every expansion `x` of `D` into chord diagrams. The classes are compared in
the space of Jacobi diagrams on a circle, in which chord diagrams modulo the four-term relations
embed. -/
theorem ofChordSpace_resolveAux_eq_sum (k : Type*) [CommRing k] {D : TangleDiagram Unit}
    {x : TangleDiagram Unit →₀ ℤ} (h : Jacobi.IsChordExpansion (fun _ => true) D x) :
    ofChordSpace k
        (D.graph.resolveAux k (Fintype.card D.V) Finset.univ ((D.legs ()).map Sum.inr)) =
      x.sum fun E c => c • TangleSpace.of k (fun _ => SiteKind.circle) E := by
  refine (Checks.SymmetrizedWheel.ofChordSpace_chordClass (k := k) D).trans ?_
  induction h with
  | chord D h => rw [sum_single_index (by exact zero_smul _ _), one_smul]
  | equivalent h _ ih =>
    obtain ⟨f, g, r, hpair, hlegs⟩ := h
    exact (TangleSpace.of_eq_of_turnMap f g r hpair hlegs).trans ih
  | @stu D s l₁ l₂ p q x y hpq h _ _ ih ih' =>
    rw [TangleSpace.of_stu D hpq (by simp) h, ih, ih', sum_sub_index fun _ _ _ => sub_smul _ _ _]

end Published3.Links
