/-
A code with one component has one knot up to its direction.
-/
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.ReidemeisterOfProjections
import Canon.Lemmas.Knot.SphereDiagramReverse

/-!
# One code, one knot

Two knots of the sphere with the same code, whatever the two directions of the code, are isotopic
or one is isotopic to the reverse of the other.

* `Diagram.PD.IsDiagramOfSphere.isotopicB_or_reverse`.
-/

open scoped Manifold

namespace Diagram.PD

variable {P : PD} {o o' : P.Orientation}
  {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **One code, one knot up to its direction.** -/
theorem IsDiagramOfSphere.isotopicB_or_reverse (h : P.IsDiagramOfSphere o K)
    (h' : P.IsDiagramOfSphere o' K') : K.IsotopicB K' ∨ K.IsotopicB K'.reverse := by
  have key : ∀ {J : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      P.IsDiagramOfSphere o J → K.IsotopicB J := by
    rintro J ⟨L', hJ, hL'⟩
    obtain ⟨L, hK, hL⟩ := h
    exact hK.trans (((Knot.Link.equivalent_iff_isotopic_of_one.1
      (hL.equivalent hL')).toSphere).trans hJ.symm)
  let o'' : P.Orientation :=
    ⟨fun d => !o'.out d, fun d => by rw [o'.out_edge], fun d => by rw [o'.out_opp], o'.loopDir⟩
  rcases P.out_eq_or_ne_of_numComponents_eq_one h.numComponents_eq o o' with e | e
  · refine Or.inl (key ?_)
    have h2 := (h'.reverse (o' := o'') fun _ => rfl).reverse (o' := o) fun d => by
      show o.out d = !!o'.out d
      rw [Bool.not_not, e d]
    rwa [Knot.Link.reverse_reverse] at h2
  · exact Or.inr (key (h'.reverse fun d => Bool.eq_not.2 (e d)))

end Diagram.PD
