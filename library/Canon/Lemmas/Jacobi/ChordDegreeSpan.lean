import Canon.Lemmas.Jacobi.ChordDegree
import Canon.Lemmas.Jacobi.ChordSpan
import Canon.Lemmas.Jacobi.CompletedSymmetrization

/-!
# Closed diagrams of one degree are combinations of chord diagrams of that order

The class of a closed Jacobi diagram of degree `n` is a combination of classes of closed diagrams
without trivalent vertices of degree `n`, and such a class is the class of the closed diagram of
a chord diagram, which has order `n` unless the class is zero. Hence the part of degree `n` of
the space of closed diagrams is spanned by the closed diagrams of the chord diagrams of order
`n`, and each of its elements is a finite combination of them.

## Main results

* `Jacobi.degree_ofChordDiagram_eq_order`: the closed diagram of a chord diagram of order `n`
  has degree `n`.
* `Jacobi.degreePart_le_span_ofChordDiagram`, `Jacobi.exists_finsupp_ofChordDiagram_eq`: the
  expansion of an element of degree `n` in chord diagrams of order `n`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram ChordDiagram

/-- A chord diagram of order `n` is a closed diagram of degree `n`. -/
theorem degree_ofChordDiagram_eq_order (D : OnCircles 1) : (ofChordDiagram D).degree = D.order := by
  obtain ⟨w, hw, hD, h0⟩ := exists_mk_leastCode D
  have h1 : (ofChordDiagram D).degree
      = (Fintype.card (Fin 0) + Fintype.card (Fin (leastCode D).length)) / 2 := rfl
  rw [h1, Fintype.card_fin, Fintype.card_fin, Nat.zero_add, ← h0]
  conv_rhs => rw [← hD]
  rw [OnCircles.order_mk, Fin.sum_univ_one]

variable (k : Type*) [CommRing k]

/-- The part of degree `n` of the space of closed diagrams is spanned by the closed diagrams of
the chord diagrams of order `n`. -/
theorem degreePart_le_span_ofChordDiagram (n : ℕ) :
    degreePart k (fun _ : Unit => SiteKind.circle) n ≤ Submodule.span k
      (Set.range fun D : {D : OnCircles 1 // D.order = n} =>
        (of k _ (ofChordDiagram D.1) : ClosedSpace k)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  refine Submodule.span_le.mpr ?_ (of_mem_span_isEmpty_degree (fun _ => Or.inr rfl) D)
  rintro _ ⟨E, hE, hdeg, rfl⟩
  obtain ⟨C, hC⟩ := exists_ofChordDiagram_eq_of_isEmpty k E hE
  by_cases hCn : C.order = n
  · exact Submodule.subset_span ⟨⟨C, hCn⟩, hC⟩
  · have h1 := congrArg (degreeComponent k (fun _ : Unit => SiteKind.circle) n) hC
    rw [degreeComponent_of, degreeComponent_of,
      if_neg (by rw [degree_ofChordDiagram_eq_order]; exact hCn), if_pos (hdeg.trans hD)] at h1
    rw [SetLike.mem_coe, ← h1]
    exact zero_mem _

/-- An element of degree `n` of the space of closed diagrams is a combination of closed diagrams
of chord diagrams of order `n`. -/
theorem exists_finsupp_ofChordDiagram_eq {n : ℕ} {y : ClosedSpace k}
    (hy : y ∈ degreePart k (fun _ : Unit => SiteKind.circle) n) :
    ∃ c : {D : OnCircles 1 // D.order = n} →₀ k,
      (c.sum fun D a => a • (of k _ (ofChordDiagram D.1) : ClosedSpace k)) = y := by
  have h := degreePart_le_span_ofChordDiagram k n hy
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h
  exact h

end Jacobi

end
