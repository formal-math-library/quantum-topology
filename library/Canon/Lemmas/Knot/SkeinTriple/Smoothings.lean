import Canon.Lemmas.Knot.SkeinTripleRealisation

/-!
# The smoothings of a diagram are diagrams of the smoothed links

A link of `ℝ³` with a diagram is isotopic to one that shows a given crossing of the diagram in
standard position in a box.  The links that have one of the two smoothings in this box, and are the
same outside it, have the diagrams in which the crossing is smoothed.

## Main results

* `Knot.exists_isDiagramOf_resolve`
-/

open scoped Manifold

open Set Diagram Skein.KauffmanSphere

namespace Knot

/-- **The smoothings of a diagram are diagrams of the smoothed links.**  Let `P` be a diagram of a
link `L` of `ℝ³` and let `c` be a crossing of `P`.  Then `L` is isotopic to a link `K` with the
diagram `P` that shows a crossing in standard position in a box.  There are links that are `K`
outside the box and have the `A`-smoothing, or the `B`-smoothing, of this crossing inside, and every
such link has the diagram `P.resolve c false`, or `P.resolve c true`. -/
theorem exists_isDiagramOf_resolve {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {P : PD} {o : P.Orientation}
    (h : P.IsDiagramOf o L) (c : P.Crossing) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (q : EuclideanSpace ℝ (Fin 3)) (ε η : ℝ),
      0 < ε ∧ 0 < η ∧ L.IsotopicB K ∧ P.IsDiagramOf o K ∧
      K.carrier ∩ boxChart q ε η '' crossBox = boxChart q ε η '' (crossArcs ∩ crossBox) ∧
      ∀ b : Bool, let S := (K.carrier \ boxChart q ε η '' crossBox) ∪
          boxChart q ε η '' ((if b then inftyArcs else zeroArcs) ∩ crossBox)
        (∃ (m : ℕ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), K'.carrier = S) ∧
        ∀ (m : ℕ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), K'.carrier = S →
          ∃ o' : (P.resolve c b).Orientation, (P.resolve c b).IsDiagramOf o' K' := by
  obtain ⟨D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨D', hc', hov', -⟩ := PD.IsMarking.exists_crossingChange hm c
  obtain ⟨K, -, n₀, n₁, K0, K1, D₁, q, ε, η, -, -, -, -, -, -, hε, hη, -, -, -, -, -, hL, -, -, -,
    -, h0, h1, hD₁, hm₁, hx, hcol⟩ := exists_standard_cores hm hD c hc' hov'
  refine ⟨K, q, ε, η, hε, hη, hL, ⟨D₁, ⟨comp, par, hm₁⟩, hD₁.isDiagramOf⟩, ?_, fun b => ⟨?_, ?_⟩⟩
  · refine subset_antisymm ?_ fun x hx' => ⟨(hcol.ge hx').1, image_mono inter_subset_right hx'⟩
    rintro _ ⟨hK', p, hp, rfl⟩
    refine hcol.le ⟨hK', ?_, ?_⟩ <;>
      simpa [boxChart, abs_mul, abs_of_pos hε, mul_comm] using
        mul_le_mul_of_nonneg_left (hp _) hε.le
  · cases b
    · exact ⟨n₀, K0, h0⟩
    · exact ⟨n₁, K1, h1⟩
  · intro m K' h'
    obtain ⟨E, o', hE, hp⟩ := exists_presents_resolve_of_column_aux hD₁ hm₁ c hε hη hx hcol
      (S := if b then inftyArcs else zeroArcs) (β := b) (by cases b <;> simp) h'
    exact ⟨o', E, hp, hE.isDiagramOf⟩

end Knot
