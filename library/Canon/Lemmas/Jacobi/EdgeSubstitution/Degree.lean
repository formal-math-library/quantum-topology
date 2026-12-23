/-
The degree of a diagram with a series in its edges.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.SeriesRelations
import Canon.Lemmas.Jacobi.GlueLegCount

/-!
# The degree of a diagram with a series in its edges

As many terms are put into the edges as the degree of the diagram, so the sum of their degrees is
the degree of what comes out.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
  {S : Type} {κ : S → SiteKind} {n N : ℕ} {D E : TangleDiagram S}

/-- What is glued at as many cuts as the degree gives its own degree to the diagram. -/
theorem cutValue_mem_degreePart {c : Fin n → HalfEdge D.V D.L} {l : List (Fin n)} (hl : l.Nodup)
    (hn : 2 * n = Nat.card (D.V ⊕ D.L)) {z : TangleSpace k (colourKinds n)}
    (hz : z ∈ chordwisePart k (fun _ => 1) N) : cutValue k κ D c hl z ∈ degreePart k κ N := by
  classical
  induction hz using Submodule.span_induction with
  | zero => rw [cutValue, map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [cutValue, map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [cutValue, map_smul]; exact Submodule.smul_mem _ r ha
  | mem x hx =>
    obtain ⟨W, hW, hd, rfl⟩ := hx
    have hcard := card_legs_of_isChordwiseFor hW
    refine (congrArg (· ∈ degreePart k κ N) (gluingPairing_of_of k (cutKinds κ n SiteKind.asterisk)
      (cutKinds_inr κ) (D.cutDiagram c hl) W)).mpr ?_
    rw [joinSum, map_sum]
    refine Submodule.sum_mem _ fun φ _ => ?_
    by_cases hφ : W.IsJoining (D.cutDiagram c hl) φ
    · rw [dif_pos hφ, skeletonPart_of]
      split_ifs with h0
      · refine Submodule.subset_span ⟨_, ?_, rfl⟩
        have hm : Fintype.card W.V + Fintype.card W.L = 2 * N := by
          obtain ⟨r, hr⟩ := W.even_card_halfEdge
          rw [← hd, degree]
          omega
        have hj : Fintype.card D.V + Fintype.card (D.L ⊕ Fin n × Fin 2) = 2 * (2 * n) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_sum] at hn
          rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          omega
        have h := card_glue_sum (n := N) hm hj (by rw [hcard, add_comm]) φ
        refine Nat.div_eq_of_eq_mul_right two_pos (Eq.trans ?_ h)
        exact congrArg₂ _ (Fintype.card_congr (Equiv.refl _)) (Fintype.card_congr (Equiv.refl _))
      · exact zero_mem _
    · rw [dif_neg hφ, map_zero]
      exact zero_mem _

variable (hβ : IsTwoLegged k β)

include hβ in
/-- A diagram with a two-legged series in its edges, in each degree. -/
theorem edgeInserted_mem_degreePart (D : TangleDiagram S) :
    edgeInserted k β κ N D ∈ degreePart k κ N := by
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  rw [edgeInserted_eq k β κ N hc]
  exact Submodule.smul_mem _ _ (cutValue_mem_degreePart _ hc.two_mul
    (Submodule.sum_mem _ fun d hd => prod_atChord_component_mem hβ hd))

/-- A series without a term of degree zero put into the edges does not lower the degree. -/
theorem edgeInserted_of_lt (h0 : GradedCompletion.component _ 0 β = 0) {D : TangleDiagram S}
    (hD : N < D.degree) : edgeInserted k β κ N D = 0 := by
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  have hn := hc.two_mul
  rw [Nat.card_eq_fintype_card, Fintype.card_sum] at hn
  have hn' : N < n := by
    rw [degree] at hD
    omega
  rw [edgeInserted_eq k β κ N hc, seriesAtCuts, Finset.sum_eq_zero fun d hd => ?_, cutValue,
    map_zero, smul_zero]
  obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by
    by_contra h
    have hd' := Finset.Nat.mem_antidiagonalTuple.mp hd
    have : ∑ _i : Fin n, 1 ≤ ∑ i, d i := Finset.sum_le_sum fun i _ =>
      Nat.one_le_iff_ne_zero.mpr fun h' => h ⟨i, h'⟩
    simp at this
    omega
  exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hi, h0, map_zero]⟩)

end Jacobi

end
