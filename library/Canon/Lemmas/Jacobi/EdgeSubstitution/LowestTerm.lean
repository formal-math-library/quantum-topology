/-
The lowest term of a diagram with a two-legged series in its edges.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Strut

/-!
# The lowest term of a diagram with a two-legged series in its edges

A series `r s + ⋯`, `s` the strut, in the edges of a diagram of degree `d` gives in this degree the
diagram, multiplied by `r ^ d`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
  {S : Type} {κ : S → SiteKind} {N : ℕ}

/-- In the degree of a diagram the series `r s + ⋯` gives the diagram, multiplied by `r` for each
degree. -/
theorem edgeInserted_self (h0 : GradedCompletion.component _ 0 β = 0) {r : k}
    (h1 : GradedCompletion.component _ 1 β = r • of k _ SmallDiagram.strut) (D : TangleDiagram S) :
    edgeInserted k β κ D.degree D = r ^ D.degree • of k κ D := by
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  obtain rfl : D.degree = n := by
    have hn := hc.two_mul
    rw [Nat.card_eq_fintype_card, Fintype.card_sum] at hn
    rw [degree]
    omega
  rw [edgeInserted_eq k β κ _ hc, seriesAtCuts,
    Finset.sum_eq_single (fun _ => 1) (fun d hd hne => ?_)
      fun hd => absurd (Finset.Nat.mem_antidiagonalTuple.mpr (by simp)) hd]
  · have e : (List.ofFn fun i : Fin D.degree =>
          atChord k i (GradedCompletion.component _ 1 β)).prod = r ^ D.degree •
          (List.ofFn fun i : Fin D.degree => atChord k i (of k _ SmallDiagram.strut)).prod := by
      have hr := List.smul_prod (List.ofFn fun i : Fin D.degree =>
        atChord k i (of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut)) r
      rw [List.length_ofFn, List.map_ofFn] at hr
      rw [hr, h1]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i => map_smul _ _ _))
    have e' := cutValue_struts k κ D c
    rw [cutValue] at e' ⊢
    rw [e, map_smul, e', smul_comm, inv_smul_smul₀ (pow_ne_zero _ two_ne_zero)]
  · obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by
      by_contra hall
      have hle : ∀ i ∈ Finset.univ, 1 ≤ d i := fun i _ =>
        Nat.one_le_iff_ne_zero.mpr fun h => hall ⟨i, h⟩
      refine hne (funext fun i => ((Finset.sum_eq_sum_iff_of_le hle).mp ?_ i
        (Finset.mem_univ i)).symm)
      rw [Finset.Nat.mem_antidiagonalTuple.mp hd, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hi, h0, map_zero]⟩)

end Jacobi

end
