import Canon.Lemmas.Links3.Proofs.ColoredJones.CyclotomicExpansion
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.ColouredJonesSeries
import Canon.Lemmas.Links3.Proofs.WRT.KirbyBracket
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.AlternatingSum
import Canon.Published3.LinkPoly.SublinkJonesSeries

/-!
# Alternating sums over sublinks

A proof takes the alternating sum of the coloured Jones values of the sublinks of a diagram in the
colour of dimension two, the framings taken off. This is the official value of the link for Habiro's
colour `P_1`, with `4 h` in place of `h`: the proof puts `A = e^h`, and the official value has
`A = e^(h/4)`. The diagrams are those read from an oriented official code; by
`Published3.Links.toLinkDiagram_ofUnoriented` these are all planar diagrams.

## Main result

* `Published3.Links.altTwo_toLinkDiagram`
-/

open Finset LaurentPolynomial

namespace Published3.Links

/-- The alternating sum over the sublinks in a set of components is the official one, with `4 h` in
place of `h`. -/
theorem altTwo_toLinkDiagram (P : Diagram.PD) (o : P.Orientation) (S : Finset P.Component) :
    (P.toLinkDiagram o).altTwo (S.map (P.componentEquiv o).toEmbedding) =
      PowerSeries.rescale 4 (sublinkJonesSeries P o S) := by
  classical
  set e := P.componentEquiv o
  have h2 : Canon.bracketQInt 2 = T 2 + T (-2) := by
    simpa [Finset.sum_range_succ] using KirbyBracket.bracketQInt_eq_sum 1
  rw [Canon.LinkDiagram.altTwo, sublinkJonesSeries, ColouredJonesSeries.expSubst_eq, h2,
    rescale_expExpansion, show (4 * (1 / 4) : ℚ) = 1 by norm_num]
  refine congrArg _ (Finset.sum_equiv e.finsetCongr (fun U => by simp) fun U _ => ?_).symm
  have h := CyclotomicExpansion.framedColoredJones_toLinkDiagram P o
    fun k => if k ∈ U then 1 else 0
  have hn : (fun i => (if e.symm i ∈ U then 1 else 0) + 1) =
      fun i => if i ∈ e.finsetCongr U then 2 else 1 := funext fun i => by
    by_cases hi : e.symm i ∈ U <;> simp [hi, Equiv.finsetCongr_apply, Finset.mem_map_equiv]
  have hT : ∑ i, P.linking o i i * (((if i ∈ U then 1 else 0 : ℕ) : ℤ) *
      (((if i ∈ U then 1 else 0 : ℕ) : ℤ) + 2)) =
        3 * ∑ i ∈ e.finsetCongr U, (P.toLinkDiagram o).selfWrithe i := by
    rw [Equiv.finsetCongr_apply, Finset.sum_map, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Finset.sum_ite_mem univ U _).trans (by rw [Finset.univ_inter]))
    rw [Equiv.coe_toEmbedding, selfWrithe_toLinkDiagram]
    split_ifs
    · push_cast; ring
    · simp
  have hc : ∑ i, (if i ∈ U then 1 else 0) = U.card := by simp
  rw [hn, hT, hc] at h
  rw [h, Equiv.finsetCongr_apply, ← Finset.map_sdiff, Finset.card_map, ← mul_assoc (T _) (T _),
    ← T_add, neg_mul, neg_add_cancel, T_zero, one_mul]

end Published3.Links
