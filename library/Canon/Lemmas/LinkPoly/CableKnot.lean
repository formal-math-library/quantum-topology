import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.StateSumBridge
import Canon.Lemmas.StateCircles.CableStrands
import Canon.LinkPoly.MultiBracket

/-!
# Diagrams of knots: the two directions of the strand, and the diagram without crossings

An orientation of a diagram with one component divides the darts into two classes, the darts at
which the strand leaves its crossing and those at which it arrives.  Walking along the strand in
one direction (an arc, then straight across the crossing) runs through all darts of one class:
`Diagram.PD.sameCycle_baseStrandPerm`.  A diagram with one component and a crossing has no
closed curve without crossings (`Diagram.PD.loops_eq_zero_of_numComponents_eq_one`), and both
classes of darts are inhabited (`Diagram.PD.exists_out_eq`).

On a diagram with one component and no crossing, the round circle, the Kauffman multi-bracket
of a polynomial is its value at the loop value `-A ^ 2 - A ^ (-2)`
(`LinkPoly.multiBracket_eq_eval_of_numCrossings_eq_zero`).
-/

namespace Diagram

namespace PD

open Equiv StateCircles

variable (D : PD)

/-- A step along a strand of the diagram: along an arc, then straight across the crossing. -/
theorem baseStrandPerm_isBase : Cable.baseStrandPerm D.isBase = D.oppPerm * D.edgePerm := by
  refine Equiv.ext fun d => ?_
  rw [Cable.baseStrandPerm_apply, smooth_false_smooth_true]
  rfl

/-- A diagram with one component and a crossing has no closed curve without crossings. -/
theorem loops_eq_zero_of_numComponents_eq_one (h1 : D.numComponentsB = 1)
    (h0 : 0 < D.numCrossings) : D.loops = 0 := by
  by_contra hl
  have hc : Fintype.card D.Component = 1 := by rw [D.card_component, h1]
  have hs := Fintype.card_le_one_iff_subsingleton.1 hc.le
  exact D.componentOf_ne_loopComponent ((⟨0, h0⟩, 0) : D.Dart) ⟨0, Nat.pos_of_ne_zero hl⟩
    (Subsingleton.elim _ _)

/-- On an oriented diagram with a crossing, the strand leaves its crossing at some dart and
arrives at some dart. -/
theorem exists_out_eq (o : D.Orientation) (h0 : 0 < D.numCrossings) (v : Bool) :
    ∃ d : D.Dart, o.out d = v := by
  by_cases h : o.out ((⟨0, h0⟩, 0) : D.Dart) = v
  · exact ⟨_, h⟩
  · refine ⟨D.edge (⟨0, h0⟩, 0), ?_⟩
    rw [o.out_edge]
    revert h
    cases o.out ((⟨0, h0⟩, 0) : D.Dart) <;> cases v <;> simp

/-- **The strand of a knot diagram runs through all darts of one direction.**  On an oriented
diagram with one component, two darts at which the strand has the same direction (it leaves
its crossing at both, or arrives at both) are joined by walking along the strand: an arc, then
straight across the crossing, repeatedly. -/
theorem sameCycle_baseStrandPerm (o : D.Orientation) (h1 : D.numComponentsB = 1) (d d' : D.Dart)
    (h : o.out d = o.out d') : (Cable.baseStrandPerm D.isBase).SameCycle d d' := by
  rw [baseStrandPerm_isBase]
  have hc : Fintype.card D.Component = 1 := by rw [D.card_component, h1]
  have hs := Fintype.card_le_one_iff_subsingleton.1 hc.le
  have hstep : ∀ x, o.out ((D.oppPerm * D.edgePerm) x) = o.out x := by
    intro x
    show o.out (D.opp (D.edge x)) = o.out x
    rw [o.out_opp, o.out_edge, Bool.not_not]
  have hinv : ∀ x, o.out ((D.oppPerm * D.edgePerm)⁻¹ x) = o.out x := by
    intro x
    have e : (D.oppPerm * D.edgePerm) ((D.oppPerm * D.edgePerm)⁻¹ x) = x := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    rw [← hstep ((D.oppPerm * D.edgePerm)⁻¹ x), e]
  have hz : ∀ (i : ℤ) (x : D.Dart), o.out (((D.oppPerm * D.edgePerm) ^ i) x) = o.out x := by
    intro i
    induction i using Int.induction_on with
    | zero => intro x; simp
    | succ i ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih, hstep]
    | pred i ih => intro x; rw [zpow_sub_one, Perm.mul_apply, ih, hinv]
  rcases (D.componentOf_eq_iff_sameCycle d d').1 (Subsingleton.elim _ _) with hsc | hsc
  · exact hsc
  · obtain ⟨i, hi⟩ := hsc
    have e := hz i d
    rw [hi, o.out_edge, ← h] at e
    cases hd : o.out d <;> rw [hd] at e <;> simp at e

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial

/-- **The multi-bracket on the round circle.**  On a diagram with one component and no
crossing the Kauffman multi-bracket of a polynomial is the value of the polynomial at the loop
value `-A ^ 2 - A ^ (-2)`. -/
theorem multiBracket_eq_eval_of_numCrossings_eq_zero (D : PD) (h0 : D.numCrossings = 0)
    (h1 : D.numComponentsB = 1) (p : ℤ[T;T⁻¹][X]) :
    multiBracket D (fun _ => p) = p.eval StateSum.loopValue := by
  have hc : Fintype.card D.Component = 1 := by rw [D.card_component, h1]
  have hX : (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
      ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) = StateSum.loopValue := by
    rw [unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow]
    rfl
  unfold multiBracket multiBracketAt
  rw [sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero _ D h0,
    Finset.prod_const, Finset.card_univ, hc, pow_one, hX]

end LinkPoly
