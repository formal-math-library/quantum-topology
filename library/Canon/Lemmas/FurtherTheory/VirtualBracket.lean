/-
The three rules of the bracket of a virtual link diagram.
-/
import Canon.Diagram.Resolve
import Canon.Lemmas.Diagram.StrandCount
import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Lemmas.Virtual.StateBands
import Canon.Virtual.ArrowPolynomial

/-!
# The rules of the bracket of a virtual link diagram

Replacing a classical crossing of a virtual diagram by one of its smoothings keeps the curves of
the states, so the bracket expands at that crossing; a disjoint circle adds one curve to each
state.

## Main results

* `FurtherTheory.VirtualBracket.numCircles_smoothed`: the curves of a state after one classical
  crossing has been smoothed as the state says.
* `FurtherTheory.VirtualBracket.bracket_expand`: the expansion at a classical crossing.
* `FurtherTheory.VirtualBracket.bracket_withCircle`, `bracket_false_withCircle`: a disjoint circle
  multiplies the bracket by `d`.
* `FurtherTheory.VirtualBracket.delta_mul_bracket`: the two normalisations compared.
* `FurtherTheory.VirtualBracket.bracket_of_isEmpty`: without classical crossings only the curves
  count.
-/

open Diagram LaurentPolynomial Virtual

namespace FurtherTheory.VirtualBracket

variable (D : LinkDiagram)

/-- The virtual diagram with its classical crossing `c` replaced by the `A`-smoothing, if `b` is
false, or by the `B`-smoothing; every other crossing keeps its kind. -/
def smoothed (c : D.ClassicalCrossing) (b : Bool) : LinkDiagram where
  code := D.code.resolve c.1 b
  isVirtual i := D.isVirtual (PD.skip c.1 i)
  oddOver_of_isVirtual i h := D.oddOver_of_isVirtual (PD.skip c.1 i) h

/-- The virtual diagram with one more circle, disjoint from the rest. -/
def withCircle : LinkDiagram where
  code := D.code.addLoop
  isVirtual := D.isVirtual
  oddOver_of_isVirtual i h := D.oddOver_of_isVirtual i h

variable {D}

/-- The restriction of a state to the crossings that are left. -/
def restrict (c : D.ClassicalCrossing) (b : Bool) (s : D.State) : (smoothed D c b).State :=
  fun i => s ⟨PD.skip c.1 i.1, i.2⟩

/-- At a crossing with the value `b` a state smooths as the constant state `b` of the code. -/
theorem smooth_apply_of_eq (c : D.ClassicalCrossing) {b : Bool} {s : D.State} (h : s c = b)
    (i : ZMod 4) : D.smooth s (c.1, i) = D.code.smooth (fun _ => b) (c.1, i) := by
  rw [← h]
  exact dif_pos c.2

/-- The pairings away from the smoothed crossing are those of the diagram. -/
theorem resolveDart_smooth (c : D.ClassicalCrossing) (b : Bool) (s : D.State)
    (x : (smoothed D c b).code.Dart) :
    D.code.resolveDart c.1 b ((smoothed D c b).smooth (restrict c b s) x) =
      D.smooth s (D.code.resolveDart c.1 b x) := by
  obtain ⟨i, j⟩ := x
  by_cases h : D.isVirtual (PD.skip c.1 i) = false
  · have e1 : (smoothed D c b).smooth (restrict c b s) (i, j) =
        (smoothed D c b).code.smooth (fun _ => restrict c b s ⟨i, h⟩) (i, j) := dif_pos h
    have e2 : D.smooth s (PD.skip c.1 i, j) =
        D.code.smooth (fun _ => s ⟨PD.skip c.1 i, h⟩) (PD.skip c.1 i, j) := dif_pos h
    exact (congrArg (D.code.resolveDart c.1 b) e1).trans
      ((PD.resolveDart_smooth D.code c.1 b (fun _ => s ⟨PD.skip c.1 i, h⟩) (i, j)).trans e2.symm)
  · have e1 : (smoothed D c b).smooth (restrict c b s) (i, j) =
        (smoothed D c b).code.opp (i, j) := dif_neg h
    have e2 : D.smooth s (PD.skip c.1 i, j) = D.code.opp (PD.skip c.1 i, j) := dif_neg h
    exact (congrArg (D.code.resolveDart c.1 b) e1).trans e2.symm

/-- Smoothing a classical crossing as a state says keeps the number of curves of the state. -/
theorem numCircles_smoothed (c : D.ClassicalCrossing) {b : Bool} {s : D.State} (h : s c = b) :
    (smoothed D c b).numCircles (restrict c b s) = D.numCircles s := by
  set t : D.code.State := fun _ => b with ht
  set φ := D.code.resolveDart c.1 b
  have hS := D.smooth_involutive s
  have he1 := detach_involutive D.code.edge_edge (c.1, 0) (D.code.smooth t (c.1, 0))
  have hne1 := detach_ne D.code.edge_ne (c.1, 0) (D.code.smooth t (c.1, 0))
  have hE := detach_involutive he1 (c.1, 2) (D.code.smooth t (c.1, 2))
  obtain ⟨n1, -, -, -, -, n6⟩ := D.code.smooth_zero_two_ne t c.1
  have step1 := LinkPoly.Descent.numCycles_mul_detach_add D.code.edge_edge D.code.edge_ne hS n1
    (smooth_apply_of_eq c h 0)
  have step2 := LinkPoly.Descent.numCycles_mul_detach_add he1 hne1 hS n6
    (smooth_apply_of_eq c h 2)
  have hat : ∀ x : D.code.Dart, x ∉ Set.range φ → x.1 = c.1 := by
    intro x hx
    by_contra hxc
    exact hx (D.code.exists_resolveDart_eq c.1 b hxc)
  have step3 := numCycles_eq_add_card_not_range
    ((smoothed D c b).smoothPerm (restrict c b s) * (smoothed D c b).code.edgePerm)
    (hS.toPerm _ * hE.toPerm _) φ (D.code.resolveDart_injective c.1 b)
    (fun y => by
      change D.smooth s (detach (detach D.code.edge (c.1, 0) (D.code.smooth t (c.1, 0))) (c.1, 2)
          (D.code.smooth t (c.1, 2)) (φ y)) =
        φ ((smoothed D c b).smooth (restrict c b s) ((D.code.resolve c.1 b).edge y))
      have e := PD.resolveDart_edge D.code c.1 b y
      rw [PD.resolveEdge_eq_detach] at e
      exact ((congrArg (D.smooth s) e).symm.trans
        (resolveDart_smooth c b s ((D.code.resolve c.1 b).edge y)).symm))
    (fun x hx => by
      obtain ⟨j, i⟩ := x
      obtain rfl : j = c.1 := hat _ hx
      change D.smooth s (detach (detach D.code.edge (c.1, 0) (D.code.smooth t (c.1, 0))) (c.1, 2)
        (D.code.smooth t (c.1, 2)) (c.1, i)) = (c.1, i)
      rw [D.code.detach_smooth_eq_smooth t c.1 i, ← smooth_apply_of_eq c h i, hS])
  have hcard : Nat.card {x : D.code.Dart // x ∉ Set.range φ} = 4 := by
    have e : {x : D.code.Dart // x ∉ Set.range φ} ≃ ZMod 4 :=
      { toFun := fun x => x.1.2
        invFun := fun i => ⟨(c.1, i), fun ⟨y, hy⟩ =>
          D.code.resolveDart_fst_ne c.1 b y (congrArg Prod.fst hy)⟩
        left_inv := fun x => Subtype.ext (Prod.ext (hat x.1 x.2).symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  replace step3 := step3.trans (congrArg (_ + ·) hcard)
  have hD : D.numCircles s =
      numCycles (hS.toPerm _ * Function.Involutive.toPerm D.code.edge D.code.edge_edge) / 2 +
        D.code.loops := rfl
  have hD' : (smoothed D c b).numCircles (restrict c b s) =
      numCycles ((smoothed D c b).smoothPerm (restrict c b s) *
        (smoothed D c b).code.edgePerm) / 2 + (D.code.resolve c.1 b).loops := rfl
  rw [hD, hD', PD.loops_resolve, PD.resolveLoops_eq_detach]
  split_ifs at step1 step2 ⊢ <;> omega

/-- The classical crossings are `c` and those of the smoothed diagram. -/
noncomputable def crossingEquiv (c : D.ClassicalCrossing) (b : Bool) :
    Option (smoothed D c b).ClassicalCrossing ≃ D.ClassicalCrossing :=
  Equiv.ofBijective (fun o => o.elim c fun i => ⟨PD.skip c.1 i.1, i.2⟩) ⟨by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (PD.skip_ne c.1 j.1)
    · exact absurd (congrArg Subtype.val h) (PD.skip_ne c.1 i.1)
    · exact congrArg some (Subtype.ext (PD.skip_injective c.1 (congrArg Subtype.val h))), by
    intro j
    by_cases hj : j.1 = c.1
    · exact ⟨none, Subtype.ext hj.symm⟩
    · refine ⟨some ⟨PD.unskip c.1 j.1 hj, ?_⟩, Subtype.ext (PD.skip_unskip c.1 j.1 hj)⟩
      show D.isVirtual (PD.skip c.1 (PD.unskip c.1 j.1 hj)) = false
      rw [PD.skip_unskip]
      exact j.2⟩

/-- The exponent of a state, one crossing at a time. -/
theorem stateExponent_eq_sum (s : D.State) :
    D.stateExponent s = ∑ c, if s c then (-1 : ℤ) else 1 := by
  rw [LinkDiagram.stateExponent, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_neg, mul_one, Bool.not_eq_true]
  ring

/-- The exponent of a state is that of its restriction, one more or one less. -/
theorem stateExponent_smoothed (c : D.ClassicalCrossing) {b : Bool} {s : D.State} (h : s c = b) :
    D.stateExponent s =
      (if b then -1 else 1) + (smoothed D c b).stateExponent (restrict c b s) := by
  rw [stateExponent_eq_sum, stateExponent_eq_sum, ← (crossingEquiv c b).sum_comp,
    Fintype.sum_option, ← h]
  rfl

/-- The part of the bracket given by the states with the value `b` at `c`, in which `n` curves carry
the factor `f n`. -/
theorem sum_filter_eq_smoothed (f : ℕ → ℤ[T;T⁻¹]) (c : D.ClassicalCrossing) (b : Bool) :
    ∑ s : D.State with s c = b, T (D.stateExponent s) * f (D.numCircles s) =
      T (if b then -1 else 1) * ∑ s : (smoothed D c b).State,
        T ((smoothed D c b).stateExponent s) * f ((smoothed D c b).numCircles s) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun s _ => restrict c b s) (fun _ _ => Finset.mem_univ _)
    (fun s hs s' hs' e => funext fun j => ?_) (fun t _ => ?_) fun s hs => ?_
  · obtain ⟨o, rfl⟩ := (crossingEquiv c b).surjective j
    cases o with
    | none => exact (Finset.mem_filter.1 hs).2.trans (Finset.mem_filter.1 hs').2.symm
    | some i => exact congrFun e i
  · refine ⟨fun j => ((crossingEquiv c b).symm j).elim b t, ?_, funext fun i => ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show ((crossingEquiv c b).symm (crossingEquiv c b none)).elim b t = b
      rw [Equiv.symm_apply_apply]
      rfl
    · show ((crossingEquiv c b).symm (crossingEquiv c b (some i))).elim b t = t i
      rw [Equiv.symm_apply_apply]
      rfl
  · have h := (Finset.mem_filter.1 hs).2
    rw [stateExponent_smoothed c h, numCircles_smoothed c h, T_add, mul_assoc]

/-- The bracket at a classical crossing, in either normalisation, is `A` times that of the
`A`-smoothing plus `A⁻¹` times that of the `B`-smoothing. -/
theorem bracket_expand (c : D.ClassicalCrossing) (r : Bool) :
    D.bracket r =
      T 1 * (smoothed D c false).bracket r + T (-1) * (smoothed D c true).bracket r := by
  have h (f : ℕ → ℤ[T;T⁻¹]) := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : D.State => s c = false) fun s => T (D.stateExponent s) * f (D.numCircles s)
  simp only [Bool.not_eq_false, sum_filter_eq_smoothed] at h
  exact (h fun n => delta ^ (n - match r with | true => 1 | false => 0)).symm

/-- Some curve of the diagram: a crossing or a circle without crossings. -/
theorem one_le_numCircles (hD : 0 < D.code.numCrossings ∨ 0 < D.code.loops) (s : D.State) :
    1 ≤ D.numCircles s := by
  rw [LinkDiagram.numCircles_eq]
  rcases hD with h | h
  · have : Nonempty (Quotient (StateCircles.circleSetoid D.code.edge (D.smooth s))) :=
      ⟨Quotient.mk _ (⟨0, h⟩, 0)⟩
    have := Nat.card_pos (α := Quotient (StateCircles.circleSetoid D.code.edge (D.smooth s)))
    rw [StateCircles.numCircles]
    omega
  · omega

/-- A disjoint circle multiplies the bracket of a diagram with a curve by `d`. -/
theorem bracket_withCircle (hD : 0 < D.code.numCrossings ∨ 0 < D.code.loops) :
    (withCircle D).bracket = delta * D.bracket := by
  rw [LinkDiagram.bracket, LinkDiagram.bracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (s : D.State) _ => ?_
  have hn : (withCircle D).numCircles s = D.numCircles s + 1 := rfl
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (one_le_numCircles hD s)
  show T (D.stateExponent s) * delta ^ ((withCircle D).numCircles s - 1) = _
  rw [hn, hk, show 1 + k + 1 - 1 = k + 1 by omega, Nat.add_sub_cancel_left, pow_succ]
  ring

/-- A disjoint circle multiplies the unreduced bracket of every diagram by `d`. -/
theorem bracket_false_withCircle (D : LinkDiagram) :
    (withCircle D).bracket false = delta * D.bracket false := by
  rw [LinkDiagram.bracket, LinkDiagram.bracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (s : D.State) _ => ?_
  show T (D.stateExponent s) * delta ^ (D.numCircles s + 1) =
    delta * (T (D.stateExponent s) * delta ^ D.numCircles s)
  rw [pow_succ]
  ring

/-- A diagram without classical crossings and with `n + 1` curves has the bracket `d ^ n`. -/
theorem bracket_of_isEmpty [IsEmpty D.ClassicalCrossing] (n : ℕ)
    (hn : D.numCircles isEmptyElim = n + 1) : D.bracket = delta ^ n := by
  rw [LinkDiagram.bracket, Fintype.sum_unique,
    stateExponent_eq_sum]
  rw [show D.numCircles _ = n + 1 from (congrArg D.numCircles (Subsingleton.elim _ _)).trans hn]
  simp

/-- On a diagram with a curve `d` times the reduced bracket, which is one on a circle, is the
unreduced one, in which every curve carries a factor `d`. -/
theorem delta_mul_bracket (hD : 0 < D.code.numCrossings ∨ 0 < D.code.loops) :
    delta * D.bracket = D.bracket false := by
  rw [LinkDiagram.bracket, LinkDiagram.bracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (one_le_numCircles hD s), Nat.sub_zero]

end FurtherTheory.VirtualBracket
