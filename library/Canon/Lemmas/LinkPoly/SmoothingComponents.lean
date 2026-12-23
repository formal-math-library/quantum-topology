/-
The number of components of a diagram with one crossing smoothed.
-/
import Canon.Lemmas.LinkPoly.MarkingSmooth
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.Component

/-!
# The components of a diagram with one crossing smoothed

If one component of a link diagram passes twice through a crossing, the smoothing of the crossing
that respects a direction of this component splits it in two, and the other smoothing, which
reverses a part of the component, keeps it in one piece.

The count goes through the permutation of the darts of the diagram that follows an arc and then
the smoothing at the crossing, or the passage through any other crossing: it has the cycles of
the smoothed diagram, and it differs from the passage from a dart to the next by two
transpositions.

## Main results

* `LinkPoly.Descent.numCycles_nextPass_resolve_add`: the count of the curves of a smoothed
  diagram inside the diagram.
* `LinkPoly.Descent.numComponents_resolve_of_sameCycle_opp`,
  `LinkPoly.Descent.numComponents_resolve_of_sameCycle`: the two cases, in terms of the passage
  from a dart to the next.
* `LinkPoly.Descent.numComponents_resolve_orientedState_of_componentOf_eq`,
  `LinkPoly.Descent.numComponents_resolve_not_orientedState_of_componentOf_eq`: the same for the
  two smoothings of a self-crossing of an oriented diagram.
-/

namespace LinkPoly

namespace Descent

open Diagram PD Equiv

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The products of two permutations in the two orders have the same number of cycles. -/
theorem numCycles_mul_comm (a b : Perm α) : numCycles (a * b) = numCycles (b * a) :=
  numCycles_eq_of_conj b (a * b) (b * a) fun _ => rfl

/-- Multiplying a permutation by the transposition of two points of different cycles removes a
cycle. -/
theorem numCycles_mul_swap_of_not_sameCycle (f : Perm α) {x y : α} (h : ¬ f.SameCycle x y) :
    numCycles (f * swap x y) + 1 = numCycles f := by
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  exact Equiv.Perm.card_cycles_mul_swap_of_not_sameCycle f h

/-- Two points of different cycles of `f` lie on one cycle of `f * swap x y`, and so do all the
points of their two cycles. -/
theorem sameCycle_mul_swap_of_not_sameCycle (f : Perm α) {x y u v : α}
    (h : ¬ f.SameCycle x y) (hu : f.SameCycle x u) (hv : f.SameCycle y v) :
    (f * swap x y).SameCycle u v := by
  have e : f * swap x y = swap (f x) (f y) * f := by
    rw [Equiv.mul_swap_eq_swap_mul]
  have h' : ¬ f.SameCycle (f x) (f y) := fun h' =>
    h (Perm.sameCycle_apply_left.mp (Perm.sameCycle_apply_right.mp h'))
  have h1 := Equiv.Perm.sameCycle_swap_mul_of_not_sameCycle f h'
  have hle := Equiv.Perm.sameCycle_setoid_le_swap_mul f h1
  rw [e]
  have a1 : (swap (f x) (f y) * f).SameCycle u (f x) :=
    hle ((hu.symm.trans (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl f x))))
  have a2 : (swap (f x) (f y) * f).SameCycle (f y) v :=
    hle ((Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl f y)).trans hv)
  exact (a1.trans h1).trans a2

/-- Let `e` be a pairing and let `a`, `b` be partners in another pairing `S`.  Cutting the pair
`a`, `b` out of `e` turns `a` and `b` into fixed points of `S * e`: the number of cycles grows by
two, unless `a` and `b` were already partners in `e`, in which case nothing changes. -/
theorem numCycles_mul_detach_add {e S : α → α} (he : Function.Involutive e)
    (hne : ∀ d, e d ≠ d) (hS : Function.Involutive S) {a b : α} (hab : a ≠ b)
    (hSa : S a = b) :
    numCycles (hS.toPerm S * (detach_involutive he a b).toPerm _) + (if e a = b then 2 else 0) =
      numCycles (hS.toPerm S * he.toPerm e) + 2 := by
  have hSb : S b = a := by rw [← hSa, hS]
  by_cases h : e a = b
  · have h1 : (detach_involutive he a b).toPerm _ = he.toPerm e := by
      ext d
      exact congrFun (detach_of_eq he h) d
    rw [h1, if_pos h]
  · rw [if_neg h, add_zero]
    have hba : a ≠ e b := fun h' => h (by rw [h', he])
    have hdet : (detach_involutive he a b).toPerm _ =
        swap a (e b) * he.toPerm e * swap a (e b) := by
      ext d
      rfl
    have hcomm : swap a (e b) * he.toPerm e = he.toPerm e * swap (e a) b := by
      rw [Equiv.mul_swap_eq_swap_mul]
      simp only [Function.Involutive.coe_toPerm, he a]
    have key : hS.toPerm S * (detach_involutive he a b).toPerm _ =
        hS.toPerm S * he.toPerm e * swap (e a) b * swap a (e b) := by
      rw [hdet, hcomm, mul_assoc, mul_assoc, mul_assoc]
    have c1 : (hS.toPerm S * he.toPerm e).SameCycle (e a) b := by
      refine ⟨1, ?_⟩
      rw [zpow_one, Perm.mul_apply, Function.Involutive.coe_toPerm,
        Function.Involutive.coe_toPerm, he, hSa]
    have c2 : (hS.toPerm S * he.toPerm e * swap (e a) b).SameCycle a (e b) := by
      refine Perm.SameCycle.symm ⟨1, ?_⟩
      rw [zpow_one, Perm.mul_apply, Perm.mul_apply, Function.Involutive.coe_toPerm,
        Function.Involutive.coe_toPerm,
        swap_apply_of_ne_of_ne (fun h' => hab (he.injective h').symm) (hne b), he, hSb]
    rw [key, numCycles_mul_swap_add_one _ c2 hba, numCycles_mul_swap_add_one _ c1 h]

end Count

section Pairing

variable (D : PD) (c : D.Crossing) (b : Bool)

/-- A smoothing joins the opposite darts of two darts that it joins. -/
theorem smooth_opp (s : D.State) (d : D.Dart) : D.smooth s (D.opp d) = D.opp (D.smooth s d) := by
  obtain ⟨c, i⟩ := d
  have h1 : D.isOver (c, i + 2) = D.isOver (c, i) := by
    have h := D.isOver_rot c (i + 1)
    rw [D.isOver_rot c i, Bool.not_not, add_assoc] at h
    exact h
  have key : ∀ i : ZMod 4, i + 2 + 1 = i + 1 + 2 ∧ i + 2 - 1 = i - 1 + 2 := by decide
  show (if D.isOver (c, i + 2) = s c then (c, i + 2 + 1) else (c, i + 2 - 1)) =
    D.opp (if D.isOver (c, i) = s c then (c, i + 1) else (c, i - 1))
  rw [h1]
  split_ifs
  · exact congrArg (Prod.mk c) (key i).1
  · exact congrArg (Prod.mk c) (key i).2

/-- The pairing of the darts which joins the darts at the crossing `c` as the smoothing of `c`
does and every other dart to the opposite dart: with the arcs of the diagram it traces the
curves of the diagram with `c` smoothed. -/
def smoothOpp (d : D.Dart) : D.Dart :=
  if d.1 = c then D.smooth (fun _ => b) d else D.opp d

/-- Following the smoothing at `c` and passing through the other crossings is a pairing. -/
theorem smoothOpp_involutive : Function.Involutive (smoothOpp D c b) := by
  intro d
  by_cases hd : d.1 = c
  · have h1 : smoothOpp D c b d = D.smooth (fun _ => b) d := if_pos hd
    rw [h1]
    exact (if_pos ((D.smooth_fst _ d).trans hd)).trans (D.smooth_involutive _ d)
  · have h1 : smoothOpp D c b d = D.opp d := if_neg hd
    rw [h1]
    exact (if_neg hd).trans (D.opp_opp d)

/-- **The curves of a smoothed diagram, counted in the diagram.**  The passage from a dart to the
next in the diagram with the crossing `c` smoothed has as many cycles as the permutation of the
darts of `D` that follows an arc and then the smoothing at `c` or the passage through another
crossing, less two for each circle without crossings that the smoothing closes up. -/
theorem numCycles_nextPass_resolve_add :
    numCycles (nextPass (D.resolve c b)) + 2 * D.resolveLoops c b =
      numCycles ((smoothOpp_involutive D c b).toPerm _ * D.edgePerm) := by
  obtain ⟨n1, -, -, -, -, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have he : Function.Involutive D.edge := D.edge_edge
  have he1 := detach_involutive he (c, 0) (D.smooth (fun _ => b) (c, 0))
  have e1 := numCycles_mul_detach_add he D.edge_ne (smoothOpp_involutive D c b) n1
    (if_pos rfl : smoothOpp D c b (c, 0) = D.smooth (fun _ => b) (c, 0))
  have e2 := numCycles_mul_detach_add he1 (detach_ne D.edge_ne _ _) (smoothOpp_involutive D c b)
    n6 (if_pos rfl : smoothOpp D c b (c, 2) = D.smooth (fun _ => b) (c, 2))
  have hL := D.resolveLoops_eq_detach c b
  -- the darts at `c` are fixed points, the others are the darts of the smoothed diagram
  have hcard : Nat.card {d : D.Dart // d ∉ Set.range (D.resolveDart c b)} = 4 := by
    have h1 := D.card_darts_mem (cs := [c]) (List.nodup_singleton _)
    rw [List.length_singleton, mul_one] at h1
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun d => ?_)).trans h1
    rw [List.mem_singleton]
    constructor
    · intro h
      by_contra hd
      exact h (D.exists_resolveDart_eq c b hd)
    · rintro h ⟨u, rfl⟩
      exact D.resolveDart_fst_ne c b u h
  have hE : ∀ d, detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
      (D.smooth (fun _ => b) (c, 2)) d = D.resolveEdge c b d := fun d =>
    (congrFun (D.resolveEdge_eq_detach c b) d).symm
  have e3 := numCycles_eq_add_card_not_range
    ((D.resolve c b).oppPerm * (D.resolve c b).edgePerm)
    ((smoothOpp_involutive D c b).toPerm _ * (detach_involutive he1 (c, 2)
      (D.smooth (fun _ => b) (c, 2))).toPerm _)
    (D.resolveDart c b) (D.resolveDart_injective c b)
    (fun y => by
      show smoothOpp D c b (detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
        (D.smooth (fun _ => b) (c, 2)) (D.resolveDart c b y)) = _
      rw [hE, ← D.resolveDart_edge]
      exact if_neg (D.resolveDart_fst_ne c b _))
    (fun x hx => by
      have hxc : x.1 = c := by
        by_contra h
        exact hx (D.exists_resolveDart_eq c b h)
      show smoothOpp D c b (detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
        (D.smooth (fun _ => b) (c, 2)) x) = x
      rw [hE]
      have h1 : D.resolveEdge c b x = D.smooth (fun _ => b) x := if_pos hxc
      rw [h1]
      exact (if_pos ((D.smooth_fst _ x).trans hxc)).trans (D.smooth_involutive _ x))
  rw [hcard] at e3
  have e4 : numCycles (nextPass (D.resolve c b)) =
      numCycles ((D.resolve c b).oppPerm * (D.resolve c b).edgePerm) :=
    numCycles_mul_comm _ _
  have e5 : (he.toPerm D.edge : Perm D.Dart) = D.edgePerm := rfl
  rw [e5] at e1
  rw [e4, hL]
  split_ifs at e1 e2 ⊢ <;> omega

end Pairing

section Components

variable (D : PD) (c : D.Crossing) (b : Bool)

/-- The pairing that follows the smoothing at `c` and passes through the other crossings is the
passage to the opposite dart, corrected at the four darts at `c`. -/
theorem smoothOpp_eq_mul_swap {p : D.Dart} (hp : p.1 = c) :
    (smoothOpp_involutive D c b).toPerm _ =
      D.oppPerm * swap p (D.opp (D.smooth (fun _ => b) p)) *
        swap (D.opp p) (D.smooth (fun _ => b) p) := by
  obtain ⟨c', i⟩ := p
  obtain rfl : c' = c := hp
  have hS : ∀ k : ZMod 4, D.smooth (fun _ => b) (c', k) =
      (c', if (decide (k = 1 ∨ k = 3) == D.oddOver c') = b then k + 1 else k - 1) := by
    intro k
    unfold smooth
    rw [D.isOver_eq c' k]
    split_ifs <;> rfl
  have key : ∀ (v b : Bool) (i j : ZMod 4),
      (if (decide (j = 1 ∨ j = 3) == v) = b then j + 1 else j - 1) =
        swap i ((if (decide (i = 1 ∨ i = 3) == v) = b then i + 1 else i - 1) + 2)
          (swap (i + 2) (if (decide (i = 1 ∨ i = 3) == v) = b then i + 1 else i - 1) j) + 2 := by
    decide
  refine Equiv.ext fun d => ?_
  by_cases hd : d.1 = c'
  · obtain ⟨c'', j⟩ := d
    obtain rfl : c'' = c' := hd
    have h1 : (smoothOpp_involutive D c'' b).toPerm _ (c'', j) =
        D.smooth (fun _ => b) (c'', j) := if_pos rfl
    rw [h1, Perm.mul_apply, Perm.mul_apply, hS, hS]
    show _ = D.opp (swap ((c'', i) : D.Dart) (c'', _ + 2) (swap ((c'', i + 2) : D.Dart) (c'', _)
      (c'', j)))
    rw [← (Prod.mk_right_injective c'').map_swap, ← (Prod.mk_right_injective c'').map_swap]
    exact congrArg (Prod.mk c'') (key (D.oddOver c'') b i j)
  · have h1 : (smoothOpp_involutive D c' b).toPerm _ d = D.opp d := if_neg hd
    have h2 : swap (D.opp (c', i)) (D.smooth (fun _ => b) (c', i)) d = d :=
      swap_apply_of_ne_of_ne (fun h => hd (by rw [h]; rfl))
        (fun h => hd (by rw [h]; exact D.smooth_fst _ _))
    have h3 : swap ((c', i) : D.Dart) (D.opp (D.smooth (fun _ => b) (c', i))) d = d :=
      swap_apply_of_ne_of_ne (fun h => hd (by rw [h]))
        (fun h => hd (by rw [h]; exact D.smooth_fst _ _))
    rw [h1, Perm.mul_apply, Perm.mul_apply, h2, h3]
    rfl

/-- The curves of the diagram with `c` smoothed are counted by the passage from a dart to the
next, corrected by two transpositions of darts at `c`. -/
theorem numCycles_nextPass_resolve_add_eq {p : D.Dart} (hp : p.1 = c) :
    numCycles (nextPass (D.resolve c b)) + 2 * D.resolveLoops c b =
      numCycles (nextPass D * swap p (D.opp (D.smooth (fun _ => b) p)) *
        swap (D.opp p) (D.smooth (fun _ => b) p)) := by
  rw [numCycles_nextPass_resolve_add, smoothOpp_eq_mul_swap D c b hp, numCycles_mul_comm,
    ← mul_assoc, ← mul_assoc]
  rfl

/-- A strand does not pass through a crossing in both directions along the same dart: a dart
and its opposite lie on different cycles of the passage from a dart to the next. -/
theorem not_sameCycle_opp (d : D.Dart) : ¬ (nextPass D).SameCycle d (D.opp d) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  intro h
  have h1 := out_of_sameCycle o h
  rw [o.out_opp] at h1
  cases h2 : o.out d <;> simp [h2] at h1

variable {D c b}

/-- The dart opposite to the partner of `p` in a smoothing is not `p`. -/
theorem opp_smooth_ne (s : D.State) (p : D.Dart) : D.opp (D.smooth s p) ≠ p := by
  intro h
  have h' := congrArg Prod.snd h
  have key : ∀ i : ZMod 4, i + 1 + 2 ≠ i ∧ i - 1 + 2 ≠ i := by decide
  unfold smooth at h'
  split_ifs at h'
  · exact (key p.2).1 h'
  · exact (key p.2).2 h'

/-- **A smoothing that splits a component.**  If the strand that arrives at the dart `p` of the
crossing `c` leaves `c` later at the partner of `p` in the smoothing, so that the smoothing
respects a direction of the component through `c`, then the diagram with `c` smoothed has one
component more. -/
theorem numComponents_resolve_of_sameCycle_opp {p : D.Dart} (hp : p.1 = c)
    (h : (nextPass D).SameCycle p (D.opp (D.smooth (fun _ => b) p))) :
    (D.resolve c b).numComponentsB = D.numComponentsB + 1 := by
  have hne : p ≠ D.opp (D.smooth (fun _ => b) p) := (opp_smooth_ne _ p).symm
  have hne' : D.opp p ≠ D.smooth (fun _ => b) p := fun h' => hne (by rw [← h', D.opp_opp])
  have h1 := numCycles_mul_swap_add_one (nextPass D) h hne
  have h2 : (nextPass D).SameCycle (D.opp p) (D.smooth (fun _ => b) p) := by
    have := sameCycle_opp h
    rwa [D.opp_opp] at this
  have h3 : (nextPass D * swap p (D.opp (D.smooth (fun _ => b) p))).SameCycle (D.opp p)
      (D.smooth (fun _ => b) p) := by
    refine sameCycle_of_agree (fun u => (nextPass D).SameCycle (D.opp p) u)
      (fun u hu => Perm.sameCycle_apply_right.mpr hu) (fun u hu => ?_)
      (Perm.SameCycle.refl _ _) h2
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne]
    · rintro rfl
      exact not_sameCycle_opp D u hu.symm
    · rintro rfl
      exact not_sameCycle_opp D p (h.trans hu.symm)
  have h4 := numCycles_mul_swap_add_one _ h3 hne'
  have h5 := numCycles_nextPass_resolve_add_eq D c b hp
  have c1 : ∀ E : PD, numCycles (E.oppPerm * E.edgePerm) = numCycles (nextPass E) := fun E =>
    numCycles_mul_comm _ _
  show numCycles ((D.resolve c b).oppPerm * (D.resolve c b).edgePerm) / 2 +
    (D.loops + D.resolveLoops c b) = numCycles (D.oppPerm * D.edgePerm) / 2 + D.loops + 1
  rw [c1, c1]
  omega

/-- **A smoothing that keeps the number of components.**  If the strand that arrives at the
dart `p` of the crossing `c` arrives later at the partner of `p` in the smoothing, so that the
smoothing reverses a part of the component through `c`, then the diagram with `c` smoothed has
as many components as the diagram. -/
theorem numComponents_resolve_of_sameCycle {p : D.Dart} (hp : p.1 = c)
    (h : (nextPass D).SameCycle p (D.smooth (fun _ => b) p)) :
    (D.resolve c b).numComponentsB = D.numComponentsB := by
  have hne' : D.opp p ≠ D.smooth (fun _ => b) p := fun h' =>
    opp_smooth_ne _ p (by rw [← h', D.opp_opp])
  have hnot : ¬ (nextPass D).SameCycle p (D.opp (D.smooth (fun _ => b) p)) := fun h' =>
    not_sameCycle_opp D _ (h.symm.trans h')
  have h1 := numCycles_mul_swap_of_not_sameCycle (nextPass D) hnot
  have h2 : (nextPass D).SameCycle (D.opp (D.smooth (fun _ => b) p)) (D.opp p) :=
    (sameCycle_opp h).symm
  have h3 := (sameCycle_mul_swap_of_not_sameCycle (nextPass D) hnot h h2).symm
  have h4 := numCycles_mul_swap_add_one _ h3 hne'
  have h5 := numCycles_nextPass_resolve_add_eq D c b hp
  have c1 : ∀ E : PD, numCycles (E.oppPerm * E.edgePerm) = numCycles (nextPass E) := fun E =>
    numCycles_mul_comm _ _
  show numCycles ((D.resolve c b).oppPerm * (D.resolve c b).edgePerm) / 2 +
    (D.loops + D.resolveLoops c b) = numCycles (D.oppPerm * D.edgePerm) / 2 + D.loops
  rw [c1, c1]
  omega

/-- The two smoothings of a crossing join a dart to two opposite darts. -/
theorem smooth_not (b : Bool) (p : D.Dart) :
    D.smooth (fun _ => !b) p = D.opp (D.smooth (fun _ => b) p) := by
  obtain ⟨c, i⟩ := p
  have key : ∀ i : ZMod 4, i - 1 = i + 1 + 2 ∧ i + 1 = i - 1 + 2 := by decide
  show (if D.isOver (c, i) = !b then (c, i + 1) else (c, i - 1)) =
    D.opp (if D.isOver (c, i) = b then (c, i + 1) else (c, i - 1))
  by_cases h : D.isOver (c, i) = b
  · rw [if_pos h, if_neg (by rw [h]; cases b <;> decide)]
    exact congrArg (Prod.mk c) (key i).1
  · rw [if_neg h, if_pos (by revert h; cases D.isOver (c, i) <;> cases b <;> decide)]
    exact congrArg (Prod.mk c) (key i).2

/-- Two darts lie on one component exactly when the strand that arrives at the first arrives
at the second or leaves at the second. -/
theorem componentOf_eq_iff_sameCycle_nextPass (D : PD) (d d' : D.Dart) :
    D.componentOf d = D.componentOf d' ↔
      (nextPass D).SameCycle d d' ∨ (nextPass D).SameCycle d (D.opp d') := by
  have hinv : D.oppPerm * D.edgePerm = (nextPass D)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    refine Equiv.ext fun x => ?_
    show D.opp (D.edge (D.edge (D.opp x))) = x
    rw [D.edge_edge, D.opp_opp]
  have h : D.edge d' = nextPass D (D.opp d') := by rw [nextPass_apply, D.opp_opp]
  rw [D.componentOf_eq_iff_sameCycle, hinv, Perm.sameCycle_inv, Perm.sameCycle_inv, h,
    Perm.sameCycle_apply_right]

/-- At every crossing of an oriented diagram the strands arrive at two darts, one on each of
the two strands through the crossing. -/
theorem exists_out_eq_false (o : D.Orientation) (c : D.Crossing) :
    ∃ p q : D.Dart, p.1 = c ∧ q.1 = c ∧ p ≠ q ∧ o.out p = false ∧ o.out q = false ∧
      D.componentOf p = D.componentOf (c, 0) ∧ D.componentOf q = D.componentOf (c, 1) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) →
      ∃ i j : ZMod 4, f i = false ∧ f j = false ∧ i ≠ j ∧ (i = 0 ∨ i = 2) ∧
        (j = 1 ∨ j = 3) := by
    decide
  obtain ⟨i, j, hi, hj, hij, hi', hj'⟩ :=
    key (fun k => o.out (c, k)) (fun k => o.out_opp (c, k))
  refine ⟨(c, i), (c, j), rfl, rfl, fun h => hij (congrArg Prod.snd h), hi, hj, ?_, ?_⟩
  · rcases hi' with rfl | rfl
    · rfl
    · exact D.componentOf_opp (c, 0)
  · rcases hj' with rfl | rfl
    · rfl
    · exact D.componentOf_opp (c, 1)

/-- **The smoothing of a self-crossing that respects an orientation.**  If the two strands
through the crossing `c` belong to one component, the smoothing of `c` that respects an
orientation of the diagram splits this component in two. -/
theorem numComponents_resolve_orientedState_of_componentOf_eq (o : D.Orientation)
    {c : D.Crossing} (h : D.componentOf (c, 0) = D.componentOf (c, 1)) :
    (D.resolve c (D.orientedState o c)).numComponentsB = D.numComponentsB + 1 := by
  obtain ⟨p, q, hp, hq, hpq, hpo, hqo, hp0, hq1⟩ := exists_out_eq_false o c
  have hS := smooth_orientedState_eq_opp o c hp hq hpq (hqo.trans hpo.symm)
  rw [← hp0, ← hq1, componentOf_eq_iff_sameCycle_nextPass] at h
  refine numComponents_resolve_of_sameCycle_opp hp ?_
  rw [hS, D.opp_opp]
  rcases h with h | h
  · exact h
  · have h1 := out_of_sameCycle o h
    rw [o.out_opp, hqo, hpo] at h1
    exact absurd h1 (by decide)

/-- **The smoothing of a self-crossing that does not respect an orientation.**  If the two
strands through the crossing `c` belong to one component, the smoothing of `c` that does not
respect an orientation of the diagram keeps this component in one piece. -/
theorem numComponents_resolve_not_orientedState_of_componentOf_eq (o : D.Orientation)
    {c : D.Crossing} (h : D.componentOf (c, 0) = D.componentOf (c, 1)) :
    (D.resolve c (!D.orientedState o c)).numComponentsB = D.numComponentsB := by
  obtain ⟨p, q, hp, hq, hpq, hpo, hqo, hp0, hq1⟩ := exists_out_eq_false o c
  have hS := smooth_orientedState_eq_opp o c hp hq hpq (hqo.trans hpo.symm)
  rw [← hp0, ← hq1, componentOf_eq_iff_sameCycle_nextPass] at h
  refine numComponents_resolve_of_sameCycle hp ?_
  rw [smooth_not, hS, D.opp_opp]
  rcases h with h | h
  · exact h
  · have h1 := out_of_sameCycle o h
    rw [o.out_opp, hqo, hpo] at h1
    exact absurd h1 (by decide)

end Components

end Descent

end LinkPoly
