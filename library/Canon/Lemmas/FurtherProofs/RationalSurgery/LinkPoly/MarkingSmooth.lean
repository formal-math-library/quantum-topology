/-
Smoothing a crossing through which one component of a marked diagram passes twice.
-/
import Canon.Lemmas.Diagram.ResolveOriented
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingOrder

/-!
# Smoothing a self-crossing of a marked diagram

Let one component of an oriented diagram pass twice through a crossing, at the darts `p` and `q`
at which it arrives there.  The smoothing of the crossing that respects the orientation cuts the
component in two: after it, a passage that was followed by `p` is followed by the passage after
`q`, and a passage that was followed by `q` by the passage after `p`.  The passages after `p` up
to `q` and the passages after `q` up to `p` become two components, or circles without crossings
when no passage is left on them.

## Main results

* `LinkPoly.Descent.resolveDart_nextPass_of_out`: the next passage in the smoothed diagram.
* `LinkPoly.Descent.isMarking_of_rel`: a criterion for times to be a marking, in terms of an
  equivalence relation that turns out to be "on one component".
* `LinkPoly.Descent.IsMarking.smoothed`: if `p` is the first or the last passage of its
  component, or if `q` is the passage after `p`, the restricted times are a marking of the
  smoothed diagram.
* `LinkPoly.Descent.isBad_smoothed`: the restricted times have the same bad crossings.
* `LinkPoly.Descent.numComponents_smoothed_of_sameCycle`: the smoothed diagram has one component
  more.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD Equiv

section CutPair

variable {α : Type*} [DecidableEq α]

/-- The permutation `f` with the points `p` and `q` taken out of their cycles: `p` and `q` become
fixed points, a point that `f` sent to `p` is sent to the image of `q`, and a point that `f` sent
to `q` is sent to the image of `p`. -/
def cutPair (f : Perm α) (p q : α) : Perm α :=
  f * swap (f.symm p) q * swap (f.symm q) p * swap p q

/-- The first of the two points taken out is a fixed point. -/
theorem cutPair_apply_left (f : Perm α) {p q : α} (hpq : p ≠ q) (hq : f q ≠ q) :
    cutPair f p q p = p := by
  have h1 : swap (f.symm q) p q = q :=
    swap_apply_of_ne_of_ne (fun h => hq (f.symm_apply_eq.mp h.symm).symm) (Ne.symm hpq)
  simp only [cutPair, Perm.mul_apply, swap_apply_left, h1, swap_apply_right, f.apply_symm_apply]

/-- The second of the two points taken out is a fixed point. -/
theorem cutPair_apply_right (f : Perm α) {p q : α} (hpq : p ≠ q) (hq : f q ≠ q) :
    cutPair f p q q = q := by
  have h1 : swap (f.symm p) q (f.symm q) = f.symm q :=
    swap_apply_of_ne_of_ne (fun h => hpq (f.symm.injective h).symm)
      (fun h => hq (f.symm_apply_eq.mp h).symm)
  simp only [cutPair, Perm.mul_apply, h1, swap_apply_right, f.apply_symm_apply]

/-- Away from the two points taken out: a point sent to `q` is now sent to the image of `p`, a
point sent to `p` to the image of `q`, and the other points keep their images. -/
theorem cutPair_apply_of_ne (f : Perm α) {p q u : α} (hpq : p ≠ q) (hp : f p ≠ p)
    (hup : u ≠ p) (huq : u ≠ q) :
    cutPair f p q u = if f u = q then f p else if f u = p then f q else f u := by
  have h0 : swap p q u = u := swap_apply_of_ne_of_ne hup huq
  have hp' : swap (f.symm p) q p = p :=
    swap_apply_of_ne_of_ne (fun h => hp (f.symm_apply_eq.mp h.symm).symm) hpq
  simp only [cutPair, Perm.mul_apply, h0]
  by_cases h1 : f u = q
  · have : u = f.symm q := by rw [← h1, f.symm_apply_apply]
    rw [if_pos h1, this, swap_apply_left, hp']
  · have h2 : swap (f.symm q) p u = u :=
      swap_apply_of_ne_of_ne (fun h => h1 (by rw [h, f.apply_symm_apply])) hup
    rw [if_neg h1, h2]
    by_cases h3 : f u = p
    · have : u = f.symm p := by rw [← h3, f.symm_apply_apply]
      rw [if_pos h3, this, swap_apply_left]
    · rw [if_neg h3, swap_apply_of_ne_of_ne (fun h => h3 (by rw [h, f.apply_symm_apply])) huq]

/-- Multiplying a permutation by the transposition of two different points of one of its cycles
adds a cycle. -/
theorem numCycles_mul_swap_add_one [Fintype α] (f : Perm α) {x y : α} (h : f.SameCycle x y)
    (hxy : x ≠ y) : numCycles (f * swap x y) = numCycles f + 1 := by
  rw [numCycles_eq_natCard, numCycles_eq_natCard]
  exact Equiv.Perm.card_cycles_mul_swap_of_sameCycle f h hxy

/-- Taking two different points of one cycle out of it: the two points become two cycles, and
the rest of the cycle falls into the points after `p` up to `q` and the points after `q` up to
`p`, each a cycle unless it is empty. -/
theorem numCycles_cutPair [Fintype α] (f : Perm α) {p q : α} (hpq : p ≠ q)
    (h : f.SameCycle p q) :
    numCycles (cutPair f p q) =
      numCycles f + 1 + (if f q = p then 0 else 1) + (if f p = q then 0 else 1) := by
  have hp : f p ≠ p := fun hp => hpq (h.eq_of_left hp)
  have hq : f q ≠ q := fun hq => hpq (h.symm.eq_of_left hq).symm
  -- first transposition
  have e1 : numCycles (f * swap (f.symm p) q) = numCycles f + (if f q = p then 0 else 1) := by
    by_cases h1 : f q = p
    · have : f.symm p = q := by rw [← h1, f.symm_apply_apply]
      rw [if_pos h1, this, swap_self]
      rfl
    · rw [if_neg h1]
      refine numCycles_mul_swap_add_one f ?_ fun h' => h1 (by rw [← h', f.apply_symm_apply])
      exact (Perm.sameCycle_symm_apply_left.mpr (Perm.SameCycle.refl f p)).trans h
  -- second transposition
  have a1 : (f * swap (f.symm p) q) (f.symm q) = q := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => hpq (f.symm.injective h).symm)
      (fun h => hq (f.symm_apply_eq.mp h).symm), f.apply_symm_apply]
  have a2 : (f * swap (f.symm p) q) q = p := by
    rw [Perm.mul_apply, swap_apply_right, f.apply_symm_apply]
  have e2 : numCycles (f * swap (f.symm p) q * swap (f.symm q) p) =
      numCycles (f * swap (f.symm p) q) + (if f p = q then 0 else 1) := by
    by_cases h1 : f p = q
    · have : f.symm q = p := by rw [← h1, f.symm_apply_apply]
      rw [if_pos h1, this, swap_self]
      rfl
    · rw [if_neg h1]
      refine numCycles_mul_swap_add_one _ ⟨2, ?_⟩ fun h' =>
        h1 (by rw [← h', f.apply_symm_apply])
      rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply, a1, a2]
  -- third transposition
  have a3 : (f * swap (f.symm p) q * swap (f.symm q) p) p = q := by
    rw [Perm.mul_apply, swap_apply_right, a1]
  have e3 : numCycles (cutPair f p q) =
      numCycles (f * swap (f.symm p) q * swap (f.symm q) p) + 1 :=
    numCycles_mul_swap_add_one _ ⟨1, by rw [zpow_one, a3]⟩ hpq
  rw [e3, e2, e1]
  omega

end CutPair

section Agree

variable {α : Type*} [Finite α]

/-- If two permutations agree on a set which the first maps into itself, two points of the set on
one cycle of the first lie on one cycle of the second. -/
theorem sameCycle_of_agree {f g : Perm α} (W : α → Prop) (hW : ∀ u, W u → W (f u))
    (hfg : ∀ u, W u → g u = f u) {u v : α} (hu : W u) (h : f.SameCycle u v) :
    g.SameCycle u v := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have key : ∀ n : ℕ, W ((f ^ n) u) ∧ (g ^ n) u = (f ^ n) u := by
    intro n
    induction n with
    | zero => exact ⟨hu, rfl⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih.2]
      exact ⟨hW _ ih.1, hfg _ ih.1⟩
  exact ⟨n, by rw [zpow_natCast, (key n).2]⟩

end Agree

section Darts

variable {D : PD} (o : D.Orientation)

/-- At a crossing the strands arrive at two darts and leave at two darts: a dart at the crossing
of `z` with the direction of `z` is `z` or the other dart `z'` with that direction. -/
theorem eq_or_eq_of_out_eq {z z' w : D.Dart} (hz' : z'.1 = z.1) (hw : w.1 = z.1) (hzz' : z ≠ z')
    (hout : o.out z' = o.out z) (hwo : o.out w = o.out z) : w = z ∨ w = z' := by
  obtain ⟨c, i⟩ := z
  obtain ⟨c', j⟩ := z'
  obtain ⟨c'', k⟩ := w
  obtain rfl : c' = c := hz'
  obtain rfl : c'' = c' := hw
  have key : ∀ i j k : ZMod 4, j ≠ i →
      k = i ∨ k = j ∨ j = i + 2 ∨ k = i + 2 ∨ k = j + 2 := by
    decide
  have hne : ∀ a b : ZMod 4, o.out (c'', a) = o.out (c'', b) → a ≠ b + 2 := by
    rintro a b h rfl
    have := o.out_opp (c'', b)
    rw [show D.opp (c'', b) = (c'', b + 2) from rfl, h] at this
    cases hb : o.out (c'', b) <;> simp [hb] at this
  rcases key i j k (fun h => hzz' (by rw [h])) with rfl | rfl | h | h | h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (hne j i hout)
  · exact absurd h (hne k i hwo)
  · exact absurd h (hne k j (hwo.trans hout.symm))

/-- The four darts at a crossing are the two darts at which the strands arrive and their
opposites. -/
theorem eq_or_eq_or_eq_opp_or_eq_opp {z z' w : D.Dart} (hz' : z'.1 = z.1) (hw : w.1 = z.1)
    (hzz' : z ≠ z') (hout : o.out z' = o.out z) :
    w = z ∨ w = z' ∨ w = D.opp z ∨ w = D.opp z' := by
  by_cases hwo : o.out w = o.out z
  · rcases eq_or_eq_of_out_eq o hz' hw hzz' hout hwo with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hwo' : o.out (D.opp w) = o.out z := by
      rw [o.out_opp]
      cases h1 : o.out w <;> cases h2 : o.out z <;> simp [h1, h2] at hwo ⊢
    rcases eq_or_eq_of_out_eq o hz' (w := D.opp w) hw hzz' hout hwo' with h | h
    · exact Or.inr (Or.inr (Or.inl (by rw [← h, D.opp_opp])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h, D.opp_opp])))

/-- The smoothing of a crossing that respects the orientation joins a dart to the opposite of
the other dart with the same direction. -/
theorem smooth_orientedState_eq_opp (c : D.Crossing) {z z' : D.Dart} (hz : z.1 = c)
    (hz' : z'.1 = c) (hzz' : z ≠ z') (hout : o.out z' = o.out z) :
    D.smooth (fun _ => D.orientedState o c) z = D.opp z' := by
  have h1 : (D.smooth (fun _ => D.orientedState o c) z).1 = (D.opp z).1 := D.smooth_fst _ z
  have h2 : o.out (D.smooth (fun _ => D.orientedState o c) z) = o.out (D.opp z) := by
    obtain ⟨c', i⟩ := z
    obtain rfl : c' = c := hz
    rw [D.out_smooth_orientedState c' o i, o.out_opp]
  have h3 : D.smooth (fun _ => D.orientedState o c) z ≠ D.opp z := by
    intro h
    have h' := congrArg Prod.snd h
    have key : ∀ i : ZMod 4, i + 1 ≠ i + 2 ∧ i - 1 ≠ i + 2 := by decide
    unfold smooth at h'
    split_ifs at h'
    · exact (key z.2).1 h'
    · exact (key z.2).2 h'
  rcases eq_or_eq_of_out_eq o (z := D.opp z) (z' := D.opp z') (hz'.trans hz.symm) h1
    (fun h => hzz' (by rw [← D.opp_opp z, h, D.opp_opp])) (by rw [o.out_opp, o.out_opp, hout])
    h2 with h | h
  · exact absurd h h3
  · exact h

/-- Following a strand backwards: the strand that leaves the opposite of the next passage after
`d` arrives next at the opposite of `d`. -/
theorem nextPass_opp_nextPass (d : D.Dart) : nextPass D (D.opp (nextPass D d)) = D.opp d := by
  rw [nextPass_apply, D.opp_opp, nextPass_apply, D.edge_edge]

/-- If two darts lie on one cycle of the passage from a dart to the next, so do their opposite
darts: the component is run through backwards. -/
theorem sameCycle_opp {p q : D.Dart} (h : (nextPass D).SameCycle p q) :
    (nextPass D).SameCycle (D.opp p) (D.opp q) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have key : ∀ (n : ℕ) (p : D.Dart),
      (nextPass D ^ n) (D.opp ((nextPass D ^ n) p)) = D.opp p := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      have h1 : (nextPass D ^ (n + 1)) p = (nextPass D ^ n) (nextPass D p) := by
        rw [pow_succ, Perm.mul_apply]
      rw [h1, pow_succ', Perm.mul_apply, ih, nextPass_opp_nextPass]
  exact Perm.SameCycle.symm ⟨n, by rw [zpow_natCast, key]⟩

end Darts

section Smoothed

variable {D : PD} (o : D.Orientation) (c : D.Crossing)

/-- The next passage in a smoothed diagram, read in the diagram: leave the crossing and follow
the arcs of the smoothing. -/
theorem resolveDart_nextPass (b : Bool) (u : (D.resolve c b).Dart) :
    D.resolveDart c b (nextPass (D.resolve c b) u) =
      D.resolveEdge c b (D.opp (D.resolveDart c b u)) := by
  rw [nextPass_apply, D.resolveDart_edge]
  rfl

/-- A passage of the smoothed diagram whose next passage in the diagram is not at the smoothed
crossing has the same next passage. -/
theorem resolveDart_nextPass_of_ne (b : Bool) (u : (D.resolve c b).Dart)
    (h : (nextPass D (D.resolveDart c b u)).1 ≠ c) :
    D.resolveDart c b (nextPass (D.resolve c b) u) = nextPass D (D.resolveDart c b u) := by
  rw [resolveDart_nextPass]
  exact D.resolveEdge_of_ne c b _ (D.resolveDart_fst_ne c b u) h

/-- A passage of the smoothed diagram whose next passage `z` in the diagram is at the smoothed
crossing: in the smoothing that respects the orientation, its next passage is the one that
followed the other passage `z'` through the crossing with the direction of `z`. -/
theorem resolveDart_nextPass_of_eq {z z' : D.Dart} (hz : z.1 = c) (hz' : z'.1 = c)
    (hzz' : z ≠ z') (hout : o.out z' = o.out z) (hfix : nextPass D z' ≠ z')
    (u : (D.resolve c (D.orientedState o c)).Dart)
    (hu : nextPass D (D.resolveDart c (D.orientedState o c) u) = z) :
    D.resolveDart c (D.orientedState o c) (nextPass (D.resolve c (D.orientedState o c)) u) =
      nextPass D z' := by
  have hS := smooth_orientedState_eq_opp o c hz hz' hzz' hout
  have hu' : D.edge (D.opp (D.resolveDart c (D.orientedState o c) u)) = z := hu
  have hN : (nextPass D z').1 ≠ c := by
    intro h
    rcases eq_or_eq_of_out_eq o (hz'.trans hz.symm) (h.trans hz.symm) hzz' hout
      ((out_nextPass o z').trans hout) with h' | h'
    · have := (nextPass D).injective (h'.trans hu.symm)
      exact D.resolveDart_fst_ne c _ u (this ▸ hz')
    · exact hfix h'
  rw [resolveDart_nextPass, D.resolveEdge_of_edge c _
    (D.opp (D.resolveDart c (D.orientedState o c) u)) (D.resolveDart_fst_ne c _ u)
    (by rw [hu']; exact hz) (by rw [hu', hS]; exact hN), hu', hS]
  rfl

/-- The next passage, in the smoothing that respects the orientation, of a passage away from the
smoothed crossing: `p` and `q` being the two passages through that crossing, a passage that was
followed by `p` is followed by the passage after `q`, and a passage that was followed by `q` by
the passage after `p`. -/
theorem resolveDart_nextPass_of_out {p q : D.Dart} (hpq : p ≠ q) (hq : q.1 = p.1)
    (hpo : o.out p = false) (hqo : o.out q = false) (hp : nextPass D p ≠ p)
    (hq' : nextPass D q ≠ q) (u : (D.resolve p.1 (D.orientedState o p.1)).Dart)
    (hu : o.out (D.resolveDart p.1 (D.orientedState o p.1) u) = false) :
    D.resolveDart p.1 (D.orientedState o p.1)
        (nextPass (D.resolve p.1 (D.orientedState o p.1)) u) =
      if nextPass D (D.resolveDart p.1 (D.orientedState o p.1) u) = p then nextPass D q
      else if nextPass D (D.resolveDart p.1 (D.orientedState o p.1) u) = q then nextPass D p
      else nextPass D (D.resolveDart p.1 (D.orientedState o p.1) u) := by
  by_cases h : (nextPass D (D.resolveDart p.1 (D.orientedState o p.1) u)).1 = p.1
  · rcases eq_or_eq_of_out_eq o hq h hpq (hqo.trans hpo.symm)
      ((out_nextPass o _).trans (hu.trans hpo.symm)) with h' | h'
    · rw [if_pos h']
      exact resolveDart_nextPass_of_eq o p.1 rfl hq hpq (hqo.trans hpo.symm) hq' u h'
    · rw [if_neg (fun h'' => hpq (h''.symm.trans h')), if_pos h']
      exact resolveDart_nextPass_of_eq o p.1 hq rfl hpq.symm (hpo.trans hqo.symm) hp u h'
  · rw [if_neg (fun h' => h (by rw [h'])), if_neg (fun h' => h (by rw [h', hq]))]
    exact resolveDart_nextPass_of_ne p.1 _ u h

end Smoothed

/-- **Bad crossings of a smoothed diagram.**  A crossing of the diagram with the crossing `x`
smoothed is bad for the restricted times exactly when it is bad in the diagram. -/
theorem isBad_smoothed (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (x : X.1.Crossing)
    (y : (smoothed X x).1.Crossing) :
    IsBad (smoothed X x) (t ∘ X.1.resolveDart x (X.1.orientedState X.2 x)) y ↔
      IsBad X t (skip x y) := by
  have ho := (isInduced_smoothed X x).1
  constructor
  · rintro ⟨i, j, hi, hj, h1, h2, h3⟩
    exact ⟨i, j, (ho (y, i)).symm.trans hi, (ho (y, j)).symm.trans hj, h1, h2, h3⟩
  · rintro ⟨i, j, hi, hj, h1, h2, h3⟩
    exact ⟨i, j, (ho (y, i)).trans hi, (ho (y, j)).trans hj, h1, h2, h3⟩

section Criterion

variable {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}

/-- **A criterion for markings.**  Let `r` be an equivalence relation on the darts of an oriented
diagram such that every passage is related to the next one, such that a passage with a later
related passage is followed by a later passage, not later than any later related one, and such
that the classes occupy disjoint intervals of time.  Then the times are a marking, and the
classes are the components. -/
theorem isMarking_of_rel (r : X.1.Dart → X.1.Dart → Prop) (hr : Equivalence r)
    (hinj : ∀ i j, X.2.out i = false → X.2.out j = false → t i = t j → i = j)
    (hstep : ∀ i, X.2.out i = false → r i (nextPass X.1 i))
    (hnext : ∀ i j, X.2.out i = false → X.2.out j = false → r i j → t i < t j →
      t i < t (nextPass X.1 i) ∧ t (nextPass X.1 i) ≤ t j)
    (hsep : ∀ i j i' j', X.2.out i = false → X.2.out j = false → X.2.out i' = false →
      X.2.out j' = false → r i i' → r j j' → ¬ r i j → t i < t j → t i' < t j') :
    IsMarking X t := by
  classical
  -- the passages of a component are related
  have hrel : ∀ i j, X.2.out i = false → (nextPass X.1).SameCycle i j → r i j := by
    intro i j hi hij
    obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
    induction n with
    | zero => exact hr.refl i
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      have hn : (nextPass X.1).SameCycle i ((nextPass X.1 ^ n) i) := ⟨n, by rw [zpow_natCast]⟩
      exact hr.trans (ih hn) (hstep _ ((out_of_sameCycle X.2 hn).trans hi))
  -- related passages lie on one component
  have hcyc : ∀ (n : ℕ) (i j : X.1.Dart), X.2.out i = false → X.2.out j = false → r i j →
      t i ≤ t j → t j - t i = n → (nextPass X.1).SameCycle i j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i j hi hj hij hle hn
      rcases Nat.eq_or_lt_of_le hle with h | h
      · rw [hinj i j hi hj h]
      · obtain ⟨h1, h2⟩ := hnext i j hi hj hij h
        have h3 : (nextPass X.1).SameCycle (nextPass X.1 i) j :=
          ih (t j - t (nextPass X.1 i)) (by omega) _ j ((out_nextPass X.2 i).trans hi) hj
            (hr.trans (hr.symm (hstep i hi)) hij) h2 rfl
        exact (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ i)).symm.trans h3
  have hcyc' : ∀ i j, X.2.out i = false → X.2.out j = false → r i j →
      (nextPass X.1).SameCycle i j := by
    intro i j hi hj hij
    rcases le_total (t i) (t j) with h | h
    · exact hcyc _ i j hi hj hij h rfl
    · exact (hcyc _ j i hj hi (hr.symm hij) h rfl).symm
  refine ⟨hinj, fun i hi => ?_, fun i j hi hj hij hlt i' j' hi' hj' => ?_⟩
  · by_cases hlt : t i < t (nextPass X.1 i)
    · exact Or.inl hlt
    · right
      have hmax : ∀ j, (nextPass X.1).SameCycle i j → t j ≤ t i := by
        intro j hj
        by_contra hcon
        exact hlt (hnext i j hi ((out_of_sameCycle X.2 hj).trans hi) (hrel i j hi hj)
          (not_le.mp hcon)).1
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun j => (nextPass X.1).SameCycle i j) t
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Perm.SameCycle.refl _ i⟩⟩
      rw [Finset.mem_filter] at hm
      have hw : (nextPass X.1).SameCycle i ((nextPass X.1).symm m) :=
        Perm.sameCycle_symm_apply_right.mpr hm.2
      have hwo : X.2.out ((nextPass X.1).symm m) = false := (out_of_sameCycle X.2 hw).trans hi
      have hwi : (nextPass X.1).symm m = i := by
        by_contra hne
        have h1 : t ((nextPass X.1).symm m) < t i :=
          lt_of_le_of_ne (hmax _ hw) fun h => hne (hinj _ _ hwo hi h)
        have h2 := (hnext _ i hwo hi (hr.symm (hrel i _ hi hw)) h1).1
        rw [(nextPass X.1).apply_symm_apply] at h2
        have h3 := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        omega
      have hm' : nextPass X.1 i = m := by rw [← hwi, (nextPass X.1).apply_symm_apply]
      intro j hj
      exact ⟨by rw [hm']; exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
        hmax j hj⟩
  · exact hsep i j i' j' hi hj ((out_of_sameCycle X.2 hi').trans hi)
      ((out_of_sameCycle X.2 hj').trans hj) (hrel i i' hi hi') (hrel j j' hj hj')
      (fun h => hij (hcyc' i j hi hj h)) hlt

end Criterion

section Order

variable {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}

/-- The time of `d` lies strictly between the times of `p` and `q`. -/
def Between (t : X.1.Dart → ℕ) (p q d : X.1.Dart) : Prop :=
  (t p < t d ∧ t d < t q) ∨ (t q < t d ∧ t d < t p)

/-- Lying between two passages in time does not depend on their order. -/
theorem between_comm (t : X.1.Dart → ℕ) (p q d : X.1.Dart) :
    Between t q p d ↔ Between t p q d :=
  Or.comm

/-- A passage `d` that is neither followed by `p` nor by `q` lies between `p` and `q` in time
exactly when the next passage does. -/
theorem IsMarking.between_nextPass (ht : IsMarking X t) {p q d : X.1.Dart}
    (hpo : X.2.out p = false) (hqo : X.2.out q = false) (hdo : X.2.out d = false)
    (hdp : d ≠ p) (hdq : d ≠ q) (hp : nextPass X.1 d ≠ p) (hq : nextPass X.1 d ≠ q)
    (hcp : (nextPass X.1).SameCycle d p) (hcq : (nextPass X.1).SameCycle d q) :
    Between t p q d ↔ Between t p q (nextPass X.1 d) := by
  have hno : X.2.out (nextPass X.1 d) = false := (out_nextPass X.2 d).trans hdo
  have e1 : t d ≠ t p := fun h => hdp (ht.injective _ _ hdo hpo h)
  have e2 : t d ≠ t q := fun h => hdq (ht.injective _ _ hdo hqo h)
  have e3 : t (nextPass X.1 d) ≠ t p := fun h => hp (ht.injective _ _ hno hpo h)
  have e4 : t (nextPass X.1 d) ≠ t q := fun h => hq (ht.injective _ _ hno hqo h)
  unfold Between
  rcases ht.step d hdo with h | h
  · have h1 := ht.not_between hdo h hcp
    have h2 := ht.not_between hdo h hcq
    omega
  · have h1 := h p hcp
    have h2 := h q hcq
    omega

/-- Let `p` and `q` be two passages of one component and `d` a passage followed by `p`.  Then
`d` and the passage after `q` lie on the same side of `p` and `q` in time, and a passage `e` of
the component on that side which is later than `d` is not earlier than the passage after `q`,
which is later than `d`. -/
theorem IsMarking.between_of_nextPass_eq (ht : IsMarking X t) {p q d : X.1.Dart} (hpq : p ≠ q)
    (hpo : X.2.out p = false) (hqo : X.2.out q = false)
    (hcyc : (nextPass X.1).SameCycle p q) (hdo : X.2.out d = false) (hdq : d ≠ q)
    (hd : nextPass X.1 d = p) :
    (Between t p q d ↔ Between t p q (nextPass X.1 q)) ∧
      ∀ e, X.2.out e = false → e ≠ p → e ≠ q → (nextPass X.1).SameCycle d e →
        (Between t p q d ↔ Between t p q e) → t d < t e →
        t d < t (nextPass X.1 q) ∧ t (nextPass X.1 q) ≤ t e := by
  have hdp : d ≠ p := by
    rintro rfl
    exact hpq (hcyc.eq_of_left hd)
  have hnp : nextPass X.1 q ≠ p := fun h => hdq ((nextPass X.1).injective (hd.trans h.symm))
  have hnq : nextPass X.1 q ≠ q := fun h => hpq (hcyc.symm.eq_of_left h).symm
  have hno : X.2.out (nextPass X.1 q) = false := (out_nextPass X.2 q).trans hqo
  have hcd : (nextPass X.1).SameCycle d p := ⟨1, by rw [zpow_one, hd]⟩
  have hcdq : (nextPass X.1).SameCycle d q := hcd.trans hcyc
  have e0 : t p ≠ t q := fun h => hpq (ht.injective _ _ hpo hqo h)
  have e1 : t d ≠ t p := fun h => hdp (ht.injective _ _ hdo hpo h)
  have e2 : t d ≠ t q := fun h => hdq (ht.injective _ _ hdo hqo h)
  have e3 : t (nextPass X.1 q) ≠ t p := fun h => hnp (ht.injective _ _ hno hpo h)
  have e4 : t (nextPass X.1 q) ≠ t q := fun h => hnq (ht.injective _ _ hno hqo h)
  have sd : t d < t p ∨ ∀ j, (nextPass X.1).SameCycle d j → t p ≤ t j ∧ t j ≤ t d := by
    have := ht.step d hdo
    rwa [hd] at this
  have nd : t d < t p → ∀ j, (nextPass X.1).SameCycle d j → t j ≤ t d ∨ t p ≤ t j := by
    intro h j hj
    have := ht.not_between hdo (by rwa [hd]) hj
    rwa [hd] at this
  have sq := ht.step q hqo
  have nq : t q < t (nextPass X.1 q) → ∀ j, (nextPass X.1).SameCycle q j →
      t j ≤ t q ∨ t (nextPass X.1 q) ≤ t j := fun h j hj => ht.not_between hqo h hj
  unfold Between
  rcases lt_or_gt_of_ne e0 with hlt | hlt
  · -- `p` is earlier than `q`: neither `d` nor the passage after `q` lies between them
    have hbd : ¬ ((t p < t d ∧ t d < t q) ∨ (t q < t d ∧ t d < t p)) := by
      rcases sd with h | h
      · omega
      · have := h q hcdq
        omega
    have hbn : ¬ ((t p < t (nextPass X.1 q) ∧ t (nextPass X.1 q) < t q) ∨
        (t q < t (nextPass X.1 q) ∧ t (nextPass X.1 q) < t p)) := by
      rcases sq with h | h
      · omega
      · have := h p hcyc.symm
        omega
    refine ⟨iff_of_false hbd hbn, fun e heo hep heq hce hb hde => ?_⟩
    have e5 : t e ≠ t p := fun h => hep (ht.injective _ _ heo hpo h)
    have e6 : t e ≠ t q := fun h => heq (ht.injective _ _ heo hqo h)
    have hbe := fun h => hbd (hb.mpr h)
    rcases sd with h | h
    · have h1 := nd h e hce
      rcases sq with h2 | h2
      · have h3 := nq h2 e (hcdq.symm.trans hce)
        omega
      · have h3 := h2 e (hcdq.symm.trans hce)
        omega
    · have := h e hce
      omega
  · -- `q` is earlier than `p`: both `d` and the passage after `q` lie between them
    have hα : t d < t p := by
      rcases sd with h | h
      · exact h
      · have := h q hcdq
        omega
    have hγ : t q < t (nextPass X.1 q) := by
      rcases sq with h | h
      · exact h
      · have := h p hcyc.symm
        omega
    have h1 := nd hα q hcdq
    have h2 := nq hγ p hcyc.symm
    refine ⟨iff_of_true (by omega) (by omega), fun e heo hep heq hce hb hde => ?_⟩
    have hbe := hb.mp (by omega)
    have h3 := nd hα e hce
    omega

end Order

/-- **Smoothing a self-crossing at the first or the last passage of a component.**  Let `p` and
`q` be the two passages through a crossing, on one component of a marked diagram, and suppose
that `p` is the first passage of the component, or the last one, or that `q` is the passage
after `p`.  Then the times, restricted to the diagram with the crossing replaced by the smoothing
that respects the orientation, are a marking of that diagram. -/
theorem IsMarking.smoothed {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) {p q : X.1.Dart} (hpq : p ≠ q) (hq : q.1 = p.1) (hpo : X.2.out p = false)
    (hqo : X.2.out q = false) (hcyc : (nextPass X.1).SameCycle p q)
    (hext : (∀ j, (nextPass X.1).SameCycle p j → t p ≤ t j) ∨
      (∀ j, (nextPass X.1).SameCycle p j → t j ≤ t p) ∨ nextPass X.1 p = q) :
    IsMarking (smoothed X p.1) (t ∘ X.1.resolveDart p.1 (X.1.orientedState X.2 p.1)) := by
  set φ := X.1.resolveDart p.1 (X.1.orientedState X.2 p.1) with hφ
  have ho : ∀ u, (Descent.smoothed X p.1).2.out u = X.2.out (φ u) := (isInduced_smoothed X p.1).1
  have hNp : nextPass X.1 p ≠ p := fun h => hpq (hcyc.eq_of_left h)
  have hNq : nextPass X.1 q ≠ q := fun h => hpq (hcyc.symm.eq_of_left h).symm
  have hφp : ∀ u, φ u ≠ p := fun u h => X.1.resolveDart_fst_ne p.1 _ u (congrArg Prod.fst h)
  have hφq : ∀ u, φ u ≠ q := fun u h =>
    X.1.resolveDart_fst_ne p.1 _ u ((congrArg Prod.fst h).trans hq)
  have hform : ∀ u, X.2.out (φ u) = false → φ (nextPass (Descent.smoothed X p.1).1 u) =
      if nextPass X.1 (φ u) = p then nextPass X.1 q
      else if nextPass X.1 (φ u) = q then nextPass X.1 p else nextPass X.1 (φ u) :=
    fun u hu => resolveDart_nextPass_of_out X.2 hpq hq hpo hqo hNp hNq u hu
  have e0 : t p ≠ t q := fun h => hpq (ht.injective _ _ hpo hqo h)
  -- the passages between `p` and `q` in time and the other ones do not alternate
  have H : (∀ d, (nextPass X.1).SameCycle p d → ¬ Between t p q d) ∨
      (∀ d, (nextPass X.1).SameCycle p d → d ≠ p → d ≠ q → ¬ Between t p q d →
        t d < t p ∧ t d < t q) ∨
      (∀ d, (nextPass X.1).SameCycle p d → d ≠ p → d ≠ q → ¬ Between t p q d →
        t p < t d ∧ t q < t d) := by
    have hne : ∀ d, (nextPass X.1).SameCycle p d → d ≠ p → d ≠ q →
        t d ≠ t p ∧ t d ≠ t q := by
      intro d hd hdp hdq
      have hdo : X.2.out d = false := (out_of_sameCycle X.2 hd).trans hpo
      exact ⟨fun h => hdp (ht.injective _ _ hdo hpo h),
        fun h => hdq (ht.injective _ _ hdo hqo h)⟩
    rcases hext with h | h | h
    · right; right
      intro d hd hdp hdq hb
      have h1 := h d hd
      have h2 := h q hcyc
      have h3 := hne d hd hdp hdq
      unfold Between at hb
      exact ⟨by omega, by omega⟩
    · right; left
      intro d hd hdp hdq hb
      have h1 := h d hd
      have h2 := h q hcyc
      have h3 := hne d hd hdp hdq
      unfold Between at hb
      exact ⟨by omega, by omega⟩
    · by_cases hlt : t p < t q
      · left
        intro d hd hb
        have h1 := ht.not_between hpo (by rw [h]; exact hlt) hd
        rw [h] at h1
        unfold Between at hb
        omega
      · right; left
        intro d hd hdp hdq hb
        have h1 := ht.le_of_not_lt hpo (by rw [h]; exact hlt) hd
        rw [h] at h1
        have h3 := hne d hd hdp hdq
        unfold Between at hb
        exact ⟨by omega, by omega⟩
  refine isMarking_of_rel
    (fun u v => (nextPass X.1).SameCycle (φ u) (φ v) ∧
      ((nextPass X.1).SameCycle p (φ u) → (Between t p q (φ u) ↔ Between t p q (φ v))))
    ⟨fun u => ⟨Perm.SameCycle.refl _ _, fun _ => Iff.rfl⟩,
      fun {u v} h => ⟨h.1.symm, fun hp => (h.2 (hp.trans h.1.symm)).symm⟩,
      fun {u v w} h h' => ⟨h.1.trans h'.1, fun hp => (h.2 hp).trans (h'.2 (hp.trans h.1))⟩⟩
    ?_ ?_ ?_ ?_
  · -- different passages have different times
    intro i j hi hj h
    exact X.1.resolveDart_injective p.1 _
      (ht.injective _ _ ((ho i).symm.trans hi) ((ho j).symm.trans hj) h)
  · -- a passage and the next one are on one component and on one side of `p` and `q`
    intro i hi
    have hi' : X.2.out (φ i) = false := (ho i).symm.trans hi
    show (nextPass X.1).SameCycle (φ i) (φ (nextPass (Descent.smoothed X p.1).1 i)) ∧
      ((nextPass X.1).SameCycle p (φ i) →
        (Between t p q (φ i) ↔ Between t p q (φ (nextPass (Descent.smoothed X p.1).1 i))))
    rw [hform i hi']
    by_cases h1 : nextPass X.1 (φ i) = p
    · rw [if_pos h1]
      have hc1 : (nextPass X.1).SameCycle (φ i) p := ⟨1, by rw [zpow_one, h1]⟩
      exact ⟨(hc1.trans hcyc).trans (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ q)),
        fun _ => (ht.between_of_nextPass_eq hpq hpo hqo hcyc hi' (hφq i) h1).1⟩
    · rw [if_neg h1]
      by_cases h2 : nextPass X.1 (φ i) = q
      · rw [if_pos h2]
        have hc1 : (nextPass X.1).SameCycle (φ i) q := ⟨1, by rw [zpow_one, h2]⟩
        refine ⟨(hc1.trans hcyc.symm).trans
          (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ p)), fun _ => ?_⟩
        rw [← between_comm t p q (φ i), ← between_comm t p q (nextPass X.1 p)]
        exact (ht.between_of_nextPass_eq hpq.symm hqo hpo hcyc.symm hi' (hφp i) h2).1
      · rw [if_neg h2]
        exact ⟨Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _), fun hp =>
          ht.between_nextPass hpo hqo hi' (hφp i) (hφq i) h1 h2 hp.symm (hp.symm.trans hcyc)⟩
  · -- the next passage is the next one in time on the same side
    intro i j hi hj hij hlt
    have hi' : X.2.out (φ i) = false := (ho i).symm.trans hi
    have hj' : X.2.out (φ j) = false := (ho j).symm.trans hj
    have hlt' : t (φ i) < t (φ j) := hlt
    show t (φ i) < t (φ (nextPass (Descent.smoothed X p.1).1 i)) ∧
      t (φ (nextPass (Descent.smoothed X p.1).1 i)) ≤ t (φ j)
    rw [hform i hi']
    by_cases h1 : nextPass X.1 (φ i) = p
    · rw [if_pos h1]
      have hc1 : (nextPass X.1).SameCycle (φ i) p := ⟨1, by rw [zpow_one, h1]⟩
      exact (ht.between_of_nextPass_eq hpq hpo hqo hcyc hi' (hφq i) h1).2 (φ j) hj' (hφp j)
        (hφq j) hij.1 (hij.2 hc1.symm) hlt'
    · rw [if_neg h1]
      by_cases h2 : nextPass X.1 (φ i) = q
      · rw [if_pos h2]
        have hc1 : (nextPass X.1).SameCycle (φ i) q := ⟨1, by rw [zpow_one, h2]⟩
        refine (ht.between_of_nextPass_eq hpq.symm hqo hpo hcyc.symm hi' (hφp i) h2).2 (φ j) hj'
          (hφq j) (hφp j) hij.1 ?_ hlt'
        rw [between_comm t p q (φ i), between_comm t p q (φ j)]
        exact hij.2 (hcyc.trans hc1.symm)
      · rw [if_neg h2]
        rcases ht.step (φ i) hi' with h | h
        · rcases ht.not_between hi' h hij.1 with h3 | h3
          · omega
          · exact ⟨h, h3⟩
        · have := (h (φ j) hij.1).2
          omega
  · -- the components of the smoothed diagram occupy disjoint intervals
    intro i j i' j' hi hj hi' hj' hii' hjj' hnij hlt
    have hlt' : t (φ i) < t (φ j) := hlt
    show t (φ i') < t (φ j')
    by_cases hs : (nextPass X.1).SameCycle (φ i) (φ j)
    · have hnot : ¬ ((nextPass X.1).SameCycle p (φ i) →
          (Between t p q (φ i) ↔ Between t p q (φ j))) := fun h => hnij ⟨hs, h⟩
      rw [Classical.not_imp] at hnot
      obtain ⟨hpi, hb⟩ := hnot
      have hbi := hii'.2 hpi
      have hpj := hpi.trans hs
      have hbj := hjj'.2 hpj
      have hpi' := hpi.trans hii'.1
      have hpj' := hpj.trans hjj'.1
      by_cases hB : Between t p q (φ i)
      · have hBj : ¬ Between t p q (φ j) := fun h => hb (iff_of_true hB h)
        have hBi' := hbi.mp hB
        have hBj' : ¬ Between t p q (φ j') := fun h => hBj (hbj.mpr h)
        rcases H with H1 | H2 | H3
        · exact absurd hB (H1 _ hpi)
        · have := H2 _ hpj (hφp j) (hφq j) hBj
          unfold Between at hB
          omega
        · have := H3 _ hpj' (hφp j') (hφq j') hBj'
          unfold Between at hBi'
          omega
      · have hBj : Between t p q (φ j) := by
          by_contra h
          exact hb (iff_of_false hB h)
        have hBi' : ¬ Between t p q (φ i') := fun h => hB (hbi.mpr h)
        have hBj' := hbj.mp hBj
        rcases H with H1 | H2 | H3
        · exact absurd hBj (H1 _ hpj)
        · have := H2 _ hpi' (hφp i') (hφq i') hBi'
          unfold Between at hBj'
          omega
        · have := H3 _ hpi (hφp i) (hφq i) hB
          unfold Between at hBj
          omega
    · exact ht.separated _ _ ((ho i).symm.trans hi) ((ho j).symm.trans hj) hs hlt' _ _ hii'.1
        hjj'.1

section Components

variable {D : PD} (o : D.Orientation)

/-- The circles without crossings closed up by the smoothing, respecting the orientation, of a
crossing at which the strands arrive at the darts `p` and `q`, when the strand that arrives at
`p` does not come back to `p` at once: one circle if `p` is the passage after `q`, and one if
`q` is the passage after `p`. -/
theorem resolveLoops_orientedState_of_out {p q : D.Dart} (hpq : p ≠ q) (hq : q.1 = p.1)
    (hpo : o.out p = false) (hqo : o.out q = false) (hp : nextPass D p ≠ p) :
    D.resolveLoops p.1 (D.orientedState o p.1) =
      (if nextPass D q = p then 1 else 0) + (if nextPass D p = q then 1 else 0) := by
  have hSp := smooth_orientedState_eq_opp o p.1 rfl hq hpq (hqo.trans hpo.symm)
  have hSq := smooth_orientedState_eq_opp o p.1 hq rfl hpq.symm (hpo.trans hqo.symm)
  rw [D.resolveLoops_eq p.1 _ p q rfl hq hpq.symm (fun h => D.opp_ne q (h.trans hSp).symm),
    hSp, hSq]
  have h1 : D.edge p = D.opp q ↔ nextPass D q = p := by
    rw [nextPass_apply]
    exact ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩
  have h2 : D.edge q = D.opp p ↔ nextPass D p = q := by
    rw [nextPass_apply]
    exact ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩
  have h3 : ¬ ((D.edge p = q ∧ D.edge (D.opp q) = D.opp p) ∨
      (D.edge p = D.opp p ∧ D.edge (D.opp q) = q)) := by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · have := o.out_edge p
      rw [h, hqo, hpo] at this
      exact absurd this (by decide)
    · exact hp (by rw [nextPass_apply, ← h, D.edge_edge])
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl, if_neg h3, add_zero]

/-- **The passages of a smoothed diagram, counted.**  Let one component pass twice through a
crossing, at `p` and at `q`.  The passage from a dart to the next, in the diagram with the
crossing replaced by the smoothing that respects the orientation, has two cycles more than in
the diagram for each of the two parts into which `p` and `q` cut the component and on which a
passage is left, and two cycles less for the darts of the crossing. -/
theorem numCycles_nextPass_resolve {p q : D.Dart} (hpq : p ≠ q) (hq : q.1 = p.1)
    (hpo : o.out p = false) (hqo : o.out q = false) (hcyc : (nextPass D).SameCycle p q) :
    numCycles (nextPass (D.resolve p.1 (D.orientedState o p.1))) + 4 =
      numCycles (nextPass D) + 2 + 2 * (if nextPass D q = p then 0 else 1) +
        2 * (if nextPass D p = q then 0 else 1) := by
  have hp'q' : D.opp p ≠ D.opp q := fun h => hpq (by rw [← D.opp_opp p, h, D.opp_opp])
  have hp'o : o.out (D.opp p) = true := by rw [o.out_opp, hpo]; rfl
  have hq'o : o.out (D.opp q) = true := by rw [o.out_opp, hqo]; rfl
  have hcyc' : (nextPass D).SameCycle (D.opp p) (D.opp q) := sameCycle_opp hcyc
  have hNp : nextPass D p ≠ p := fun h => hpq (hcyc.eq_of_left h)
  have hNq : nextPass D q ≠ q := fun h => hpq (hcyc.symm.eq_of_left h).symm
  have hNp' : nextPass D (D.opp p) ≠ D.opp p := fun h => hp'q' (hcyc'.eq_of_left h)
  have hNq' : nextPass D (D.opp q) ≠ D.opp q := fun h => hp'q' (hcyc'.symm.eq_of_left h).symm
  have hne : ∀ {a b : D.Dart}, o.out a = true → o.out b = false → a ≠ b := by
    rintro a b ha hb rfl
    rw [ha] at hb
    exact absurd hb (by decide)
  -- the passages at which the strands leave are not affected by the first cut
  have hg1 : ∀ w, o.out w = true → cutPair (nextPass D) p q w = nextPass D w := by
    intro w hw
    have hNw : o.out (nextPass D w) = true := (out_nextPass o w).trans hw
    rw [cutPair_apply_of_ne _ hpq hNp (hne hw hpo) (hne hw hqo), if_neg (hne hNw hqo),
      if_neg (hne hNw hpo)]
  have hcyc1 : (cutPair (nextPass D) p q).SameCycle (D.opp p) (D.opp q) :=
    sameCycle_of_agree (fun w => o.out w = true) (fun w hw => (out_nextPass o w).trans hw) hg1
      hp'o hcyc'
  have hg1p' : cutPair (nextPass D) p q (D.opp p) ≠ D.opp p := by rwa [hg1 _ hp'o]
  have hg1q' : cutPair (nextPass D) p q (D.opp q) ≠ D.opp q := by rwa [hg1 _ hq'o]
  -- the permutation cut twice fixes the darts at the crossing
  have fix : ∀ d : D.Dart, d.1 = p.1 →
      cutPair (cutPair (nextPass D) p q) (D.opp p) (D.opp q) d = d := by
    intro d hd
    rcases eq_or_eq_or_eq_opp_or_eq_opp o hq hd hpq (hqo.trans hpo.symm) with h | h | h | h
    · have h1 : cutPair (nextPass D) p q p = p := cutPair_apply_left _ hpq hNq
      rw [h, cutPair_apply_of_ne _ hp'q' hg1p' (hne hp'o hpo).symm (hne hq'o hpo).symm, h1,
        if_neg (hne hq'o hpo).symm, if_neg (hne hp'o hpo).symm]
    · have h1 : cutPair (nextPass D) p q q = q := cutPair_apply_right _ hpq hNq
      rw [h, cutPair_apply_of_ne _ hp'q' hg1p' (hne hp'o hqo).symm (hne hq'o hqo).symm, h1,
        if_neg (hne hq'o hqo).symm, if_neg (hne hp'o hqo).symm]
    · rw [h]
      exact cutPair_apply_left _ hp'q' hg1q'
    · rw [h]
      exact cutPair_apply_right _ hp'q' hg1q'
  -- and is the next passage of the smoothed diagram elsewhere
  have inter : ∀ u : (D.resolve p.1 (D.orientedState o p.1)).Dart,
      cutPair (cutPair (nextPass D) p q) (D.opp p) (D.opp q)
          (D.resolveDart p.1 (D.orientedState o p.1) u) =
        D.resolveDart p.1 (D.orientedState o p.1)
          (nextPass (D.resolve p.1 (D.orientedState o p.1)) u) := by
    intro u
    have hdc : (D.resolveDart p.1 (D.orientedState o p.1) u).1 ≠ p.1 :=
      D.resolveDart_fst_ne _ _ u
    generalize hd : D.resolveDart p.1 (D.orientedState o p.1) u = d at hdc
    have hdp : d ≠ p := fun h => hdc (by rw [h])
    have hdq : d ≠ q := fun h => hdc (by rw [h, hq])
    have hdp' : d ≠ D.opp p := fun h => hdc (by rw [h]; rfl)
    have hdq' : d ≠ D.opp q := fun h => hdc (by rw [h]; exact hq)
    have e1 : cutPair (nextPass D) p q d = if nextPass D d = q then nextPass D p
        else if nextPass D d = p then nextPass D q else nextPass D d :=
      cutPair_apply_of_ne _ hpq hNp hdp hdq
    have e2 := cutPair_apply_of_ne (cutPair (nextPass D) p q) hp'q' hg1p' hdp' hdq'
    rw [e2]
    by_cases hc : (nextPass D d).1 = p.1
    · rcases eq_or_eq_or_eq_opp_or_eq_opp o hq hc hpq (hqo.trans hpo.symm) with h | h | h | h
      · have e3 : cutPair (nextPass D) p q d = nextPass D q := by
          rw [e1, if_neg (fun h' => hpq (h.symm.trans h')), if_pos h]
        have hNqo : o.out (nextPass D q) = false := (out_nextPass o q).trans hqo
        rw [e3, if_neg (hne hq'o hNqo).symm, if_neg (hne hp'o hNqo).symm]
        exact (resolveDart_nextPass_of_eq o p.1 rfl hq hpq (hqo.trans hpo.symm) hNq u
          (by rw [hd]; exact h)).symm
      · have e3 : cutPair (nextPass D) p q d = nextPass D p := by rw [e1, if_pos h]
        have hNpo : o.out (nextPass D p) = false := (out_nextPass o p).trans hpo
        rw [e3, if_neg (hne hq'o hNpo).symm, if_neg (hne hp'o hNpo).symm]
        exact (resolveDart_nextPass_of_eq o p.1 hq rfl hpq.symm (hpo.trans hqo.symm) hNp u
          (by rw [hd]; exact h)).symm
      · have e3 : cutPair (nextPass D) p q d = D.opp p := by
          rw [e1, h, if_neg (hne hp'o hqo), if_neg (hne hp'o hpo)]
        rw [e3, if_neg hp'q', if_pos rfl, hg1 _ hq'o]
        exact (resolveDart_nextPass_of_eq o p.1 (z := D.opp p) (z' := D.opp q) rfl hq hp'q'
          (hq'o.trans hp'o.symm) hNq' u (by rw [hd]; exact h)).symm
      · have e3 : cutPair (nextPass D) p q d = D.opp q := by
          rw [e1, h, if_neg (hne hq'o hqo), if_neg (hne hq'o hpo)]
        rw [e3, if_pos rfl, hg1 _ hp'o]
        exact (resolveDart_nextPass_of_eq o p.1 (z := D.opp q) (z' := D.opp p) hq rfl hp'q'.symm
          (hp'o.trans hq'o.symm) hNp' u (by rw [hd]; exact h)).symm
    · have e3 : cutPair (nextPass D) p q d = nextPass D d := by
        rw [e1, if_neg (fun h => hc (by rw [h, hq])), if_neg (fun h => hc (by rw [h]))]
      rw [e3, if_neg (fun h => hc (by rw [h]; exact hq)), if_neg (fun h => hc (by rw [h]; rfl)),
        ← hd]
      exact (resolveDart_nextPass_of_ne p.1 _ u (by rw [hd]; exact hc)).symm
  -- the count
  have hcard : Nat.card
      {d : D.Dart // d ∉ Set.range (D.resolveDart p.1 (D.orientedState o p.1))} = 4 := by
    have h1 := D.card_darts_mem (cs := [p.1]) (List.nodup_singleton _)
    rw [List.length_singleton, mul_one] at h1
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun d => ?_)).trans h1
    rw [List.mem_singleton]
    constructor
    · intro h
      by_contra hd
      exact h (D.exists_resolveDart_eq p.1 _ hd)
    · rintro h ⟨u, rfl⟩
      exact D.resolveDart_fst_ne p.1 _ u h
  have hcount := numCycles_eq_add_card_not_range
    (nextPass (D.resolve p.1 (D.orientedState o p.1)))
    (cutPair (cutPair (nextPass D) p q) (D.opp p) (D.opp q))
    (D.resolveDart p.1 (D.orientedState o p.1)) (D.resolveDart_injective p.1 _) inter
    (fun d hd => fix d (by
      by_contra h
      exact hd (D.exists_resolveDart_eq p.1 _ h)))
  have hc1 := numCycles_cutPair (nextPass D) hpq hcyc
  have hc2 := numCycles_cutPair (cutPair (nextPass D) p q) hp'q' hcyc1
  rw [hg1 _ hq'o, hg1 _ hp'o] at hc2
  have i1 : nextPass D (D.opp q) = D.opp p ↔ nextPass D p = q := by
    rw [nextPass_apply, nextPass_apply, D.opp_opp]
    exact ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩
  have i2 : nextPass D (D.opp p) = D.opp q ↔ nextPass D q = p := by
    rw [nextPass_apply, nextPass_apply, D.opp_opp]
    exact ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩
  rw [if_congr i1 rfl rfl, if_congr i2 rfl rfl] at hc2
  rw [hcard] at hcount
  split_ifs at hc1 hc2 ⊢ <;> omega

end Components

/-- **Smoothing a self-crossing adds a component.**  If one component of an oriented diagram
passes twice through a crossing, the diagram with this crossing replaced by the smoothing that
respects the orientation has one component more. -/
theorem numComponents_smoothed_of_sameCycle {X : Σ D : PD, D.Orientation} {p q : X.1.Dart}
    (hpq : p ≠ q) (hq : q.1 = p.1) (hpo : X.2.out p = false) (hqo : X.2.out q = false)
    (hcyc : (nextPass X.1).SameCycle p q) :
    (smoothed X p.1).1.numComponentsB = X.1.numComponentsB + 1 := by
  have hNp : nextPass X.1 p ≠ p := fun h => hpq (hcyc.eq_of_left h)
  have h1 := numCycles_nextPass_resolve X.2 hpq hq hpo hqo hcyc
  have h2 := resolveLoops_orientedState_of_out X.2 hpq hq hpo hqo hNp
  have c1 : ∀ E : PD, numCycles (E.oppPerm * E.edgePerm) = numCycles (nextPass E) := fun E =>
    numCycles_eq_of_conj E.edgePerm _ _ fun _ => rfl
  show numCycles ((X.1.resolve p.1 (X.1.orientedState X.2 p.1)).oppPerm *
      (X.1.resolve p.1 (X.1.orientedState X.2 p.1)).edgePerm) / 2 +
        (X.1.loops + X.1.resolveLoops p.1 (X.1.orientedState X.2 p.1)) =
      numCycles (X.1.oppPerm * X.1.edgePerm) / 2 + X.1.loops + 1
  rw [c1, c1, h2]
  split_ifs at h1 ⊢ <;> omega

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
