/-
The intersection of two arcs inside a marked code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Strands

/-!
# The intersection of two arcs inside a marked code

Two flows on a planar code have intersection number zero.  An arc inside a marked code, completed
along the circle from its exit forward to its entry, is a flow; so the signs of the crossings of
two arcs, with the first one taken as over, add up to a number that only depends on the four ends.

## Main definitions

* `LinkPoly.Mutation.crossPairing`: the local intersection of two flows at a crossing.
* `LinkPoly.Mutation.chordSign`: the intersection number of two chords of a circle.
* `LinkPoly.Mutation.MarkedCode.meetNumber`: the sum of the signs at the meetings of two arcs.

## Main statements

* `LinkPoly.Mutation.sum_crossPairing_eq_zero`: two flows on a planar code meet zero times.
* `LinkPoly.Mutation.MarkedCode.meetNumber_eq_chordSign`: two arcs meet as their chords do.
-/

namespace LinkPoly

namespace Mutation

open Diagram

/-- The antisymmetric pairing of the values of two flows at the four darts of a crossing. -/
def crossPairing (x y : ZMod 4 → ℤ) : ℤ :=
  (x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0) +
    (x 1 * y 2 - x 2 * y 1) + (x 1 * y 3 - x 3 * y 1) + (x 2 * y 3 - x 3 * y 2)

/-- **Two flows on a planar code have intersection number zero.** -/
theorem sum_crossPairing_eq_zero (D : PD) (hD : IsPlanarPairing D.edge) (x y : D.Dart → ℤ)
    (hx : ∀ d, x (D.edge d) = -x d) (hy : ∀ d, y (D.edge d) = -y d)
    (hxc : ∀ c, ∑ i : ZMod 4, x (c, i) = 0) (hyc : ∀ c, ∑ i : ZMod 4, y (c, i) = 0) :
    ∑ c, crossPairing (fun i => x (c, i)) (fun i => y (c, i)) = 0 := by
  have hE := (isPlanarPairing_iff D.edge_edge).1 hD
  obtain ⟨g, hg, hgx⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne hE x hx hxc
  obtain ⟨h, hh, hhy⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne hE y hy hyc
  have hrot : ∀ (u : D.Dart → ℚ), (∀ d, u (D.rot (D.edge d)) = u d) →
      ∀ c (i : ZMod 4), u (D.edge (c, i)) = u (c, i + 1) := fun u hu c i => by
    have h' := hu (D.edge (c, i))
    rw [D.edge_edge] at h'
    exact h'.symm
  have hfour : ∀ u : ZMod 4 → ℚ, ∑ i, u i = u 0 + u 1 + u 2 + u 3 := fun u => Fin.sum_univ_four u
  have hlocal : ∀ c, (crossPairing (fun i => x (c, i)) (fun i => y (c, i)) : ℚ) =
      ∑ i : ZMod 4, h (c, i) * x (c, i) - ∑ i : ZMod 4, g (c, i) * y (c, i) := fun c => by
    simp only [hfour, crossPairing]
    push_cast
    simp only [hgx, hhy, hrot g hg, hrot h hh, zero_add,
      show (1 : ZMod 4) + 1 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (3 : ZMod 4) + 1 = 0 from rfl]
    ring
  have hpair : ∀ (u : D.Dart → ℚ) (z : D.Dart → ℤ), (∀ d, z (D.edge d) = -z d) →
      2 * ∑ d, u d * (z d : ℚ) = ∑ d, (u d - u (D.edge d)) * z d := fun u z hz => by
    have e : ∑ d, u (D.edge d) * (z d : ℚ) = -∑ d, u d * (z d : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_bijective D.edge
        (Function.Involutive.bijective D.edge_edge) _ _ fun d => ?_
      simp [hz]
    simp only [sub_mul, Finset.sum_sub_distrib, e]
    ring
  have key : (∑ c, crossPairing (fun i => x (c, i)) (fun i => y (c, i)) : ℚ) = 0 := by
    have e1 := hpair h x hx
    have e2 := hpair g y hy
    simp only [← hhy] at e1
    simp only [← hgx] at e2
    simp only [hlocal, Finset.sum_sub_distrib]
    rw [← Fintype.sum_prod_type fun d : D.Dart => h d * (x d : ℚ),
      ← Fintype.sum_prod_type fun d : D.Dart => g d * (y d : ℚ)]
    simp only [mul_comm ((y _ : ℤ) : ℚ)] at e1
    linarith
  exact_mod_cast key

variable {N : ℕ} [NeZero N]

/-- The indicator of the circle arc from `q` forward to `p`, at the step that leaves `r`. -/
def forwardArc (q p r : ZMod N) : ℤ :=
  if (r - q).val < (p - q).val then 1 else 0

/-- The intersection number of the chord from `p` to `q` with the chord from `p'` to `q'`: the
difference of the indicators that `q'` and `p'` lie on the circle arc from `q` forward to `p`. -/
def chordSign (p q p' q' : ZMod N) : ℤ :=
  forwardArc q p q' - forwardArc q p p'

/-- The number of steps of a difference around the circle. -/
theorem val_sub_eq_ite (a b : ZMod N) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + N - b.val := by
  have ha := a.val_lt
  have hb := b.val_lt
  split_ifs with h
  · exact ZMod.val_sub h
  · have e : a - b = -(b - a) := (neg_sub b a).symm
    have hne : b - a ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact h le_rfl
    have : NeZero (b - a) := ⟨hne⟩
    rw [e, ZMod.val_neg_of_ne_zero, ZMod.val_sub (by omega)]
    omega

omit [NeZero N] in
/-- Chords that do not separate each other's ends have intersection number zero. -/
theorem chordSign_eq_zero_iff {p q p' q' : ZMod N} :
    chordSign p q p' q' = 0 ↔
      ((q' - q).val < (p - q).val ↔ (p' - q).val < (p - q).val) := by
  unfold chordSign forwardArc
  by_cases h1 : (q' - q).val < (p - q).val <;> by_cases h2 : (p' - q).val < (p - q).val <;>
    simp [h1, h2]

/-- The arc indicator steps up at its start and down at its end. -/
theorem forwardArc_pred {q p : ZMod N} (hqp : q ≠ p) (r : ZMod N) :
    forwardArc q p (r - 1) - forwardArc q p r =
      if r = p then 1 else if r = q then -1 else 0 := by
  have hN : 1 < N := by
    by_contra h
    obtain rfl : N = 1 := by have := NeZero.pos N; omega
    exact hqp (Subsingleton.elim _ _)
  have : Fact (1 < N) := ⟨hN⟩
  have hp0 : (p - q).val ≠ 0 := fun h => hqp (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
  have h1 : (r - 1 - q).val = if 1 ≤ (r - q).val then (r - q).val - 1 else N - 1 := by
    rw [show r - 1 - q = r - q - 1 by ring, val_sub_eq_ite, ZMod.val_one]
    split_ifs <;> omega
  have hr : ∀ x, r = x ↔ (r - q).val = (x - q).val := fun x =>
    ⟨fun h => h ▸ rfl, fun h => sub_left_injective (ZMod.val_injective N h)⟩
  have hq : (q - q).val = 0 := by simp
  have := (p - q).val_lt
  have := (r - q).val_lt
  simp only [forwardArc, h1, hr, hq]
  split_ifs <;> omega

/-- The sum over the circle that occurs when two completed chords meet. -/
theorem sum_forwardArc_eq {p q p' q' : ZMod N} (h : q' ≠ p') (hqp : q ≠ p) (h₁ : q' ≠ q)
    (h₂ : q' ≠ p) (h₃ : p' ≠ q) (h₄ : p' ≠ p) :
    ∑ r : ZMod N, (forwardArc q p r * forwardArc q' p' (r - 1) -
        forwardArc q p (r - 1) * forwardArc q' p' r) =
      -2 * chordSign p q p' q' := by
  have e : ∀ r, forwardArc q p r * forwardArc q' p' (r - 1) -
      forwardArc q p (r - 1) * forwardArc q' p' r =
        forwardArc q p r * (if r = p' then 1 else if r = q' then -1 else 0) -
          forwardArc q' p' r * (if r = p then 1 else if r = q then -1 else 0) := fun r => by
    rw [← forwardArc_pred h, ← forwardArc_pred hqp]
    ring
  have hsum : ∀ {a b : ZMod N} (F : ZMod N → ℤ), a ≠ b →
      ∑ r, F r * (if r = a then 1 else if r = b then -1 else 0) = F a - F b := fun {a b} F hab => by
    rw [Finset.sum_eq_add a b hab (fun r _ hr => by simp [hr.1, hr.2]) (by simp) (by simp)]
    simp [hab.symm]
    ring
  simp only [e, Finset.sum_sub_distrib]
  rw [hsum _ h.symm, hsum _ hqp.symm]
  unfold chordSign forwardArc
  have key : ∀ x y : ZMod N, (x - y).val = if (y - q).val ≤ (x - q).val then
      (x - q).val - (y - q).val else (x - q).val + N - (y - q).val := fun x y => by
    rw [← val_sub_eq_ite, sub_sub_sub_cancel_right]
  rw [key p' q', key p q', key q q', sub_self, ZMod.val_zero]
  have ne : ∀ {x y : ZMod N}, x ≠ y → (x - q).val ≠ (y - q).val := fun hxy hv =>
    hxy (sub_left_injective (ZMod.val_injective N hv))
  have := ne h
  have := ne h₂
  have := ne h₄
  have := ne hqp
  have := ne h₁
  have := ne h₃
  have := (p - q).val_lt
  have := (p' - q).val_lt
  have := (q' - q).val_lt
  simp only [sub_self, ZMod.val_zero] at *
  split_ifs <;> omega

namespace MarkedCode

variable (T : MarkedCode N)

/-- The value at a dart inside of the flow along the arc that leaves at `q`. -/
noncomputable def arcFlow (q : ZMod N) (d : T.code.Dart) : ℤ :=
  if T.OnArc d ∧ T.exitPoint d = q then (if T.ori.out d then 1 else -1) else 0

/-- The sign of an inside crossing of the arcs that leave at `q` and at `q'`, with the arc of `q`
taken as over, and zero at other crossings. -/
noncomputable def meetSign (q q' : ZMod N) (c : T.code.Crossing) : ℤ :=
  if T.OnSide true c then
    if T.OnArc (c, 0) ∧ T.OnArc (c, 1) then
      if T.exitPoint (c, 0) = q ∧ T.exitPoint (c, 1) = q' then
        if T.code.isOver (c, 0) then T.code.sign T.ori c else -T.code.sign T.ori c
      else if T.exitPoint (c, 1) = q ∧ T.exitPoint (c, 0) = q' then
        if T.code.isOver (c, 1) then T.code.sign T.ori c else -T.code.sign T.ori c
      else 0
    else 0
  else 0

/-- The sum of the signs of the inside crossings of the arc that leaves at `q` with the arc that
leaves at `q'`, the first arc taken as over. -/
noncomputable def meetNumber (q q' : ZMod N) : ℤ :=
  ∑ c, T.meetSign q q' c

variable {T}

/-- Along an arc inside the flow changes sign. -/
theorem arcFlow_edge (q : ZMod N) {d : T.code.Dart} (hd : T.region d = some true) :
    T.arcFlow q (T.code.edge d) = -T.arcFlow q d := by
  have hon : T.OnArc (T.code.edge d) ↔ T.OnArc d := by
    simp only [OnArc, T.code.componentOf_edge]
  by_cases ha : T.OnArc d
  · simp only [arcFlow, hon, exitPoint_edge hd ha, T.ori.out_edge]
    cases T.ori.out d <;> split_ifs <;> simp_all
  · simp [arcFlow, hon, ha]

/-- The flow of an arc at the two darts of a passage. -/
theorem arcFlow_opp (q : ZMod N) (d : T.code.Dart) :
    T.arcFlow q (T.code.opp d) = -T.arcFlow q d := by
  have hon : T.OnArc (T.code.opp d) ↔ T.OnArc d := by
    simp only [OnArc, T.code.componentOf_opp]
  simp only [arcFlow, hon, (toExit_opp d).2, T.ori.out_opp]
  cases T.ori.out d <;> split_ifs <;> simp_all

/-- The inward value of the flow of the arc from `p` to `q` at a marked crossing. -/
theorem arcFlow_mark {p q : ZMod N} (hp : T.dir p = true)
    (hq : T.exitPoint (T.mark p, 0) = q) (r : ZMod N) :
    T.arcFlow q (T.mark r, 0) = forwardArc q p (r - 1) - forwardArc q p r := by
  have hdq : T.dir q = false := hq ▸ (exitPoint_spec (region_mark_zero p) (onArc_mark p)).1
  have hqp : q ≠ p := fun h => by rw [h, hp] at hdq; cases hdq
  rw [forwardArc_pred hqp, arcFlow]
  simp only [onArc_mark, true_and, show T.ori.out (T.mark r, 0) = T.dir r from rfl]
  cases hr : T.dir r
  · have hne : r ≠ p := fun h => by rw [h, hp] at hr; cases hr
    rw [(toExit_mark hr).2]
    simp [hne]
  · have hne : r ≠ q := fun h => by rw [h, hdq] at hr; cases hr
    by_cases h : r = p
    · subst h
      simp [hq]
    · have : T.exitPoint (T.mark r, 0) ≠ q := fun e => h (exitPoint_injOn hr hp (e.trans hq.symm))
      simp [hne, h, this]

/-- The pairing of the flows of two different arcs at a crossing inside. -/
theorem crossPairing_arcFlow {q q' : ZMod N} (hne : q ≠ q') {c : T.code.Crossing}
    (hc : T.OnSide true c) :
    crossPairing (fun i => T.arcFlow q (c, i)) (fun i => T.arcFlow q' (c, i)) =
      2 * T.meetSign q q' c := by
  have h2 : ∀ q, T.arcFlow q (c, 2) = -T.arcFlow q (c, 0) := fun q => arcFlow_opp q (c, 0)
  have h3 : ∀ q, T.arcFlow q (c, 3) = -T.arcFlow q (c, 1) := fun q => arcFlow_opp q (c, 1)
  have hov : T.code.isOver (c, 1) = !T.code.isOver (c, 0) := T.code.isOver_rot c 0
  have hP : crossPairing (fun i => T.arcFlow q (c, i)) (fun i => T.arcFlow q' (c, i)) =
      2 * (T.arcFlow q (c, 0) * T.arcFlow q' (c, 1) -
        T.arcFlow q (c, 1) * T.arcFlow q' (c, 0)) := by
    simp only [crossPairing]
    rw [h2 q, h2 q', h3 q, h3 q']
    ring
  rw [hP, meetSign, if_pos hc, T.code.sign_eq_ite T.ori c 0, zero_add, hov]
  congr 1
  unfold arcFlow
  generalize T.exitPoint (c, 0) = a, T.exitPoint (c, 1) = b, T.ori.out (c, 0) = o₀,
    T.ori.out (c, 1) = o₁, T.code.isOver (c, 0) = v
  by_cases hA : T.OnArc (c, 0) <;> by_cases hB : T.OnArc (c, 1)
  · by_cases ha : a = q <;> by_cases ha' : a = q' <;> by_cases hb : b = q <;>
      by_cases hb' : b = q' <;> simp [hA, hB, ha, ha', hb, hb', hne, hne.symm] <;>
      (try subst_vars) <;> cases o₀ <;> cases o₁ <;> cases v <;> simp_all
  all_goals simp [hA, hB]

/-- **Two arcs meet as their chords do.**  For arcs from `p` to `q` and from `p'` to `q'` the
signs of their crossings, the first taken as over, add up to the intersection number of the two
chords, whatever the inside of the code. -/
theorem meetNumber_eq_chordSign {p p' q q' : ZMod N} (hp : T.dir p = true) (hp' : T.dir p' = true)
    (hne : p ≠ p') (hq : T.exitPoint (T.mark p, 0) = q)
    (hq' : T.exitPoint (T.mark p', 0) = q') :
    T.meetNumber q q' = chordSign p q p' q' := by
  have hdq : T.dir q = false := hq ▸ (exitPoint_spec (region_mark_zero p) (onArc_mark p)).1
  have hdq' : T.dir q' = false := hq' ▸ (exitPoint_spec (region_mark_zero p') (onArc_mark p')).1
  have hdir : ∀ {a b : ZMod N}, T.dir a = true → T.dir b = false → b ≠ a := fun ha hb h => by
    rw [h, ha] at hb; cases hb
  have hqq : q ≠ q' := fun h => hne (exitPoint_injOn hp hp' (by rw [hq, hq', h]))
  have hflow : ∀ {p q}, T.dir p = true → T.exitPoint (T.mark p, 0) = q →
      (∀ d, T.completed true (T.arcFlow q) (forwardArc q p) (T.code.edge d) =
        -T.completed true (T.arcFlow q) (forwardArc q p) d) ∧
      ∀ c, ∑ i : ZMod 4, T.completed true (T.arcFlow q) (forwardArc q p) (c, i) = 0 :=
    fun {p q} hp hq => T.completed_flow true _ _ (fun d hd => arcFlow_edge q hd)
      (fun c _ => by
        have h2 : T.arcFlow q (c, 2) = -T.arcFlow q (c, 0) := arcFlow_opp q (c, 0)
        have h3 : T.arcFlow q (c, 3) = -T.arcFlow q (c, 1) := arcFlow_opp q (c, 1)
        rw [show ∑ i : ZMod 4, T.arcFlow q (c, i) = T.arcFlow q (c, 0) + T.arcFlow q (c, 1) +
          T.arcFlow q (c, 2) + T.arcFlow q (c, 3) from
            Fin.sum_univ_four fun i : ZMod 4 => T.arcFlow q (c, i), h2, h3]
        ring)
      fun r => by
        rw [if_pos rfl, arcFlow_mark hp hq]
        ring
  set x := T.completed true (T.arcFlow q) (forwardArc q p)
  set y := T.completed true (T.arcFlow q') (forwardArc q' p')
  have h0 := sum_crossPairing_eq_zero T.code T.code.planar.out x y (hflow hp hq).1
    (hflow hp' hq').1 (hflow hp hq).2 (hflow hp' hq').2
  have hin : ∀ c, crossPairing (fun i => x (c, i)) (fun i => y (c, i)) =
      2 * T.meetSign q q' c + if T.IsMarked c then
        crossPairing (fun i => x (c, i)) (fun i => y (c, i)) else 0 := fun c => by
    by_cases hm : T.IsMarked c
    · rw [if_pos hm, meetSign, if_neg fun h => h.1 hm, mul_zero, zero_add]
    rw [if_neg hm, add_zero]
    cases hi : T.inner c
    · have hr : ∀ i, T.region (c, i) = some (!true) := fun i => by
        rw [T.region_of_not_isMarked hm, hi]; rfl
      simp only [x, y, completed_of_other T (hr _), meetSign]
      rw [if_neg fun h => by rw [h.2] at hi; cases hi]
      rfl
    · have hr : ∀ i, T.region (c, i) = some true := fun i => by
        rw [T.region_of_not_isMarked hm, hi]
      simp only [x, y, completed_of_side T (hr _)]
      exact crossPairing_arcFlow hqq ⟨hm, hi⟩
  rw [Finset.sum_congr rfl fun c _ => hin c, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
  have hmark : ∀ F : T.code.Crossing → ℤ,
      ∑ c, (if T.IsMarked c then F c else 0) = ∑ r, F (T.mark r) := fun F => by
    rw [← Finset.sum_filter, ← Finset.sum_image fun a _ b _ h => T.mark_injective h]
    congr 1
    ext c
    rw [Finset.mem_filter, Finset.mem_image]
    simp [IsMarked]
  rw [hmark] at h0
  have hr : ∀ r, crossPairing (fun i => x (T.mark r, i)) (fun i => y (T.mark r, i)) =
      forwardArc q p r * forwardArc q' p' (r - 1) -
        forwardArc q p (r - 1) * forwardArc q' p' r := fun r => by
    have e0 : ∀ {f s}, T.completed true f s (T.mark r, 0) = f (T.mark r, 0) :=
      T.completed_of_side (region_mark_zero r)
    have e2 : ∀ {f s}, T.completed true f s (T.mark r, 2) = 0 :=
      T.completed_of_other (by rw [T.region_mark]; rfl)
    simp only [crossPairing, x, y, e0, e2, (T.completed_circle r).1, (T.completed_circle r).2,
      arcFlow_mark hp hq, arcFlow_mark hp' hq']
    ring
  rw [Finset.sum_congr rfl fun r _ => hr r, sum_forwardArc_eq (hdir hp' hdq') (hdir hp hdq)
    hqq.symm (hdir hp hdq') (hdir hp' hdq).symm hne.symm] at h0
  unfold meetNumber
  linarith

end MarkedCode

end Mutation

end LinkPoly
