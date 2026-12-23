/-
Smoothing an inside crossing of two arcs of a marked code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Normal
import Canon.Lemmas.Diagram.Resolve

/-!
# Smoothings at a crossing of two arcs

At a crossing inside of the arcs that leave at `q` and at `q'` the oriented smoothing exchanges
the parts of these arcs before the crossing: the new arc to `q` runs along the arc to `q'` up to
the crossing and along the arc to `q` after it.  The other arcs and the closed strands stay.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.Meets`, `LinkPoly.Mutation.MarkedCode.passageTo`: crossings of two
  arcs, and the passages left there up to an exit.
* `LinkPoly.Mutation.MarkedCode.liftExit`: the exits after the smoothing, on the darts of the code.

## Main statements

* `LinkPoly.Mutation.MarkedCode.Meets.onArc_smoothAt_iff`, `Meets.exitPoint_smoothAt`,
  `Meets.exitPoint_smoothAt_mark`: arcs and exits of the smoothing.
* `LinkPoly.Mutation.MarkedCode.Meets.freeCount_smoothAt`: its closed strands.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (arrival arrival_of_out_eq_false)

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-- A crossing inside of the arcs that leave at `q` and at `q'`. -/
def Meets (q q' : ZMod N) (c : T.code.Crossing) : Prop :=
  T.OnSide true c ∧ T.OnArc (c, 0) ∧ T.OnArc (c, 1) ∧
    (T.exitPoint (c, 0) = q ∧ T.exitPoint (c, 1) = q' ∨
      T.exitPoint (c, 0) = q' ∧ T.exitPoint (c, 1) = q)

/-- The number of passages left at a crossing up to the exit `q`. -/
noncomputable def passageTo (q : ZMod N) (c : T.code.Crossing) : ℕ :=
  if T.exitPoint (c, 0) = q then T.toExit (c, 0) else T.toExit (c, 1)

/-- The exits after smoothing the crossing `c` of the arcs to `q` and `q'`: the darts before the
crossing exchange them. -/
noncomputable def liftExit (q q' : ZMod N) (c : T.code.Crossing) (d : T.code.Dart) : ZMod N :=
  if T.exitPoint d = q ∧ T.passageTo q c < T.toExit d then q'
  else if T.exitPoint d = q' ∧ T.passageTo q' c < T.toExit d then q
  else T.exitPoint d

variable {T} {q q' : ZMod N} {c : T.code.Crossing}

/-- The two arcs are not ordered. -/
theorem Meets.symm (h : T.Meets q q' c) : T.Meets q' q c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.symm⟩

/-- The arcs and the passages at the four darts. -/
theorem Meets.dart (h : T.Meets q q' c) (hne : q ≠ q') (i : ZMod 4) :
    T.OnArc (c, i) ∧ (T.exitPoint (c, i) = q ∨ T.exitPoint (c, i) = q') ∧
      T.toExit (c, i) = T.passageTo (T.exitPoint (c, i)) c ∧
      T.exitPoint (c, i + 1) ≠ T.exitPoint (c, i) := by
  obtain ⟨-, a0, a1, he⟩ := h
  have h01 : T.exitPoint (c, 1) ≠ T.exitPoint (c, 0) := by
    rcases he with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1] <;> first | exact hne | exact hne.symm
  have a2 : T.OnArc (c, 2) := (onArc_opp (c, 0)).2 a0
  have a3 : T.OnArc (c, 3) := (onArc_opp (c, 1)).2 a1
  obtain ⟨t2, e2⟩ : T.toExit (c, 2) = T.toExit (c, 0) ∧ T.exitPoint (c, 2) = T.exitPoint (c, 0) :=
    toExit_opp (T := T) (c, 0)
  obtain ⟨t3, e3⟩ : T.toExit (c, 3) = T.toExit (c, 1) ∧ T.exitPoint (c, 3) = T.exitPoint (c, 1) :=
    toExit_opp (T := T) (c, 1)
  have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have p0 : T.toExit (c, 0) = T.passageTo (T.exitPoint (c, 0)) c := (if_pos rfl).symm
  have p1 : T.toExit (c, 1) = T.passageTo (T.exitPoint (c, 1)) c := (if_neg h01.symm).symm
  rcases key i with rfl | rfl | rfl | rfl
  · exact ⟨a0, he.imp And.left And.left, p0, h01⟩
  · refine ⟨a1, he.symm.imp And.right And.right, p1, ?_⟩
    rw [show (1 : ZMod 4) + 1 = 2 from rfl, e2]
    exact h01.symm
  · refine ⟨a2, by rw [e2]; exact he.imp And.left And.left, by rw [t2, e2]; exact p0, ?_⟩
    rw [show (2 : ZMod 4) + 1 = 3 from rfl, e2, e3]
    exact h01
  · refine ⟨a3, by rw [e3]; exact he.symm.imp And.right And.right, by rw [t3, e3]; exact p1, ?_⟩
    rw [show (3 : ZMod 4) + 1 = 0 from rfl, e3]
    exact h01.symm

/-- An arc passes the crossing once. -/
theorem Meets.toExit_ne (h : T.Meets q q' c) (hne : q ≠ q') {d : T.code.Dart}
    (hd : T.region d = some true) (ha : T.OnArc d) (hdc : d.1 ≠ c)
    (hq : T.exitPoint d = q ∨ T.exitPoint d = q') :
    T.toExit d ≠ T.passageTo (T.exitPoint d) c := by
  intro e
  have key : ∀ i, T.exitPoint (c, i) = T.exitPoint d → False := fun i ei => by
    obtain ⟨hai, -, hti, -⟩ := h.dart hne i
    rcases eq_or_eq_opp_of_toExit hd ha (T.region_of_onSide (d := (c, i)) h.1) hai ei.symm
      (by rw [hti, ei]; exact e) with e' | e'
    · exact hdc (congrArg Prod.fst e').symm
    · exact hdc (congrArg Prod.fst e').symm
  rcases hq with hq | hq <;> rcases h.2.2.2 with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact key 0 (e0.trans hq.symm)
  · exact key 1 (e1.trans hq.symm)
  · exact key 1 (e1.trans hq.symm)
  · exact key 0 (e0.trans hq.symm)

/-- No arc of the crossing returns to it. -/
theorem Meets.edge_fst_ne (h : T.Meets q q' c) (hne : q ≠ q') (i : ZMod 4) :
    (T.code.edge (c, i)).1 ≠ c := by
  intro e
  obtain ⟨hai, -, hti, -⟩ := h.dart hne i
  have hr : T.region (c, i) = some true := T.region_of_onSide (d := (c, i)) h.1
  have he : T.exitPoint (T.code.edge (c, i)) = T.exitPoint (c, i) := exitPoint_edge hr hai
  obtain ⟨j, hj⟩ : ∃ j, T.code.edge (c, i) = (c, j) := ⟨_, Prod.ext e rfl⟩
  obtain ⟨-, -, htj, -⟩ := h.dart hne j
  rw [← hj, he, ← hti] at htj
  cases hout : T.ori.out (c, i)
  · have := (toExit_edge (d := T.code.edge (c, i)) (by rw [T.region_edge, hr])
      ((onArc_edge _).2 hai) (by rw [T.ori.out_edge, hout]; rfl)).1
    rw [T.code.edge_edge, htj] at this
    omega
  · have := (toExit_edge hr hai hout).1
    rw [htj] at this
    omega

/-- The oriented smoothing joins a dart to a dart of the other arc that leaves in the other
sense. -/
theorem Meets.smooth (h : T.Meets q q' c) (hne : q ≠ q') (i : ZMod 4) :
    (T.code.smooth (fun _ => T.code.orientedState T.ori c) (c, i)).1 = c ∧
      T.ori.out (T.code.smooth (fun _ => T.code.orientedState T.ori c) (c, i)) = !T.ori.out (c, i) ∧
      T.exitPoint (T.code.smooth (fun _ => T.code.orientedState T.ori c) (c, i)) ≠
        T.exitPoint (c, i) := by
  refine ⟨T.code.smooth_fst _ _, PD.out_smooth_orientedState (D := T.code) (c := c) T.ori i, ?_⟩
  unfold PD.smooth
  split_ifs
  · exact (h.dart hne i).2.2.2
  · have := (h.dart hne (i - 1)).2.2.2
    rw [sub_add_cancel] at this
    exact this.symm

/-- The arcs and exits of the smoothing at a dart on an arc. -/
theorem Meets.smoothAt_aux (h : T.Meets q q' c) (hne : q ≠ q') :
    ∀ n (x : (T.smoothAt c h.1.1).code.Dart),
      (if T.liftExit q q' c (T.code.resolveDart c (T.code.orientedState T.ori c) x) =
          T.exitPoint (T.code.resolveDart c (T.code.orientedState T.ori c) x)
        then T.toExit (T.code.resolveDart c (T.code.orientedState T.ori c) x)
        else T.depth + 1 + T.toExit (T.code.resolveDart c (T.code.orientedState T.ori c) x)) = n →
      T.region (T.code.resolveDart c (T.code.orientedState T.ori c) x) = some true →
      T.OnArc (T.code.resolveDart c (T.code.orientedState T.ori c) x) →
      (T.smoothAt c h.1.1).OnArc x ∧ (T.smoothAt c h.1.1).exitPoint x =
        T.liftExit q q' c (T.code.resolveDart c (T.code.orientedState T.ori c) x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hd ha
    let W := T.smoothAt c h.1.1
    let res := T.code.resolveDart c (T.code.orientedState T.ori c)
    have hWr : ∀ z, W.region z = T.region (res z) := T.region_smoothAt h.1.1
    obtain ⟨xy, hxy, hout, hyr⟩ : ∃ xy : W.code.Dart, (xy = x ∨ xy = W.code.opp x) ∧
        (T.ori.out (res xy) = true ∨ ∃ p, T.dir p = false ∧ res xy = (T.mark p, 0)) ∧
        T.region (res xy) = some true := by
      cases ho : T.ori.out (res x)
      · rcases eq_mark_or_onSide hd with hs | ⟨p, hp⟩
        · refine ⟨W.code.opp x, Or.inr rfl, Or.inl ?_, region_opp hs⟩
          show T.ori.out (T.code.opp (res x)) = true
          rw [T.ori.out_opp, ho]; rfl
        · exact ⟨x, Or.inl rfl, Or.inr ⟨p, (congrArg T.ori.out hp).symm.trans ho, hp⟩, hd⟩
      · exact ⟨x, Or.inl rfl, Or.inl ho, hd⟩
    obtain ⟨hya, hyt, hyq⟩ : T.OnArc (res xy) ∧ T.toExit (res xy) = T.toExit (res x) ∧
        T.exitPoint (res xy) = T.exitPoint (res x) := by
      rcases hxy with rfl | rfl
      · exact ⟨ha, rfl, rfl⟩
      · exact ⟨(onArc_opp (res x)).2 ha, (toExit_opp (res x)).1, (toExit_opp (res x)).2⟩
    have hlift : T.liftExit q q' c (res xy) = T.liftExit q q' c (res x) := by
      unfold liftExit; rw [hyt, hyq]
    suffices hs : W.OnArc xy ∧ W.exitPoint xy = T.liftExit q q' c (res xy) by
      rw [← hlift, ← hs.2]
      rcases hxy with rfl | rfl
      · exact ⟨hs.1, rfl⟩
      · exact ⟨(onArc_opp x).1 hs.1, (toExit_opp x).2.symm⟩
    rcases hout with hout | ⟨p, hp, e⟩
    swap
    · have hxe : xy = (W.mark p, 0) :=
        T.code.resolveDart_injective c _ (e.trans (resolveDart_mark_smoothAt h.1.1 p 0).symm)
      rw [hxe]
      refine ⟨onArc_mark p, ?_⟩
      rw [(toExit_mark ((T.dir_smoothAt c h.1.1 p).trans hp)).2,
        show res (W.mark p, 0) = (T.mark p, 0) from resolveDart_mark_smoothAt h.1.1 p 0]
      unfold liftExit
      obtain ⟨e0, e1⟩ := toExit_mark hp
      rw [e0, e1, if_neg (fun hh => (Nat.not_lt_zero _) hh.2),
        if_neg (fun hh => (Nat.not_lt_zero _) hh.2)]
    obtain ⟨t1, t2⟩ := toExit_edge hyr hya hout
    have hyc : (res xy).1 ≠ c := PD.skip_ne c xy.1
    have hx' : res (W.code.edge xy) =
        T.code.resolveEdge c (T.code.orientedState T.ori c) (res xy) :=
      T.code.resolveDart_edge _ _ _
    have hWy : W.region xy = some true := (hWr xy).trans hyr
    suffices hz : ∀ z, T.code.resolveEdge c (T.code.orientedState T.ori c) (res xy) = z →
        T.OnArc z ∧ T.region z = some true ∧ T.liftExit q q' c z = T.liftExit q q' c (res xy) ∧
        (if T.liftExit q q' c z = T.exitPoint z then T.toExit z else T.depth + 1 + T.toExit z) <
          n by
      obtain ⟨za, zr, zl, zm⟩ := hz _ rfl
      rw [← hx'] at za zr zl zm
      obtain ⟨i1, i2⟩ := ih _ zm (W.code.edge xy) rfl zr za
      have hWa : W.OnArc xy := (onArc_edge xy).1 i1
      exact ⟨hWa, by rw [← exitPoint_edge hWy hWa, i2, zl]⟩
    have hle : ∀ d, T.toExit d ≤ T.depth := fun d => Finset.le_sup (Finset.mem_univ d)
    have hea : T.OnArc (T.code.edge (res xy)) := (onArc_edge _).2 hya
    have her : T.region (T.code.edge (res xy)) = some true := (T.region_edge _).trans hyr
    rintro z rfl
    by_cases hc' : (T.code.edge (res xy)).1 = c
    · -- the arc turns at the crossing
      obtain ⟨j, hj⟩ : ∃ j, T.code.edge (res xy) = (c, j) := ⟨_, Prod.ext hc' rfl⟩
      obtain ⟨sf, so, se⟩ := h.smooth hne j
      obtain ⟨k, hk⟩ : ∃ k, T.code.smooth (fun _ => T.code.orientedState T.ori c) (c, j) = (c, k) :=
        ⟨_, Prod.ext sf rfl⟩
      rw [hk] at so se
      have hk' : (T.code.edge (c, k)).1 ≠ c := h.edge_fst_ne hne k
      have hz :
          T.code.resolveEdge c (T.code.orientedState T.ori c) (res xy) = T.code.edge (c, k) := by
        refine (if_neg hyc).trans ((if_neg (not_not.2 hc')).trans ?_)
        rw [hj, hk]
        exact if_pos hk'
      obtain ⟨hjA, hjQ, hjT, -⟩ := h.dart hne j
      obtain ⟨hkA, hkQ, hkT, -⟩ := h.dart hne k
      have hkr : T.region (c, k) = some true := T.region_of_onSide (d := (c, k)) h.1
      have hjo : T.ori.out (c, j) = false := by rw [← hj, T.ori.out_edge, hout]; rfl
      obtain ⟨u1, u2⟩ := toExit_edge hkr hkA (by rw [so, hjo]; rfl)
      rw [hj, hjT] at t1
      rw [hj] at t2
      rw [hkT] at u1
      rw [hz]
      refine ⟨(onArc_edge _).2 hkA, (T.region_edge _).trans hkr, ?_⟩
      have hzl : T.liftExit q q' c (T.code.edge (c, k)) = T.exitPoint (c, k) := by
        unfold liftExit
        rw [u2]
        rw [if_neg (fun hh => by rw [hh.1] at u1; omega),
          if_neg (fun hh => by rw [hh.1] at u1; omega)]
      have hyl : T.liftExit q q' c (res xy) = T.exitPoint (c, k) := by
        unfold liftExit
        rw [← t2]
        rcases hjQ with ej | ej <;> rcases hkQ with ek | ek
        · exact absurd (ek.trans ej.symm) se
        · rw [ej] at t1
          rw [if_pos ⟨ej, by omega⟩, ek]
        · rw [ej] at t1
          rw [if_neg (fun hh => hne (hh.1.symm.trans ej)), if_pos ⟨ej, by omega⟩, ek]
        · exact absurd (ek.trans ej.symm) se
      refine ⟨hzl.trans hyl.symm, ?_⟩
      rw [if_pos (by rw [hzl, u2]), ← hn, ← hlift, ← hyq, ← hyt,
        if_neg (by rw [hyl, ← t2]; exact se)]
      have := hle (T.code.edge (c, k))
      omega
    · have hz : T.code.resolveEdge c (T.code.orientedState T.ori c) (res xy) =
          T.code.edge (res xy) := (if_neg hyc).trans (if_pos hc')
      rw [hz]
      refine ⟨hea, her, ?_⟩
      have hl : T.liftExit q q' c (T.code.edge (res xy)) = T.liftExit q q' c (res xy) := by
        have hne' := fun hq => h.toExit_ne hne her hea hc' hq
        rw [t2] at hne'
        have hiff : ∀ Q, (Q = q ∨ Q = q') →
            ((T.exitPoint (res xy) = Q ∧ T.passageTo Q c < T.toExit (T.code.edge (res xy))) ↔
              (T.exitPoint (res xy) = Q ∧ T.passageTo Q c < T.toExit (res xy))) := by
          refine fun Q hQ => and_congr_right fun e => ?_
          have := hne' (by rw [e]; exact hQ)
          rw [e] at this
          omega
        unfold liftExit
        rw [t2]
        exact if_congr (hiff q (Or.inl rfl)) rfl (if_congr (hiff q' (Or.inr rfl)) rfl rfl)
      refine ⟨hl, ?_⟩
      rw [hl, t2, ← hn, ← hlift, ← hyq, ← hyt]
      split_ifs <;> omega

/-- A dart inside of the smoothing on an arc of the code is on an arc. -/
theorem Meets.onArc_smoothAt_iff (h : T.Meets q q' c) (hne : q ≠ q')
    {x : (T.smoothAt c h.1.1).code.Dart} (hx : (T.smoothAt c h.1.1).region x = some true) :
    (T.smoothAt c h.1.1).OnArc x ↔
      T.OnArc (T.code.resolveDart c (T.code.orientedState T.ori c) x) := by
  have hd : T.region (T.code.resolveDart c (T.code.orientedState T.ori c) x) = some true :=
    (T.region_smoothAt h.1.1 x).symm.trans hx
  refine ⟨fun ha => ?_, fun ha => (h.smoothAt_aux hne _ x rfl hd ha).1⟩
  have hf : T.IsStrandFun fun d => decide (T.OnArc d) :=
    ⟨fun d _ => decide_eq_decide.2 (onArc_edge d), fun d _ => decide_eq_decide.2 (onArc_opp d)⟩
  have := (hf.smoothAt h.1 fun i =>
    decide_eq_decide.2 (iff_of_true (h.dart hne i).1 (h.dart hne 0).1)).apply_exitPoint hx ha
  simp only [Function.comp_apply, resolveDart_mark_smoothAt h.1.1] at this
  exact (decide_eq_decide.1 this).1 (onArc_mark _)

/-- **The exits of the smoothing.** -/
theorem Meets.exitPoint_smoothAt (h : T.Meets q q' c) (hne : q ≠ q')
    {x : (T.smoothAt c h.1.1).code.Dart} (hx : (T.smoothAt c h.1.1).region x = some true)
    (ha : (T.smoothAt c h.1.1).OnArc x) :
    (T.smoothAt c h.1.1).exitPoint x =
      T.liftExit q q' c (T.code.resolveDart c (T.code.orientedState T.ori c) x) :=
  (h.smoothAt_aux hne _ x rfl ((T.region_smoothAt h.1.1 x).symm.trans hx)
    ((h.onArc_smoothAt_iff hne hx).1 ha)).2

/-- An entry is the first passage of its arc. -/
theorem toExit_le_mark {p : ZMod N} (hp : T.dir p = true) {d : T.code.Dart}
    (hd : T.region d = some true) (ha : T.OnArc d)
    (hq : T.exitPoint d = T.exitPoint (T.mark p, 0)) : T.toExit d ≤ T.toExit (T.mark p, 0) := by
  by_contra hlt
  obtain ⟨-, hn⟩ := exitPoint_spec (region_mark_zero (T := T) p) (onArc_mark p)
  obtain ⟨-, hm⟩ := exitPoint_spec hd ha
  obtain ⟨-, hmin⟩ := toExit_spec hd ha
  rw [hq] at hm
  have harr : arrival T.ori (T.mark p, 0) = (T.mark p, 2) := if_pos hp
  rw [harr] at hn
  have e : ((T.mark p, 2) : T.code.Dart) =
      (nextPass T.code)^[T.toExit d - T.toExit (T.mark p, 0)] (arrival T.ori d) := by
    refine (nextPass T.code).injective.iterate (T.toExit (T.mark p, 0)) ?_
    rw [hn, ← hm, ← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]
  have hr := (isEntry_iterate (isEntry_arrival hd) (T.toExit d - T.toExit (T.mark p, 0))
    fun k hk => hmin k (by omega)).2 (by omega)
  rw [← e, T.region_mark] at hr
  exact absurd hr (by decide)

/-- **The new arcs pair the entries with the exchanged exits.** -/
theorem Meets.exitPoint_smoothAt_mark (h : T.Meets q q' c) (hne : q ≠ q') {p : ZMod N}
    (hp : T.dir p = true) :
    (T.smoothAt c h.1.1).exitPoint ((T.smoothAt c h.1.1).mark p, 0) =
      Equiv.swap q q' (T.exitPoint (T.mark p, 0)) := by
  rw [h.exitPoint_smoothAt hne (region_mark_zero p) (onArc_mark p),
    resolveDart_mark_smoothAt h.1.1]
  have hmc : T.mark p ≠ c := fun e => h.1.1 ⟨p, e⟩
  have key : ∀ Q, (Q = q ∨ Q = q') → T.exitPoint (T.mark p, 0) = Q →
      T.passageTo Q c < T.toExit (T.mark p, 0) := by
    intro Q hQ e
    obtain ⟨i, hi⟩ : ∃ i, T.exitPoint (c, i) = Q := by
      rcases hQ with rfl | rfl <;> rcases h.2.2.2 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
        first | exact ⟨0, e0⟩ | exact ⟨1, e1⟩
    obtain ⟨hai, -, hti, -⟩ := h.dart hne i
    have := toExit_le_mark hp (T.region_of_onSide (d := (c, i)) h.1) hai (hi.trans e.symm)
    have := h.toExit_ne hne (region_mark_zero p) (onArc_mark p) hmc (by rw [e]; exact hQ)
    rw [e] at this
    rw [hti, hi] at *
    omega
  unfold liftExit
  by_cases e1 : T.exitPoint (T.mark p, 0) = q
  · rw [if_pos ⟨e1, key q (Or.inl rfl) e1⟩, e1, Equiv.swap_apply_left]
  by_cases e2 : T.exitPoint (T.mark p, 0) = q'
  · rw [if_neg fun hh => e1 hh.1, if_pos ⟨e2, key q' (Or.inr rfl) e2⟩, e2, Equiv.swap_apply_right]
  · rw [if_neg fun hh => e1 hh.1, if_neg fun hh => e2 hh.1,
      Equiv.swap_apply_of_ne_of_ne e1 e2]

/-- The closed strands inside keep their arcs. -/
theorem Meets.resolveEdge_free (h : T.Meets q q' c) (hne : q ≠ q') {d : T.code.Dart}
    (hd : d ∈ T.freeDarts) :
    T.code.resolveEdge c (T.code.orientedState T.ori c) d = T.code.edge d := by
  have hc : ∀ e : T.code.Dart, e ∈ T.freeDarts → e.1 ≠ c := fun e he e1 => by
    obtain ⟨x, i⟩ := e
    subst e1
    exact (Finset.mem_filter.1 he).2.2 (h.dart hne i).1
  exact (if_neg (hc d hd)).trans (if_pos (hc _ (edge_mem_freeDarts.2 hd)))

/-- The closed strands of the smoothing are those of the code. -/
theorem Meets.mem_freeDarts_smoothAt (h : T.Meets q q' c) (hne : q ≠ q')
    {x : (T.smoothAt c h.1.1).code.Dart} :
    x ∈ (T.smoothAt c h.1.1).freeDarts ↔
      T.code.resolveDart c (T.code.orientedState T.ori c) x ∈ T.freeDarts := by
  simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and, ← T.region_smoothAt h.1.1]
  exact and_congr_right fun hx => not_congr (h.onArc_smoothAt_iff hne hx)

/-- Two darts of closed strands of the smoothing lie on one component exactly if they do so in
the code. -/
theorem Meets.componentOf_smoothAt_free_iff (h : T.Meets q q' c) (hne : q ≠ q')
    {x x' : (T.smoothAt c h.1.1).code.Dart} (hx : x ∈ (T.smoothAt c h.1.1).freeDarts)
    (hx' : x' ∈ (T.smoothAt c h.1.1).freeDarts) :
    (T.smoothAt c h.1.1).code.componentOf x = (T.smoothAt c h.1.1).code.componentOf x' ↔
      T.code.componentOf (T.code.resolveDart c (T.code.orientedState T.ori c) x) =
        T.code.componentOf (T.code.resolveDart c (T.code.orientedState T.ori c) x') := by
  classical
  let W := T.smoothAt c h.1.1
  let res := T.code.resolveDart c (T.code.orientedState T.ori c)
  have hmem : ∀ {z}, z ∈ W.freeDarts ↔ res z ∈ T.freeDarts := h.mem_freeDarts_smoothAt hne
  have hedge : ∀ z, z ∈ W.freeDarts → res (W.code.edge z) = T.code.edge (res z) := fun z hz =>
    (T.code.resolveDart_edge _ _ _).trans (h.resolveEdge_free hne (hmem.1 hz))
  constructor
  · intro e
    have := W.code.eq_of_componentOf_eq
      (fun z => if z ∈ W.freeDarts then some (T.code.componentOf (res z)) else none)
      (fun z => ?_) (fun z => ?_) e
    · have := ((if_pos hx).symm.trans this).trans (if_pos hx')
      exact Option.some.inj this
    · by_cases hz : z ∈ W.freeDarts
      · rw [if_pos hz, if_pos (edge_mem_freeDarts.2 hz), hedge z hz, T.code.componentOf_edge]
      · rw [if_neg hz, if_neg fun e' => hz (edge_mem_freeDarts.1 e')]
    · exact if_congr opp_mem_freeDarts_iff
        (congrArg some (T.code.componentOf_opp (res z))) rfl
  · intro e
    let g : T.code.Dart → Option W.code.Component := fun d =>
      if hd : d ∈ T.freeDarts then some (W.code.componentOf (PD.unskip c d.1 (fun e1 => by
        obtain ⟨z, i⟩ := d
        subst e1
        exact (Finset.mem_filter.1 hd).2.2 (h.dart hne i).1), d.2)) else none
    have hg : ∀ z, z ∈ W.freeDarts → g (res z) = some (W.code.componentOf z) := fun z hz => by
      simp only [g, dif_pos (hmem.1 hz)]
      exact congrArg (fun u => some (W.code.componentOf u))
        (Prod.ext (PD.unskip_skip c z.1) rfl)
    have := T.code.eq_of_componentOf_eq g (fun d => ?_) (fun d => ?_) e
    · rw [hg x hx, hg x' hx'] at this
      exact Option.some.inj this
    all_goals
      by_cases hd : d ∈ T.freeDarts
      swap
    · simp only [g, dif_neg hd, dif_neg fun e' => hd (edge_mem_freeDarts.1 e')]
    · obtain ⟨z, hz, rfl⟩ : ∃ z, z ∈ W.freeDarts ∧ res z = d := by
        have h1 : d.1 ≠ c := fun e1 => by
          obtain ⟨z, i⟩ := d
          subst e1
          exact (Finset.mem_filter.1 hd).2.2 (h.dart hne i).1
        have e1 : res (PD.unskip c d.1 h1, d.2) = d := Prod.ext (PD.skip_unskip c _ h1) rfl
        exact ⟨_, hmem.2 (e1.symm ▸ hd), e1⟩
      rw [← hedge z hz, hg _ (edge_mem_freeDarts.2 hz), hg z hz, W.code.componentOf_edge]
    · simp only [g, dif_neg hd, dif_neg fun e' => hd (opp_mem_freeDarts_iff.1 e')]
    · obtain ⟨z, hz, rfl⟩ : ∃ z, z ∈ W.freeDarts ∧ res z = d := by
        have h1 : d.1 ≠ c := fun e1 => by
          obtain ⟨z, i⟩ := d
          subst e1
          exact (Finset.mem_filter.1 hd).2.2 (h.dart hne i).1
        have e1 : res (PD.unskip c d.1 h1, d.2) = d := Prod.ext (PD.skip_unskip c _ h1) rfl
        exact ⟨_, hmem.2 (e1.symm ▸ hd), e1⟩
      rw [show T.code.opp (res z) = res (W.code.opp z) from rfl,
        hg _ (opp_mem_freeDarts hz), hg z hz, W.code.componentOf_opp]

/-- The smoothing closes no circle up. -/
theorem Meets.resolveLoops_eq_zero (h : T.Meets q q' c) (hne : q ≠ q') :
    T.code.resolveLoops c (T.code.orientedState T.ori c) = 0 := by
  have k : ∀ i, T.code.edge (c, i) ≠
      T.code.smooth (fun _ => T.code.orientedState T.ori c) (c, i) := fun i e =>
    h.edge_fst_ne hne i (by rw [e]; exact T.code.smooth_fst _ _)
  unfold PD.resolveLoops
  rw [if_neg (k 0), if_neg (k 2), if_neg fun e => h.edge_fst_ne hne 0 e.1]

/-- **The number of closed strands is kept.** -/
theorem Meets.freeCount_smoothAt (h : T.Meets q q' c) (hne : q ≠ q') :
    (T.smoothAt c h.1.1).freeCount = T.freeCount := by
  classical
  let W := T.smoothAt c h.1.1
  let res := T.code.resolveDart c (T.code.orientedState T.ori c)
  have hmem : ∀ {z}, z ∈ W.freeDarts ↔ res z ∈ T.freeDarts := h.mem_freeDarts_smoothAt hne
  have himage : T.freeDarts = W.freeDarts.image res := by
    ext d
    rw [Finset.mem_image]
    refine ⟨fun hd => ?_, fun ⟨z, hz, e⟩ => e ▸ hmem.1 hz⟩
    have h1 : d.1 ≠ c := fun e1 => by
      obtain ⟨z, i⟩ := d
      subst e1
      exact (Finset.mem_filter.1 hd).2.2 (h.dart hne i).1
    have e1 : res (PD.unskip c d.1 h1, d.2) = d := Prod.ext (PD.skip_unskip c _ h1) rfl
    exact ⟨_, hmem.2 (e1.symm ▸ hd), e1⟩
  have hcard : (T.freeDarts.image T.code.componentOf).card =
      (W.freeDarts.image W.code.componentOf).card := by
    rw [himage, Finset.image_image]
    exact (card_image_eq_card_image _ _ fun u hu v hv =>
      h.componentOf_smoothAt_free_iff hne hu hv).symm
  show T.code.loops + T.code.resolveLoops c (T.code.orientedState T.ori c) +
    (W.freeDarts.image W.code.componentOf).card = _
  rw [h.resolveLoops_eq_zero hne, add_zero, freeCount, hcard]

end MarkedCode

end Mutation

end LinkPoly
