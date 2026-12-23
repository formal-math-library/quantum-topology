/-
A circle over everything contributes one factor to the HOMFLY-PT value.
-/
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.LinkPoly.Mutation.Erase
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Smoothing

/-!
# Erasing the circle of a marked code

The circle of a marked code lies over everything, so it can be erased without changing the value
computed by switching crossings: the crossings away from the circle are switched towards a
stacking in which the circle is lowest, and stacked diagrams have values given by their numbers of
components.  A component without crossings contributes the factor `δ`.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.markList`: the marked crossings as a list.

## Main statements

* `LinkPoly.Mutation.MarkedCode.homflyValue_eq_of_erases`: erasing the circle keeps the value.
* `LinkPoly.Mutation.homflyValue_addLoop`: a component without crossings is the factor `δ`.
* `LinkPoly.Mutation.MarkedCode.closedStrands_markList`: exactly the circle closes up.
* `LinkPoly.Mutation.MarkedCode.straightened_markList`: the arcs with the circle erased.
-/

namespace LinkPoly

namespace Mutation

open Diagram Diagram.PD Descent
open KauffmanDescent (IsStacking target badSet mem_badSet)

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- The single crossing of a code closes up a circle in either smoothing. -/
theorem one_le_resolveLoops {D : PD} (h : D.numCrossings = 1) (c : D.Crossing) (b : Bool) :
    1 ≤ D.resolveLoops c b := by
  have : Subsingleton D.Crossing := Fin.subsingleton_iff_le_one.2 h.le
  unfold PD.resolveLoops
  by_cases hp : D.edge (c, 0) = D.smooth (fun _ => b) (c, 0)
  · rw [if_pos hp]
    omega
  · rw [if_pos (c := (D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth (fun _ => b) (c, 0))).1 = c ∧
      D.edge (c, 0) ≠ D.smooth (fun _ => b) (c, 0))
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, hp⟩]
    omega

/-- **A component without crossings is the factor `δ`**, beside any component. -/
theorem homflyValue_addLoop (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (X : Σ D : PD, D.Orientation)
    (o : X.1.addLoop.Orientation) (ho : o.out = X.2.out)
    (hne : 0 < X.1.numCrossings ∨ 0 < X.1.loops) :
    homflyValue a z δ ⟨X.1.addLoop, o⟩ = δ * homflyValue a z δ X := by
  classical
  induction hn : X.1.numCrossings using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  obtain ⟨H, hH⟩ := KauffmanDescent.exists_isStacking X.1
  induction hk : (badSet X.1 (target X.1 H)).card using Nat.strong_induction_on generalizing X with
  | _ k ih' =>
  have hX : X.1.IsPlanar := X.1.isPlanar
  have hX' : X.1.addLoop.IsPlanar := X.1.addLoop.isPlanar
  by_cases hb : (badSet X.1 (target X.1 H)).Nonempty
  · obtain ⟨c, hc⟩ := hb
    have hlt : (badSet (switched X c).1 (target (switched X c).1 H)).card < k := by
      refine hk ▸ Finset.card_lt_card ?_
      refine Finset.ssubset_iff_of_subset (fun c' hc' => ?_) |>.2 ⟨c, hc, fun hc' => ?_⟩
      · by_cases e : c' = c
        · exact e ▸ hc
        · refine mem_badSet.2 fun hh => (mem_badSet (D := (switched X c).1)).1 hc' ?_
          have e1 : (switched X c).1.oddOver c' = X.1.oddOver c' :=
            if_neg (show ¬ ((c', (1 : ZMod 4)).1 = c) from e)
          exact e1.trans hh
      · refine (mem_badSet (D := (switched X c).1)).1 hc' ?_
        have h1 : X.1.isOver (c, 1) ≠ target X.1 H c := (mem_badSet (D := X.1)).1 hc
        show (if c = c then !X.1.isOver (c, 1) else X.1.isOver (c, 1)) = target X.1 H c
        rw [if_pos rfl]
        cases hq : X.1.isOver (c, 1) <;> cases ht : target X.1 H c <;> simp_all
    have eSw : homflyValue a z δ (switched ⟨X.1.addLoop, o⟩ c) =
        δ * homflyValue a z δ (switched X c) := by
      obtain ⟨oW, hoW⟩ : ∃ oW : (switched X c).1.addLoop.Orientation, oW.out = o.out :=
        ⟨(switched ⟨X.1.addLoop, o⟩ c).2, rfl⟩
      have e : PD.IsoCarrying (switched ⟨X.1.addLoop, o⟩ c).1 (switched X c).1.addLoop
          (switched ⟨X.1.addLoop, o⟩ c).2.out oW.out :=
        ⟨rfl, Equiv.refl _, fun _ => 0, fun x i => by simp only [add_zero]; rfl,
          fun x i => by
            rw [add_zero]
            simp only [switched, PD.addLoop]
            congr 1,
          fun x i => by simp only [add_zero, hoW]; rfl⟩
      rw [(invariantUpTo hδ _).iso _ ⟨(switched X c).1.addLoop, oW⟩
        (switched ⟨X.1.addLoop, o⟩ c).1.isPlanar le_rfl e]
      exact ih' _ hlt (switched X c) oW (hoW.trans ho) hne hn H (hH.switch c) rfl
    have hstate : X.1.addLoop.orientedState o c = X.1.orientedState X.2 c := by
      unfold PD.orientedState
      rw [ho]
      rfl
    have hs1 := numCrossings_smoothed_add_one X c
    have hone : X.1.numCrossings = 1 → 0 < (smoothed X c).1.loops := fun h1 =>
      Nat.lt_of_lt_of_le (one_le_resolveLoops h1 c (X.1.orientedState X.2 c)) (Nat.le_add_left _ _)
    have hne' : 0 < (smoothed X c).1.numCrossings ∨ 0 < (smoothed X c).1.loops := by
      by_cases h1 : X.1.numCrossings = 1
      · exact Or.inr (hone h1)
      · exact Or.inl (by omega)
    obtain ⟨oS, hoS⟩ : ∃ oS : (smoothed X c).1.addLoop.Orientation, oS.out = (smoothed X c).2.out :=
      ⟨⟨(smoothed X c).2.out, (smoothed X c).2.out_edge, (smoothed X c).2.out_opp,
        fun _ => true⟩, rfl⟩
    have eSm : homflyValue a z δ ⟨(smoothed X c).1.addLoop, oS⟩ =
        δ * homflyValue a z δ (smoothed X c) :=
      ih _ (by omega) (smoothed X c) oS hoS hne' rfl
    have eIso : homflyValue a z δ (smoothed ⟨X.1.addLoop, o⟩ c) =
        homflyValue a z δ ⟨(smoothed X c).1.addLoop, oS⟩ := by
      refine (invariantUpTo hδ _).iso _ _ (smoothed ⟨X.1.addLoop, o⟩ c).1.isPlanar le_rfl ?_
      refine ⟨?_, Equiv.refl _, fun _ => 0, fun x i => ?_, fun x i => ?_, fun x i => ?_⟩
      · show X.1.loops + 1 + X.1.addLoop.resolveLoops c _ = X.1.loops + X.1.resolveLoops c _ + 1
        rw [hstate]
        show X.1.loops + 1 + X.1.resolveLoops c _ = _
        omega
      · simp only [add_zero]
        show _ = (X.1.addLoop.resolve c (X.1.addLoop.orientedState o c)).edge (x, i)
        rw [hstate]
        rfl
      · simp only [add_zero]
        rfl
      · simp only [add_zero]
        rw [hoS]
        refine (out_smoothed X c _).trans ?_
        refine Eq.trans ?_ (out_smoothed ⟨X.1.addLoop, o⟩ c _).symm
        rw [ho]
        rfl
    have hsign : X.1.addLoop.sign o c = X.1.sign X.2 c := by
      unfold PD.sign
      rw [ho]
      rfl
    have L := invariantUpTo (a := a) hδ X.1.numCrossings
    rw [L.skein X hX le_rfl c, L.skein ⟨X.1.addLoop, o⟩ hX' le_rfl c, eSw, eIso, eSm, hsign]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hb
    have hstd : ∀ c, X.1.oddOver c = target X.1 H c := fun c => by
      by_contra h
      exact Finset.notMem_empty c (hb ▸ (mem_badSet (D := X.1)).2 h)
    have hpos : 0 < X.1.numComponentsB := by
      rcases hne with h | h
      · exact numComponents_pos_of_crossing X.1 ⟨0, h⟩
      · exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
    rw [homflyValue_of_isStacking hδ X hX hH hstd,
      homflyValue_of_isStacking hδ ⟨X.1.addLoop, o⟩ hX'
        (KauffmanDescent.isStacking_addLoop_iff.2 hH) hstd,
      show X.1.addLoop.numComponentsB = X.1.numComponentsB + 1 from rfl,
      Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel hpos]

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-- The marked crossings, in their order. -/
def markList : List T.code.Crossing :=
  List.ofFn fun i : Fin N => T.mark (i.val : ZMod N)

/-- The members of the list of marks. -/
theorem mem_markList {c : T.code.Crossing} : c ∈ T.markList ↔ T.IsMarked c := by
  simp only [markList, List.mem_ofFn, IsMarked]
  exact ⟨fun ⟨i, e⟩ => ⟨_, e⟩,
    fun ⟨p, e⟩ => ⟨⟨p.val, p.val_lt⟩, by simpa [ZMod.natCast_zmod_val] using e⟩⟩

/-- The list of marks has no repetitions. -/
theorem nodup_markList : T.markList.Nodup := by
  refine List.nodup_ofFn.2 fun i j e => Fin.ext ?_
  have := congrArg ZMod.val (T.mark_injective e)
  rwa [ZMod.val_cast_of_lt i.2, ZMod.val_cast_of_lt j.2] at this

/-- A dart lies on the circle exactly if its component is the one of the circle. -/
theorem region_eq_none_iff_componentOf (d : T.code.Dart) :
    T.region d = none ↔ T.code.componentOf d = T.code.componentOf (T.mark 0, 3) := by
  have hinv : ∀ x y, Relation.EqvGen (fun x y => y = T.code.edge x ∨ y = T.code.opp x) x y →
      (T.region x = none ↔ T.region y = none) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · rw [T.region_edge]
      · exact (T.region_opp_eq_none_iff x).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  constructor
  · intro h
    have h13 : ∀ p, T.code.componentOf (T.mark p, 1) = T.code.componentOf (T.mark p, 3) := fun p =>
      (T.code.componentOf_opp (T.mark p, 1)).symm
    have hn : ∀ n : ℕ, T.code.componentOf (T.mark (n : ZMod N), 3) =
        T.code.componentOf (T.mark 0, 3) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih =>
        rw [← ih, Nat.cast_succ, ← h13, ← T.edge_circle, T.code.componentOf_edge]
    obtain ⟨p, rfl | rfl⟩ := T.region_eq_none_iff.1 h
    · rw [h13, ← hn p.val, ZMod.natCast_zmod_val]
    · rw [← hn p.val, ZMod.natCast_zmod_val]
  · intro h
    refine (hinv _ _ (Quotient.exact (Sum.inl_injective h))).2 ?_
    rw [T.region_mark]
    decide

/-- **Erasing the circle keeps the value.** -/
theorem homflyValue_eq_of_erases (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (T : MarkedCode N)
    (X : Σ D : PD, D.Orientation)
    (he : T.code.ErasesCarrying T.markList X.1 T.ori.out X.2.out) :
    homflyValue a z δ X = homflyValue a z δ T.diagram := by
  classical
  induction hn : T.code.numCrossings using Nat.strong_induction_on generalizing T X with
  | _ n ih =>
  obtain ⟨h₀, hh₀⟩ := KauffmanDescent.exists_isStacking T.code
  let M := Finset.univ.sup h₀ + 1
  have hM : ∀ d, h₀ d < M := fun d => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ d))
  let onC : T.code.Dart → Prop := fun d =>
    T.code.componentOf d = T.code.componentOf (T.mark 0, 3)
  -- a stacking with the circle below everything
  obtain ⟨H, hHdef⟩ : ∃ H : T.code.Dart → ℕ, ∀ d, H d = if onC d then h₀ d else h₀ d + M :=
    ⟨_, fun _ => rfl⟩
  have honC : ∀ d d', T.code.componentOf d' = T.code.componentOf d → (onC d' ↔ onC d) :=
    fun d d' e => by simp only [onC, e]
  have hcases : ∀ d d', H d = H d' → h₀ d = h₀ d' := fun d d' e => by
    have := hM d
    have := hM d'
    simp only [hHdef] at e
    split_ifs at e <;> omega
  have hH : IsStacking T.code H := by
    refine ⟨fun d => ?_, fun d d' e => hh₀.injective d d' (hcases d d' e), fun d => ?_,
      fun d₁ d₂ d' h2 h' hlt => ?_⟩
    · have hc := honC d (T.code.opp d) (T.code.componentOf_opp d)
      simp only [hHdef, hh₀.opp, if_congr hc rfl rfl]
    · have he1 := honC d (T.code.edge d) (T.code.componentOf_edge d)
      have he2 := honC d (T.code.edge (T.code.opp d))
        ((T.code.componentOf_edge _).trans (T.code.componentOf_opp d))
      rcases hh₀.unimodal d with h | h | h
      · left
        simp only [hHdef, if_congr he1 rfl rfl]
        split_ifs <;> omega
      · right; left
        simp only [hHdef, if_congr he2 rfl rfl]
        split_ifs <;> omega
      · right; right
        intro d' hd'
        simp only [hHdef, if_congr (honC d d' hd') rfl rfl]
        have := h d' hd'
        split_ifs <;> omega
    · have := hM d₁
      have := hM d₂
      have := hM d'
      simp only [hHdef, if_congr (honC d₁ d₂ h2) rfl rfl] at hlt ⊢
      by_cases hC : onC d₁ <;> by_cases hC' : onC d'
      · exact absurd (hC'.trans hC.symm) h'
      all_goals simp only [hC, hC', if_true, if_false] at hlt ⊢
      · omega
      · omega
      · have := hh₀.separated d₁ d₂ d' h2 h' (by omega)
        omega
  have hmark : ∀ c, T.IsMarked c → T.code.oddOver c = target T.code H c := fun c ⟨p, hp⟩ => by
    subst hp
    show T.code.isOver (T.mark p, 1) = decide (H (T.mark p, 1) < H (T.mark p, 0))
    have h1 : onC (T.mark p, 1) :=
      (T.region_eq_none_iff_componentOf _).1 (by rw [T.region_mark]; decide)
    have h0 : ¬ onC (T.mark p, 0) := fun e => by
      have := (T.region_eq_none_iff_componentOf _).2 e
      rw [T.region_mark] at this
      revert this
      decide
    rw [T.circle_over, hHdef, hHdef, if_pos h1, if_neg h0]
    have := hM (T.mark p, 1)
    simp only [true_eq_decide_iff]
    omega
  clear hHdef hcases honC hM hh₀
  clear onC M
  clear h₀
  induction hk : (badSet T.code (target T.code H)).card using Nat.strong_induction_on
    generalizing T X with
  | _ k ih' =>
  obtain ⟨f, r, hvia, hdir⟩ := he
  have hY : T.code.IsPlanar := T.code.isPlanar
  have hX : X.1.IsPlanar := X.1.isPlanar
  by_cases hb : (badSet T.code (target T.code H)).Nonempty
  · obtain ⟨c, hc⟩ := hb
    have hcm : ¬ T.IsMarked c := fun hm => mem_badSet.1 hc (hmark c hm)
    obtain ⟨x, rfl⟩ := hvia.exists_eq_of_notMem (y := c) fun hm => hcm (T.mem_markList.1 hm)
    obtain ⟨hsign, hsw, hsm⟩ := erasesCarrying_switched_smoothed (Y := T.diagram) hvia hdir x
    have hlt : (badSet (switched T.diagram (f x)).1
        (target (switched T.diagram (f x)).1 H)).card < k := by
      refine hk ▸ Finset.card_lt_card ?_
      refine Finset.ssubset_iff_of_subset (fun c' hc' => ?_) |>.2 ⟨f x, hc, fun hc' => ?_⟩
      · by_cases e : c' = f x
        · exact e ▸ hc
        · refine mem_badSet.2 fun hh => (mem_badSet (D := (switched T.diagram (f x)).1)).1 hc' ?_
          have e1 : (switched T.diagram (f x)).1.oddOver c' = T.code.oddOver c' :=
            if_neg (show ¬ ((c', (1 : ZMod 4)).1 = f x) from e)
          exact e1.trans hh
      · refine (mem_badSet (D := (switched T.diagram (f x)).1)).1 hc' ?_
        have h1 : T.code.isOver (f x, 1) ≠ target T.code H (f x) :=
          (mem_badSet (D := T.code)).1 hc
        show (if f x = f x then !T.code.isOver (f x, 1) else T.code.isOver (f x, 1)) =
          target T.code H (f x)
        rw [if_pos rfl]
        cases hq : T.code.isOver (f x, 1) <;> cases ht : target T.code H (f x) <;> simp_all
    have hmarkS : ∀ c', T.IsMarked c' →
        (switched T.diagram (f x)).1.oddOver c' = target (switched T.diagram (f x)).1 H c' :=
      fun c' hc' => (if_neg fun (e : c' = f x) => hcm (e ▸ hc')).trans (hmark c' hc')
    have eSw : homflyValue a z δ (switched X x) =
        homflyValue a z δ (switched T.diagram (f x)) :=
      ih' _ hlt (T.switchAt (f x) hcm) (switched X x) hsw hn H (hH.switch (f x)) hmarkS rfl
    have hlt' : (T.smoothAt (f x) hcm).code.numCrossings < n := by
      have := numCrossings_smoothed_add_one T.diagram (f x)
      have e : T.diagram.1.numCrossings = T.code.numCrossings := rfl
      show (smoothed T.diagram (f x)).1.numCrossings < n
      omega
    have hmap : (T.smoothAt (f x) hcm).markList.map (skip (f x)) = T.markList :=
      List.map_ofFn.trans (congrArg List.ofFn (funext fun i =>
        PD.skip_unskip (f x) (T.mark _) fun e => hcm ⟨_, e⟩))
    have eSm : homflyValue a z δ (smoothed X x) =
        homflyValue a z δ (smoothed T.diagram (f x)) :=
      ih _ hlt' (T.smoothAt (f x) hcm) (smoothed X x) (hsm _ hmap) rfl
    have L := invariantUpTo (a := a) hδ (max X.1.numCrossings T.code.numCrossings)
    rw [L.skein X hX (le_max_left _ _) x, L.skein T.diagram hY (le_max_right _ _) (f x), eSw, eSm,
      hsign]
  · rw [Finset.not_nonempty_iff_eq_empty] at hb
    have hstdY : ∀ c, T.code.oddOver c = target T.code H c := fun c => by
      by_contra hne
      exact Finset.notMem_empty c (hb ▸ (mem_badSet (D := T.code)).2 hne)
    have hstdX : ∀ x, X.1.oddOver x = target X.1 (H ∘ relabelDart f r) x := fun x => by
      by_contra hne
      exact (mem_badSet (D := T.code)).1 ((KauffmanDescent.mem_badSet_of_erasesVia hvia hH x).1
        ((mem_badSet (D := X.1)).2 hne)) (hstdY _)
    rw [homflyValue_of_isStacking hδ X hX (hH.of_erasesVia T.nodup_markList hvia) hstdX,
      homflyValue_of_isStacking hδ T.diagram hY hH hstdY,
      ErasesCarrying.numComponents_eq T.nodup_markList ⟨f, r, hvia, hdir⟩]

/-! ### The arcs with the circle erased -/

/-- An arc that meets the circle from a dart away from it goes on at the opposite dart of the
mark. -/
theorem straightened_markList {d : T.code.Dart} (hd : ¬ T.IsMarked d.1)
    (hfar : T.IsMarked (T.code.edge d).1 →
      ¬ T.IsMarked (T.code.edge (T.code.opp (T.code.edge d))).1) :
    T.code.straightened T.markList d =
      if T.IsMarked (T.code.edge d).1 then T.code.edge (T.code.opp (T.code.edge d))
      else T.code.edge d := by
  have hn : ∀ {x : T.code.Dart}, ¬ T.IsMarked x.1 → x.1 ∉ T.markList :=
    fun h hm => h (T.mem_markList.1 hm)
  refine straightened_eq_of_exits T.nodup_markList (hn hd) ?_
  split_ifs with h
  · exact Exits.step (T.mem_markList.2 h) (Exits.done (hn (hfar h)))
  · exact Exits.done (hn h)

/-- The marks from the one with the number `j` on. -/
def markFrom (j : ℕ) : List T.code.Crossing :=
  (List.range' j (N - j)).map fun i : ℕ => T.mark (i : ZMod N)

/-- Exactly one strand closes up when the marks are erased: the circle. -/
theorem closedStrands_markList
    (hfar : ∀ p (i : ZMod 4), i = 0 ∨ i = 2 → ¬ T.IsMarked (T.code.edge (T.mark p, i)).1) :
    T.code.closedStrands T.markList = 1 := by
  have hlist : T.markList = T.markFrom 0 := by
    refine List.ext_getElem (by simp [markList, markFrom]) fun i h1 h2 => ?_
    simp [markList, markFrom]
  have hmem : ∀ {j : ℕ} {c : T.code.Crossing}, c ∈ T.markFrom j ↔
      ∃ i, j ≤ i ∧ i < N ∧ T.mark (i : ZMod N) = c := by
    intro j c
    simp only [markFrom, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, e⟩
      exact ⟨i, h1, by omega, e⟩
    · rintro ⟨i, h1, h2, e⟩
      exact ⟨i, ⟨h1, by omega⟩, e⟩
  have hcast : ∀ {i i' : ℕ}, i < N → i' < N → T.mark (i : ZMod N) = T.mark (i' : ZMod N) → i = i' :=
    fun hi hi' e => by
      have := congrArg ZMod.val (T.mark_injective e)
      rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hi'] at this
  have hN := NeZero.pos N
  -- from the mark `j` the circle leads around to the first mark
  have hexit : ∀ (m j : ℕ), j + m = N → ∀ j₀ ≤ j, 1 ≤ j₀ →
      T.code.Exits (T.markFrom j₀) (T.mark (j : ZMod N), 1) (T.mark 0, 1) := by
    intro m
    induction m with
    | zero =>
      intro j hj j₀ _ h0
      rw [show j = N by omega, ZMod.natCast_self]
      refine Exits.done fun hm => ?_
      obtain ⟨i, hi, hiN, e⟩ := hmem.1 hm
      have := hcast hiN hN (e.trans (congrArg T.mark Nat.cast_zero.symm))
      omega
    | succ m ih =>
      intro j hj j₀ hj₀ h0
      refine Exits.step (hmem.2 ⟨j, hj₀, by omega, rfl⟩) ?_
      rw [show T.code.opp (T.mark (j : ZMod N), 1) = (T.mark (j : ZMod N), 3) from rfl,
        T.edge_circle, ← Nat.cast_succ]
      exact ih (j + 1) (by omega) j₀ (by omega) h0
  have hcount : ∀ (m j : ℕ), j + m = N →
      T.code.closedStrands (T.markFrom j) = if j = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      rw [if_neg (by omega), markFrom, show N - j = 0 by omega]
      rfl
    | succ m ih =>
      intro j hj
      have hcons : T.markFrom j = T.mark (j : ZMod N) :: T.markFrom (j + 1) := by
        rw [markFrom, show N - j = (N - (j + 1)) + 1 by omega, List.range'_succ, List.map_cons]
        rfl
      have hnd : (T.markFrom (j + 1)).Nodup := by
        refine List.Nodup.map_on (fun i hi i' hi' e => ?_) List.nodup_range'
        rw [List.mem_range'_1] at hi hi'
        exact hcast (by omega) (by omega) e
      have hc : T.mark (j : ZMod N) ∉ T.markFrom (j + 1) := fun hm => by
        obtain ⟨i, hi, hiN, e⟩ := hmem.1 hm
        have := hcast hiN (by omega) e
        omega
      set c := T.mark (j : ZMod N) with hcdef
      set cs := T.markFrom (j + 1)
      have h2 := T.code.straightened_involutive cs
      have e0 : T.code.straightened cs (c, 0) = T.code.edge (c, 0) :=
        straightened_eq_of_exits hnd hc (Exits.done fun hm => by
          obtain ⟨i, -, -, e⟩ := hmem.1 hm
          exact hfar _ 0 (Or.inl rfl) ⟨_, e⟩)
      have e0' : ∀ i, T.code.straightened cs (c, 0) ≠ (c, i) := fun i e =>
        hfar _ 0 (Or.inl rfl) ⟨_, (congrArg Prod.fst (e0.symm.trans e)).symm⟩
      have e2 : T.code.straightened cs (c, 2) = T.code.edge (c, 2) :=
        straightened_eq_of_exits hnd hc (Exits.done fun hm => by
          obtain ⟨i, -, -, e⟩ := hmem.1 hm
          exact hfar _ 2 (Or.inr rfl) ⟨_, e⟩)
      have e2' : ∀ i, T.code.straightened cs (c, 2) ≠ (c, i) := fun i e =>
        hfar _ 2 (Or.inr rfl) ⟨_, (congrArg Prod.fst (e2.symm.trans e)).symm⟩
      have e3 : T.code.straightened cs (c, 3) = (T.mark 0, 1) := by
        refine straightened_eq_of_exits hnd hc ?_
        rw [T.edge_circle, ← Nat.cast_succ]
        exact hexit m (j + 1) (by omega) (j + 1) le_rfl (by omega)
      have hd : detach (T.code.straightened cs) (c, 0) (c, 2) (c, 1) =
          T.code.straightened cs (c, 1) := by
        refine detach_apply_of_ne_of_ne h2 (dart_ne_of_snd_ne (by decide))
          (dart_ne_of_snd_ne (by decide)) (fun e => e0' 1 ?_) (fun e => e2' 1 ?_)
        · rw [← e, h2]
        · rw [← e, h2]
      rw [hcons]
      show T.code.closedStrands cs + (if T.code.straightened cs (c, 0) = (c, 2) then 1 else 0) +
        (if detach (T.code.straightened cs) (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0) = _
      rw [ih (j + 1) (by omega), if_neg (by omega : ¬ j + 1 = 0), if_neg (e0' 2), hd, zero_add,
        zero_add]
      refine if_congr ?_ rfl rfl
      constructor
      · intro e
        have e' := congrArg (T.code.straightened cs) e
        rw [h2, e3] at e'
        have := congrArg Prod.fst e'
        exact hcast (by omega) hN ((hcdef ▸ this).trans (congrArg T.mark Nat.cast_zero.symm))
      · rintro rfl
        rw [← h2 (c, 3), e3, hcdef, Nat.cast_zero]
  rw [hlist, hcount N 0 (Nat.zero_add N), if_pos rfl]

end MarkedCode

end Mutation

end LinkPoly
