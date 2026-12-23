/-
Unions of faces of the twisted code spread over the finger.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Levels

/-!
# Collapsing the finger

Collapsing the finger onto the copy sends each corner of the fingered code to one of the twisted
code.  Let the face of the corner `2` at the extra point be marked too.  A union of faces of the
twisted code pulls back to a union of faces of the fingered one; one whose three rows beside each
circle agree is such a pullback.

## Main definitions

* `FloerTheory.BorderedUniqueness.markTwo`: the site with the face of the corner `2` marked.
* `FloerTheory.BorderedUniqueness.collapse`, `spread`: the collapse and the pullback of a set.

## Main results

* `FloerTheory.BorderedUniqueness.isFaceUnion_spread`: pullbacks are unions of faces.
* `FloerTheory.BorderedUniqueness.exists_eq_spread`: the converse.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-- The crossings of the loop of the vertical axis, with the face of the corner `2` at the extra
point marked as well. -/
def markTwo : TwistSite p₀ edge low (P ∪ faceOf edge (p₀, 2)) n :=
  { s with
    faceNext_mem_iff := fun d => by
      rw [Finset.mem_union, Finset.mem_union, s.faceNext_mem_iff,
        GeometricTwist.faceNext_mem_faceOf s.edge_edge]
    zero_mem := Finset.mem_union_left _ s.zero_mem }

include s in
theorem two_mem_markTwo : (p₀, 2) ∈ P ∪ faceOf edge (p₀, 2) :=
  Finset.mem_union_right _ ((mem_faceOf_comm s.edge_edge).1
    (GeometricTwist.self_mem_faceOf s.edge_edge _))

/-- The corners of the twisted code in the faces marked then. -/
def twistMarkTwo : Finset (Fin (m + n) × ZMod 4) :=
  (markTwo s).twistBase

theorem faceNext_mem_twistMarkTwo (d : Fin (m + n) × ZMod 4) :
    faceNext s.twistEdge d ∈ twistMarkTwo s ↔ d ∈ twistMarkTwo s :=
  (markTwo s).faceNext_mem_twistBase d

theorem mem_twistMarkTwo_of_inl {d : Fin (m + n) × ZMod 4} {e : Fin m × ZMod 4}
    (h : s.kind d = Sum.inl e) :
    d ∈ twistMarkTwo s ↔ e ∈ P ∨ e ∈ faceOf edge (p₀, 2) :=
  ((markTwo s).mem_twistSet_of_kind_eq_inl (S := P ∪ faceOf edge (p₀, 2)) (K := ∅) h).trans
    Finset.mem_union

theorem mem_twistMarkTwo_of_inr {d : Fin (m + n) × ZMod 4} {k : ℕ}
    (h : s.kind d = Sum.inr k) : d ∈ twistMarkTwo s ↔ n ≤ k := by
  rw [twistMarkTwo, TwistSite.twistBase, (markTwo s).mem_twistSet_of_kind_eq_inr h]
  by_cases hk : k < n
  · simp [hk]
  · simp [hk, two_mem_markTwo s, not_lt.1 hk]

/-- The crossing collapsed: a side of the finger goes to the copy, the two corners on either side
of a circle to the one of the copy outside it. -/
def collapse (d : Fin (m + n + (R + R)) × ZMod 4) : Fin (m + n) × ZMod 4 :=
  Fin.addCases (fun q => (q, d.2))
    (fun i => Fin.addCases
      (fun i => (s.copy (i.val + 1),
        if d.2 = s.dir (i.val + 1) ∨ d.2 = s.dir (i.val + 1) + 3 then s.dir (i.val + 1)
        else s.dir (i.val + 1) + 1))
      (fun i => (s.copy (i.val + 1),
        if d.2 = s.dir (i.val + 1) ∨ d.2 = s.dir (i.val + 1) + 3 then s.dir (i.val + 1)
        else s.dir (i.val + 1) + 1))
      i)
    d.1

/-- The pullback of a set of corners of the twisted code. -/
def spread (T : Finset (Fin (m + n) × ZMod 4)) : Finset (Fin (m + n + (R + R)) × ZMod 4) :=
  Finset.univ.filter fun d => collapse s R d ∈ T

theorem mem_spread {T : Finset (Fin (m + n) × ZMod 4)} {d : Fin (m + n + (R + R)) × ZMod 4} :
    d ∈ spread s R T ↔ collapse s R d ∈ T := by
  simp [spread]

@[simp] theorem collapse_kept (q : Fin (m + n)) (j : ZMod 4) :
    collapse s R (kept R q, j) = (q, j) := by
  simp [collapse, kept]

theorem collapse_side {side : ℕ → Fin (m + n + (R + R))} (hs : side = far s R ∨ side = near s R)
    {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (j : ZMod 4) :
    collapse s R (side k, j) =
      (s.copy k, if j = s.dir k ∨ j = s.dir k + 3 then s.dir k else s.dir k + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rcases hs with rfl | rfl
  · rw [collapse, far_of_pos s R h h']
    simp only [Fin.addCases_right, Fin.addCases_left, Nat.add_sub_cancel]
  · rw [collapse, near_of_pos s R h h']
    simp only [Fin.addCases_right, Nat.add_sub_cancel]

/-- The four corners at a crossing of the finger. -/
theorem collapse_corners {side : ℕ → Fin (m + n + (R + R))}
    (hs : side = far s R ∨ side = near s R) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    collapse s R (side k, s.dir k) = (s.copy k, s.dir k) ∧
      collapse s R (side k, s.dir k + 1) = (s.copy k, s.dir k + 1) ∧
      collapse s R (side k, s.dir k + 2) = (s.copy k, s.dir k + 1) ∧
      collapse s R (side k, s.dir k + 3) = (s.copy k, s.dir k) := by
  have key : ∀ a : ZMod 4, (a + 1 ≠ a ∧ a + 1 ≠ a + 3) ∧ (a + 2 ≠ a ∧ a + 2 ≠ a + 3) := by decide
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := key (s.dir k)
  simp [collapse_side s R hs h h', k1, k2, k3, k4]

theorem collapse_outerCorner (d : Fin (m + n) × ZMod 4) :
    collapse s R (outerCorner s R d) = d := by
  unfold outerCorner
  split_ifs with h
  · obtain ⟨h1, h', hj⟩ := h
    have hc := collapse_corners s R (.inl rfl) h1 h'
    rcases hj with hj | hj <;> rw [hj]
    exacts [hc.1.trans (Prod.ext (copy_place s h1).2 hj.symm),
      hc.2.1.trans (Prod.ext (copy_place s h1).2 hj.symm)]
  · exact collapse_kept s R _ _

theorem collapse_fingerEnd (d : Fin (m + n) × ZMod 4) :
    collapse s R (fingerEnd s R d) = d := by
  unfold fingerEnd
  split_ifs with h
  · obtain ⟨h1, h', hj⟩ := h
    rw [hj]
    exact (collapse_corners s R (.inl rfl) h1 h').2.1.trans (Prod.ext (copy_place s h1).2 hj.symm)
  · exact collapse_kept s R _ _

theorem collapse_fingerEnd_sub (d : Fin (m + n) × ZMod 4) :
    collapse s R ((fingerEnd s R d).1, (fingerEnd s R d).2 - 1) = (d.1, d.2 - 1) := by
  unfold fingerEnd
  split_ifs with h
  · obtain ⟨h1, h', hj⟩ := h
    rw [hj, add_sub_cancel_right]
    exact (collapse_corners s R (.inl rfl) h1 h').1.trans
      (Prod.ext (copy_place s h1).2 (by simp))
  · exact collapse_kept s R _ _

/-! ### The marked corners -/

theorem old_mem_twistMarkTwo (hR : R ≤ n) (h : 1 ≤ R) :
    (old n p₀, 0) ∈ twistMarkTwo s ∧ (old n (s.pt n), s.dir n) ∈ twistMarkTwo s ∧
      (old n p₀, 3) ∈ twistMarkTwo s ∧ (s.copy 1, s.dir 1 + 1) ∈ twistMarkTwo s ∧
      (old n (s.pt n), s.dir n - 1) ∈ twistMarkTwo s := by
  have hn : 1 ≤ n := h.trans hR
  refine ⟨?_, (mem_twistMarkTwo_of_inr s (s.kind_dir le_rfl)).2 le_rfl,
    (mem_twistMarkTwo_of_inr s s.kind_three).2 le_rfl, ?_, ?_⟩
  · refine (mem_twistMarkTwo_of_inl s (e := (p₀, 0)) ?_).2 (.inl s.zero_mem)
    rw [s.kind_old, s.pos_self, if_neg, if_neg, if_neg (by omega), if_neg (by omega)]
    all_goals simp [show (0 : ZMod 4) ≠ 3 by decide, show (0 : ZMod 4) ≠ 2 by decide]
  · have := s.faceNext_fwd hn
    rw [s.copy_zero, s.fwd_zero] at this
    rw [← this, faceNext_mem_twistMarkTwo]
    exact (mem_twistMarkTwo_of_inr s s.kind_three).2 le_rfl
  · have key : ∀ a : ZMod 4, a - 1 ≠ a ∧ a - 1 ≠ a + 1 := by decide
    refine (mem_twistMarkTwo_of_inl s (e := (s.pt n, s.dir n - 1)) ?_).2 (.inl ?_)
    · rw [s.kind_old, if_neg (s.pt_ne_extra hn le_rfl _ _),
        if_neg (s.pt_ne_extra hn le_rfl _ _), s.pos_pt hn le_rfl, if_neg fun e => (key _).1 e.2,
        if_neg fun e => (key _).2 e.2]
    · have he : edge (p₀, 0) = (s.pt n, s.dir n) := by
        rw [← s.edge_edge (s.pt n, s.dir n), s.edge_pt n le_rfl, s.pt_succ_last, s.dir_succ_last]
        rfl
      have := (s.faceNext_mem_iff (p₀, 0)).2 s.zero_mem
      rwa [faceNext, he] at this

theorem collapse_mem_of_marked (hR : R ≤ n) {d : Fin (m + n + (R + R)) × ZMod 4}
    (hd : d ∈ fingerMarked s R) : collapse s R d ∈ twistMarkTwo s := by
  obtain ⟨e, he, hs⟩ := (mem_fingerMarked s R).1 hd
  obtain ⟨q, j⟩ := d
  rcases eq_kept_or_finger s R q with ⟨q, rfl⟩ | ⟨k, h, h', rfl | rfl⟩
  · rw [collapse_kept]
    rw [fingerSource_kept] at hs
    split_ifs at hs with h1 h2
    rcases hk : s.kind (q, j) with e' | k
    · rw [hk, Sum.elim_inl] at hs
      obtain rfl : e' = e := Option.some.inj hs
      exact (mem_twistMarkTwo_of_inl s hk).2 (.inl he)
    · rw [hk, Sum.elim_inr] at hs
      split_ifs at hs with hkn
      exact (mem_twistMarkTwo_of_inr s hk).2 (not_lt.1 hkn)
  · rw [fingerSource_far s R h h'] at hs
    obtain ⟨c0, c1, c2, -⟩ := collapse_corners s R (.inl rfl) h h'
    split_ifs at hs with hj hj'
    · obtain rfl : (s.pt k, j) = e := Option.some.inj hs
      have key : ∀ a : ZMod 4, (a ≠ a + 2 ∧ a ≠ a + 3) ∧ (a + 1 ≠ a + 2 ∧ a + 1 ≠ a + 3) := by
        decide
      rcases hj with rfl | rfl
      · rw [c0]
        refine (mem_twistMarkTwo_of_inl s ?_).2 (.inl he)
        rw [s.kind_copy h (h'.trans hR), if_neg (key _).1.1, if_neg (key _).1.2]
      · rw [c1]
        refine (mem_twistMarkTwo_of_inl s ?_).2 (.inl he)
        rw [s.kind_copy h (h'.trans hR), if_neg (key _).2.1, if_neg (key _).2.2]
    · obtain ⟨rfl, rfl⟩ := hj'
      rw [c2]
      exact (old_mem_twistMarkTwo s R hR h').2.2.2.1
  · rw [fingerSource_near s R h h'] at hs
    obtain ⟨-, c1, -, c3⟩ := collapse_corners s R (.inr rfl) h h'
    split_ifs at hs with hj hj'
    · obtain ⟨rfl, rfl⟩ := hj
      rw [c1]
      exact (old_mem_twistMarkTwo s R hR h').2.2.2.1
    · obtain ⟨rfl, rfl⟩ := hj'
      obtain rfl : (s.pt k, s.dir k) = e := Option.some.inj hs
      rw [c3]
      refine (mem_twistMarkTwo_of_inl s ?_).2 (.inl he)
      rw [s.kind_copy h (h'.trans hR), if_neg (TwistSite.self_ne_add _ (by decide)),
        if_neg (TwistSite.self_ne_add _ (by decide))]

/-! ### Steps -/

/-- Two corners of the twisted code are equal, neighbours on a face or both marked. -/
def IsNextTo (a b : Fin (m + n) × ZMod 4) : Prop :=
  a = b ∨ b = faceNext s.twistEdge a ∨ a = faceNext s.twistEdge b ∨
    a ∈ twistMarkTwo s ∧ b ∈ twistMarkTwo s

theorem faceNext_twist_fwd {k : ℕ} (h : 1 ≤ k) (h' : k < n) :
    faceNext s.twistEdge (s.copy k, s.dir k) = (s.copy (k + 1), s.dir (k + 1) + 1) := by
  rw [← s.fwd_of_pos h, s.faceNext_fwd h']

/-- **The collapse of the next corner** is next to the collapse, or both are marked. -/
theorem isNextTo_collapse (hR : R ≤ n) (d : Fin (m + n + (R + R)) × ZMod 4) :
    IsNextTo s (collapse s R d) (collapse s R (faceNext (fingerEdge s R) d)) := by
  rcases finger_end_cases s R hR d with ⟨e, he, rfl⟩ |
    ⟨k, h, h', rfl | rfl | rfl | rfl⟩ | ⟨k, h, hd⟩ | ⟨h, rfl | rfl⟩
  · refine .inr (.inl ?_)
    rw [faceNext, fingerEdge_fingerEnd s R hR he, collapse_fingerEnd, collapse_fingerEnd_sub]
    rfl
  · rw [faceNext_crossed s R hR h h', collapse_kept]
    exact .inl (collapse_corners s R (.inr rfl) h h').2.2.1.symm
  · rw [faceNext_near_three s R h h', besideCopy, collapse_kept, s.fwd_of_pos h]
    exact .inl (collapse_corners s R (.inr rfl) h h').2.2.2
  · rw [faceNext_near_one s R h h']
    exact .inl ((collapse_corners s R (.inr rfl) h h').2.1.trans
      (collapse_corners s R (.inl rfl) h h').2.2.1.symm)
  · rw [faceNext_far_three s R h h', inFinger, nearEnd_of_pos s h]
    exact .inl ((collapse_corners s R (.inl rfl) h h').2.2.2.trans
      (collapse_corners s R (.inr rfl) h h').1.symm)
  · have hk1 : 1 ≤ k + 1 := by omega
    obtain ⟨-, fm, fa, -⟩ := collapse_corners s R (.inl rfl) hk1 h
    obtain ⟨-, nm, na, -⟩ := collapse_corners s R (.inr rfl) hk1 h
    obtain ⟨m0, mn, m3, m1, mm⟩ := old_mem_twistMarkTwo s R hR (by omega)
    have e3 : ∀ a : ZMod 4, a - 1 = a + 3 := by decide
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases hd with rfl | rfl | rfl | rfl
      · rw [← beyondFinger, faceNext_beyondFinger s R h, beyondFinger, fm, far_zero, farEnd_zero,
          collapse_kept]
        exact .inr (.inr (.inr ⟨mn, m1⟩))
      · rw [faceNext_far_two s R h, fa, far_zero, farEnd_zero, collapse_kept]
        exact .inr (.inr (.inr ⟨m1, mm⟩))
      · rw [← inFinger, faceNext_inFinger s R hR h, inFinger, nm, near_zero, nearEnd_zero,
          collapse_kept]
        exact .inr (.inr (.inr ⟨m0, m1⟩))
      · rw [faceNext_near_two s R h, na, near_zero, nearEnd_zero, collapse_kept]
        exact .inr (.inr (.inr ⟨m1, m3⟩))
    obtain ⟨f0, -, -, f3⟩ := collapse_corners s R (.inl rfl) hk h.le
    obtain ⟨n0, -, -, n3⟩ := collapse_corners s R (.inr rfl) hk h.le
    have hstep := faceNext_twist_fwd s hk (h.trans_le hR)
    rcases hd with rfl | rfl | rfl | rfl
    · rw [← beyondFinger, faceNext_beyondFinger s R h, beyondFinger, fm, farEnd_of_pos s hk, f0]
      exact .inr (.inl hstep.symm)
    · rw [faceNext_far_two s R h, fa, farEnd_of_pos s hk, e3, f3]
      exact .inr (.inr (.inl hstep.symm))
    · rw [← inFinger, faceNext_inFinger s R hR h, inFinger, nm, nearEnd_of_pos s hk, n0]
      exact .inr (.inl hstep.symm)
    · rw [faceNext_near_two s R h, na, nearEnd_of_pos s hk, e3, n3]
      exact .inr (.inr (.inl hstep.symm))
  · rw [← beyondFinger, faceNext_beyondTip s R h, beyondFinger, farEnd_of_pos s h]
    exact .inl ((collapse_corners s R (.inl rfl) h le_rfl).1.trans
      (collapse_corners s R (.inr rfl) h le_rfl).2.2.2.symm)
  · rw [← inFinger, faceNext_tip s R h, inFinger, nearEnd_of_pos s h]
    exact .inl ((collapse_corners s R (.inr rfl) h le_rfl).1.trans
      (collapse_corners s R (.inl rfl) h le_rfl).2.2.2.symm)

/-- **A pullback is a union of faces.** -/
theorem isFaceUnion_spread (hR : R ≤ n) {T : Finset (Fin (m + n) × ZMod 4)}
    (hT : IsFaceUnion s.twistEdge (twistMarkTwo s) T) :
    IsFaceUnion (fingerEdge s R) (fingerMarked s R) (spread s R T) := by
  refine ⟨fun d => ?_, fun d hd hm => hT.2 _ ((mem_spread s R).1 hd)
    (collapse_mem_of_marked s R hR hm)⟩
  rw [mem_spread, mem_spread]
  rcases isNextTo_collapse s R hR d with h | h | h | ⟨h, h'⟩
  · rw [h]
  · rw [h, hT.1]
  · rw [h, hT.1]
  · exact iff_of_false (fun hb => hT.2 _ hb h') fun ha => hT.2 _ ha h

/-! ### The converse -/

theorem kind_inl_ne {d : Fin (m + n) × ZMod 4} {e : Fin m × ZMod 4}
    (he : s.kind d = Sum.inl e) (hd : s.cornerImage e = d) : e ≠ (p₀, 2) ∧ e ≠ (p₀, 3) := by
  constructor <;> rintro rfl <;> subst hd
  · rw [s.cornerImage_two, s.kind_three] at he
    exact Sum.inr_ne_inl he
  · rw [s.cornerImage_three] at he
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [s.copy_zero, s.fwd_zero, s.kind_three] at he
      exact Sum.inr_ne_inl he
    · rw [s.fwd_of_pos hn, s.kind_copy hn le_rfl, if_neg (TwistSite.self_ne_add _ (by decide)),
        if_neg (TwistSite.self_ne_add _ (by decide))] at he
      exact s.pt_ne hn le_rfl (Prod.ext_iff.1 (Sum.inl_injective he)).1

variable {S : Finset (Fin (m + n + (R + R)) × ZMod 4)}

/-- The three rows beside each circle agree. -/
def RowsAgree (S : Finset (Fin (m + n + (R + R)) × ZMod 4)) : Prop :=
  ∀ k ≤ R, (inFinger s R k ∈ S ↔ besideCopy s R k ∈ S) ∧
    (beyondFinger s R k ∈ S ↔ besideCopy s R k ∈ S)

/-- A corner is in a union with agreeing rows as soon as the kept corner over it is. -/
theorem mem_iff_kept (hR : R ≤ n) (hc : ∀ d, faceNext (fingerEdge s R) d ∈ S ↔ d ∈ S)
    (hrows : RowsAgree s R S) (d : Fin (m + n + (R + R)) × ZMod 4) :
    d ∈ S ↔ (kept R (collapse s R d).1, (collapse s R d).2) ∈ S := by
  obtain ⟨q, j⟩ := d
  rcases eq_kept_or_finger s R q with ⟨q, rfl⟩ | ⟨k, h, h', hq⟩
  · simp
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hL : (kept R (s.copy (i + 1)), s.dir (i + 1)) ∈ S ↔ besideCopy s R (i + 1) ∈ S := by
    rw [besideCopy, s.fwd_of_pos h]
  obtain ⟨hr, hr'⟩ := hrows (i + 1) h'
  obtain ⟨hs, hs'⟩ := hrows i (by omega)
  obtain ⟨b1, b2⟩ := besideCopy_mem_iff s R hR hc (k := i) h'
  obtain ⟨i1, i2⟩ := inFinger_mem_iff s R hR hc (k := i) h'
  obtain ⟨t1, t2⟩ := three_mem_iff s R hc h h'
  have hy := beyondFinger_mem_iff s R hc (k := i) h'
  have hin : (near s R (i + 1), s.dir (i + 1)) ∈ S ↔ inFinger s R (i + 1) ∈ S := by
    rw [inFinger, nearEnd_of_pos s h]
  have hbe : (far s R (i + 1), s.dir (i + 1)) ∈ S ↔ beyondFinger s R (i + 1) ∈ S := by
    rw [beyondFinger, farEnd_of_pos s h]
  rcases hq with rfl | rfl
  · obtain ⟨c0, c1, c2, c3⟩ := collapse_corners s R (.inl rfl) h h'
    rcases TwistSite.eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · rw [c0]; exact hbe.trans (hr'.trans hL.symm)
    · rw [c1]; exact hy.trans (hs'.trans b1.symm)
    · rw [c2]; exact i2.trans (hs.trans b1.symm)
    · rw [c3]; exact t2.trans (hr.trans hL.symm)
  · obtain ⟨c0, c1, c2, c3⟩ := collapse_corners s R (.inr rfl) h h'
    rcases TwistSite.eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · rw [c0]; exact hin.trans (hr.trans hL.symm)
    · rw [c1]; exact i1.trans (hs.trans b1.symm)
    · rw [c2]; exact b2.trans b1.symm
    · rw [c3]; exact t1.trans hL.symm

/-- **A union with agreeing rows, without the corner `3` at the extra point, is a pullback.** -/
theorem exists_eq_spread (hR : R ≤ n)
    (hS : IsFaceUnion (fingerEdge s R) (fingerMarked s R) S) (hrows : RowsAgree s R S)
    (h3 : (kept R (old n p₀), 3) ∉ S) :
    ∃ T, IsFaceUnion s.twistEdge (twistMarkTwo s) T ∧ spread s R T = S := by
  classical
  set T : Finset (Fin (m + n) × ZMod 4) := Finset.univ.filter fun d => (kept R d.1, d.2) ∈ S
  have hmem : ∀ d, d ∈ T ↔ (kept R d.1, d.2) ∈ S := fun d => by simp [T]
  have hsp : ∀ d, d ∈ S ↔ collapse s R d ∈ T := fun d =>
    (mem_iff_kept s R hR hS.1 hrows d).trans (hmem _).symm
  have hb : ∀ {d}, d ∈ fingerMarked s R → d ∉ S := fun hd h => hS.2 _ h hd
  have hL0 : besideCopy s R 0 ∉ S := besideCopy_zero s R ▸ h3
  have hM0 : beyondFinger s R 0 ∉ S := fun h => hL0 ((hrows 0 (Nat.zero_le R)).2.1 h)
  rw [beyondFinger, far_zero, farEnd_zero] at hM0
  have hclosed : ∀ d, faceNext s.twistEdge d ∈ T ↔ d ∈ T := by
    intro d
    by_cases hd : IsRoot s R d
    · obtain ⟨hd, hR1⟩ := hd
      have hn : 1 ≤ n := hR1.trans hR
      have e : s.twistEdge (old n p₀, 0) = (old n (s.pt n), s.dir n) := by
        rw [← twistEdge_last s, s.twistEdge_twistEdge]
      rcases hd with rfl | rfl
      · refine iff_of_false ?_ fun h => hM0 ((hmem _).1 h)
        rw [faceNext, twistEdge_last s, hmem]
        exact h3
      · refine iff_of_false ?_ fun h => hb (inFinger_zero_mem s R) (by
          rw [inFinger, near_zero, nearEnd_zero]; exact (hmem _).1 h)
        rw [faceNext, e, hmem]
        refine hb ((mem_fingerMarked s R).2 ⟨(s.pt n, s.dir n - 1), ?_, ?_⟩)
        · have he : edge (p₀, 0) = (s.pt n, s.dir n) := by
            rw [← s.edge_edge (s.pt n, s.dir n), s.edge_pt n le_rfl, s.pt_succ_last,
              s.dir_succ_last]
            rfl
          have := (s.faceNext_mem_iff (p₀, 0)).2 s.zero_mem
          rwa [faceNext, he] at this
        · have key : ∀ a : ZMod 4, a - 1 ≠ a ∧ a - 1 ≠ a + 1 := by decide
          rw [fingerSource_kept, if_neg fun e => s.pt_ne hn le_rfl (old_inj.1 (Prod.ext_iff.1 e.1).1),
            place_old, if_neg (by omega), s.kind_old, if_neg (s.pt_ne_extra hn le_rfl _ _),
            if_neg (s.pt_ne_extra hn le_rfl _ _), s.pos_pt hn le_rfl,
            if_neg fun e => (key _).1 e.2, if_neg fun e => (key _).2 e.2]
          rfl
    · have h1 := hS.1 (fingerEnd s R d)
      rw [hsp, hsp, collapse_fingerEnd, faceNext, fingerEdge_fingerEnd s R hR hd,
        collapse_fingerEnd_sub] at h1
      exact h1
  refine ⟨T, ⟨hclosed, fun d hd hm => ?_⟩, ?_⟩
  · rcases s.kind_cases d with ⟨e, he, hde⟩ | ⟨k, hk, he, hd'⟩
    · obtain ⟨h2, h3'⟩ := kind_inl_ne s he hde
      rcases (mem_twistMarkTwo_of_inl s he).1 hm with hP | hP
      · refine hb (fingerCorner_mem_marked s R h2 h3' hP) ((hsp _).2 ?_)
        rw [fingerCorner, collapse_outerCorner, hde]
        exact hd
      · refine h3 ((hmem (old n p₀, 3)).1 ?_)
        have hr : ∀ x, faceNext edge x ∈ s.restrictSet T ↔ x ∈ s.restrictSet T :=
          s.faceNext_mem_restrictSet hclosed
        have hem : e ∈ s.restrictSet T := by simp [TwistSite.restrictSet, hde, hd]
        have := GeometricTwist.faceOf_subset s.edge_edge hr hem
          ((mem_faceOf_comm s.edge_edge).1 hP)
        simpa [TwistSite.restrictSet, s.cornerImage_two] using this
    · obtain rfl : k = n := le_antisymm hk ((mem_twistMarkTwo_of_inr s he).1 hm)
      obtain ⟨l1, l2⟩ := s.last_mem_iff hclosed
      rcases hd' with rfl | rfl | ⟨h, -⟩ | rfl
      · exact h3 ((hmem _).1 (l1.1 hd))
      · rw [s.pt_succ_last, s.dir_succ_last] at hd
        exact h3 ((hmem _).1 hd)
      · exact lt_irrefl _ h
      · exact h3 ((hmem _).1 (l2.1 hd))
  · ext d
    rw [mem_spread, hsp]

end FloerTheory.BorderedUniqueness
