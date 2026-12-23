/-
Potentials of a weight on the curves, one vertex at a time.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.HexagonSum
import Mathlib.Tactic.Abel

/-!
# Potentials on the gaps at one vertex

A weight `s` on the points of the curves, odd along chords and across joins, gives each point a
jump, `s` in the top sheet and `-s` in the bottom one. A local potential is a function on gaps
with these jumps that agrees at adjacent gaps at one vertex. It exists exactly when the chain of
`s` on the graph is zero, and it is unique up to a constant at each vertex.

## Main results

* `LatticeConjectures.gapBefore`, `LatticeConjectures.gapAfter`: the gaps beside a point.
* `LatticeConjectures.joinGap_gapBefore`, `LatticeConjectures.joinGap_gapAfter`: the gaps across
  them.
* `LatticeConjectures.IsLocalPotential`: local potentials of a jump.
* `LatticeConjectures.IsLocalPotential.chord`: a local potential respects chords.
* `LatticeConjectures.IsLocalPotential.sum_mid_eq`: then the chain of the jump is zero.
* `LatticeConjectures.exists_isLocalPotential`: local potentials exist for zero chains.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {G : Type*} [AddCommGroup G]

/-- The gap before a point of a side. -/
def gapBefore (x : Γ.SidePoint L.mid L.corner) : L.Gap :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.castSucc⟩

/-- The gap after a point of a side. -/
def gapAfter (x : Γ.SidePoint L.mid L.corner) : L.Gap :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.succ⟩

/-- Gaps of one side with one number are equal. -/
theorem gap_ext {d d' : D} {c t : Bool} {i : Fin (Γ.sidePoints L.mid L.corner d c t + 1)}
    {i' : Fin (Γ.sidePoints L.mid L.corner d' c t + 1)} (hd : d = d') (hi : (i : ℕ) = i') :
    (⟨d, c, t, i⟩ : L.Gap) = ⟨d', c, t, i'⟩ := by
  subst hd
  rw [Fin.ext hi]

/-- Across the gaps before a point of a middle and of a corner. -/
theorem joinGap_gapBefore : ∀ x : Γ.SidePoint L.mid L.corner,
    L.joinGap (gapBefore L x) =
      if x.2.1 then gapBefore L (joinPoint x) else gapAfter L (joinPoint x)
  | ⟨_, true, _, _⟩ => rfl
  | ⟨d, false, t, i⟩ => by
    change L.joinGap ⟨d, false, t, _⟩ = _
    rw [if_neg Bool.false_ne_true]
    refine gap_ext L rfl ?_
    dsimp only [joinPoint]
    have h := congrArg (fun e => L.mid e t) (Γ.edge_flip_apply d)
    have := i.isLt
    simp only [Fin.val_rev, Fin.val_cast, Fin.val_succ, Fin.val_castSucc, sidePoints,
      cond_false] at this h ⊢
    omega

/-- Across the gaps after a point of a middle and of a corner. -/
theorem joinGap_gapAfter : ∀ x : Γ.SidePoint L.mid L.corner,
    L.joinGap (gapAfter L x) =
      if x.2.1 then gapAfter L (joinPoint x) else gapBefore L (joinPoint x)
  | ⟨_, true, _, _⟩ => rfl
  | ⟨d, false, t, i⟩ => by
    change L.joinGap ⟨d, false, t, _⟩ = _
    rw [if_neg Bool.false_ne_true]
    refine gap_ext L rfl ?_
    dsimp only [joinPoint]
    have h := congrArg (fun e => L.mid e t) (Γ.edge_flip_apply d)
    have := i.isLt
    simp only [Fin.val_rev, Fin.val_cast, Fin.val_succ, Fin.val_castSucc, sidePoints,
      cond_false] at this h ⊢
    omega

/-- Across the first gap of a middle lies the last one of the other end. -/
theorem joinGap_mid_zero (d : D) (t : Bool) :
    L.joinGap ⟨d, false, t, 0⟩ = ⟨Γ.flip d, false, t, Fin.last _⟩ := by
  refine gap_ext L rfl ?_
  have h := congrArg (fun e => L.mid e t) (Γ.edge_flip_apply d)
  simp only [Fin.rev_zero, Fin.val_cast, Fin.val_last, cond_false] at h ⊢
  omega

/-- A function on gaps that jumps by `q` at every point and agrees at the adjacent gaps at one
vertex round the ends of the sides and across the start of each corner. -/
structure IsLocalPotential (q : Γ.SidePoint L.mid L.corner → G) (f : L.Gap → G) : Prop where
  /-- The jump at a point. -/
  jump : ∀ x, f (gapAfter L x) = f (gapBefore L x) + q x
  /-- Round the end of the middle of an edge. -/
  turn_mid : ∀ d top, f ⟨d, false, top, Fin.last _⟩ = f ⟨d, true, top, 0⟩
  /-- Round the end of a corner. -/
  turn_corner : ∀ d top, f ⟨d, true, top, Fin.last _⟩ = f ⟨Γ.rot d, false, top, 0⟩
  /-- Across the start of a corner. -/
  across : ∀ d, f ⟨d, true, false, 0⟩ = f ⟨d, true, true, 0⟩

/-- The sum of the jumps at the first `n` points of a side. -/
def sideSum (q : Γ.SidePoint L.mid L.corner → G) (d : D) (c top : Bool) (n : ℕ) : G :=
  ∑ j : Fin (Γ.sidePoints L.mid L.corner d c top), if (j : ℕ) < n then q ⟨d, c, top, j⟩ else 0

variable {L}

/-- No points give the sum zero. -/
theorem sideSum_zero (q : Γ.SidePoint L.mid L.corner → G) (d : D) (c top : Bool) :
    sideSum L q d c top 0 = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg j.1.not_lt_zero

/-- One more point adds its jump. -/
theorem sideSum_succ (q : Γ.SidePoint L.mid L.corner → G) (d : D) (c top : Bool)
    (i : Fin (Γ.sidePoints L.mid L.corner d c top)) :
    sideSum L q d c top (i + 1) = sideSum L q d c top i + q ⟨d, c, top, i⟩ := by
  rw [sideSum, sideSum, ← Finset.sum_ite_eq' Finset.univ i (fun j => q ⟨d, c, top, j⟩) |>.trans
    (if_pos (Finset.mem_univ i)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (j : ℕ) i with hj | hj | hj
  · simp [hj, Fin.ext_iff, hj.ne, Nat.lt_succ_of_lt hj]
  · simp [Fin.ext hj]
  · simp [Fin.ext_iff, hj.ne', hj.not_gt, Nat.not_lt.2 (Nat.succ_le_of_lt hj)]

/-- All points give the sum over the side. -/
theorem sideSum_all (q : Γ.SidePoint L.mid L.corner → G) (d : D) (c top : Bool) :
    sideSum L q d c top (Γ.sidePoints L.mid L.corner d c top) = ∑ j, q ⟨d, c, top, j⟩ :=
  Finset.sum_congr rfl fun j _ => if_pos j.isLt

namespace IsLocalPotential

variable {q : Γ.SidePoint L.mid L.corner → G} {f g : L.Gap → G}

/-- Along one side a potential is a partial sum of the jumps. -/
theorem apply_eq_add_sum (hf : IsLocalPotential L q f) (d : D) (c top : Bool)
    (i : Fin (Γ.sidePoints L.mid L.corner d c top + 1)) :
    f ⟨d, c, top, i⟩ = f ⟨d, c, top, 0⟩ + sideSum L q d c top i := by
  induction i using Fin.induction with
  | zero => simp [sideSum_zero]
  | succ i ih =>
    have h : f ⟨d, c, top, i.succ⟩ = f ⟨d, c, top, i.castSucc⟩ + q ⟨d, c, top, i⟩ :=
      hf.jump ⟨d, c, top, i⟩
    rw [h, ih, add_assoc, Fin.val_succ, Fin.val_castSucc, sideSum_succ]

/-- A potential at the end of a side. -/
theorem apply_last (hf : IsLocalPotential L q f) (d : D) (c top : Bool) :
    f ⟨d, c, top, Fin.last _⟩ = f ⟨d, c, top, 0⟩ + ∑ j, q ⟨d, c, top, j⟩ := by
  rw [hf.apply_eq_add_sum, Fin.val_last, sideSum_all]

/-- From the start of one middle of an edge to the start of the next round the vertex. -/
theorem apply_rot (hf : IsLocalPotential L q f) (d : D) (top : Bool) :
    f ⟨Γ.rot d, false, top, 0⟩ = f ⟨d, false, top, 0⟩ + ∑ c, ∑ j, q ⟨d, c, top, j⟩ := by
  rw [← hf.turn_corner, hf.apply_last, ← hf.turn_mid, hf.apply_last, Fintype.sum_bool,
    add_comm (∑ j, q ⟨d, true, top, j⟩), add_assoc]

end IsLocalPotential

variable (L)

/-- The position of a point in its hexagon, counted from the middle of the edge of `r`. -/
def sideKey (r : D) (w : Γ.SidePoint L.mid L.corner) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (if w.1 = r then 0 else if Γ.rot r = w.1 then 1 else 2, toLex (w.2.1, (w.2.2.2 : ℕ)))

variable {L}

omit [Fintype D] in
/-- Comparisons in a product of orders. -/
theorem key_lt_iff {a a' : ℕ} {c c' : Bool} {i i' : ℕ} :
    (toLex (a, toLex (c, i)) : ℕ ×ₗ (Bool ×ₗ ℕ)) < toLex (a', toLex (c', i')) ↔
      a < a' ∨ a = a' ∧ ((c = false ∧ c' = true) ∨ c = c' ∧ i < i') := by
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]

/-- The rank of a dart at the vertex of `r` is at most two, and zero only at `r`. -/
theorem sideKey_fst_le (L : PlaquetteCurves Γ P) (r : D) (w : Γ.SidePoint L.mid L.corner) :
    (if w.1 = r then 0 else if Γ.rot r = w.1 then 1 else 2 : ℕ) ≤ 2 := by
  split_ifs <;> omega

/-- The position round a hexagon from a point is the position from the start of its dart, but
after all others for the points that come before it on its dart. -/
theorem arcPosition_eq_sideKey (L : PlaquetteCurves Γ P) (x w : Γ.SidePoint L.mid L.corner) :
    arcPosition x w =
      toLex ((if sideKey L x.1 w < sideKey L x.1 x then 3
        else if w.1 = x.1 then 0 else if Γ.rot x.1 = w.1 then 1 else 2 : ℕ),
        toLex (w.2.1, (w.2.2.2 : ℕ))) := by
  refine congrArg (fun n => toLex (n, toLex (w.2.1, (w.2.2.2 : ℕ)))) ?_
  simp only [legsPassed, sideKey, if_true]
  by_cases h : w.1 = x.1
  · simp [h, Prod.Lex.toLex_lt_toLex]
  · split_ifs <;> simp_all [Prod.Lex.toLex_lt_toLex, eq_comm]

/-- The order round a hexagon from a point, in terms of the order from the start of its dart. -/
theorem arcPosition_lt_iff (L : PlaquetteCurves Γ P) (x w y : Γ.SidePoint L.mid L.corner) :
    arcPosition x w < arcPosition x y ↔
      if sideKey L x.1 w < sideKey L x.1 x then
        sideKey L x.1 y < sideKey L x.1 x ∧ sideKey L x.1 w < sideKey L x.1 y
      else sideKey L x.1 y < sideKey L x.1 x ∨ sideKey L x.1 w < sideKey L x.1 y := by
  rw [arcPosition_eq_sideKey L x w, arcPosition_eq_sideKey L x y]
  have ha := sideKey_fst_le L x.1 w
  have hb := sideKey_fst_le L x.1 y
  simp only [sideKey, key_lt_iff, if_true]
  generalize (if w.1 = x.1 then 0 else if Γ.rot x.1 = w.1 then 1 else 2 : ℕ) = a at ha ⊢
  generalize (if y.1 = x.1 then 0 else if Γ.rot x.1 = y.1 then 1 else 2 : ℕ) = b at hb ⊢
  generalize w.2.1 = c, y.2.1 = c', x.2.1 = c₀, (w.2.2.2 : ℕ) = i, (y.2.2.2 : ℕ) = i',
    (x.2.2.2 : ℕ) = i₀
  split_ifs <;> cases c <;> cases c' <;> cases c₀ <;> simp at * <;> omega

/-- Points of a hexagon with one position are equal. -/
theorem eq_of_sideKey_eq (L : PlaquetteCurves Γ P) {x y : Γ.SidePoint L.mid L.corner}
    (hy : y.1 = x.1 ∨ y.1 = Γ.rot x.1 ∨ y.1 = Γ.rot (Γ.rot x.1)) (ht : y.2.2.1 = x.2.2.1)
    (h : sideKey L x.1 y = sideKey L x.1 x) : y = x := by
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  have hr2 := L.trivalent.rot_rot_ne dx
  simp only [sideKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, if_true] at h
  obtain ⟨hl, hc, hi⟩ := h
  obtain rfl : ty = tx := ht
  obtain rfl : cy = cx := hc
  obtain rfl : dy = dx := by
    by_contra e
    rw [if_neg e] at hl
    split_ifs at hl
  rw [Fin.ext hi]

/-- A potential at the gap before a point is the sum of the jumps before it in the hexagon. -/
theorem IsLocalPotential.gapBefore_eq {q : Γ.SidePoint L.mid L.corner → G} {f : L.Gap → G}
    (hf : IsLocalPotential L q f) (r : D) (top : Bool) {z : Γ.SidePoint L.mid L.corner}
    (hv : Γ.vert z.1 = Γ.vert r) (ht : z.2.2.1 = top) :
    f (gapBefore L z) = f ⟨r, false, top, 0⟩ +
      hexagonSum L (fun w => if sideKey L r w < sideKey L r z then q w else 0) r top := by
  obtain ⟨d, c, t, i⟩ := z
  subst ht
  have hΓ := L.trivalent
  rw [gapBefore, hf.apply_eq_add_sum, hexagonSum_eq, sideSum]
  simp only [sideKey, key_lt_iff, Fin.val_castSucc, Fintype.sum_bool]
  have hr1 := hΓ.rot_ne r
  have hr2 := hΓ.rot_rot_ne r
  have hr3 := hΓ.rot_rot_ne_rot r
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with e | e | e <;> dsimp only at e <;> subst e <;>
    cases c <;>
    simp only [hr1, hr2, hr3.symm, if_true, if_false, ← hf.turn_mid,
      hf.apply_last, hf.apply_rot, Fintype.sum_bool] <;>
    simp [Finset.sum_const_zero] <;> abel

/-- A local potential of a jump that is odd along chords takes equal values just after a point
and just before the other end of its chord. -/
theorem IsLocalPotential.chord {q : Γ.SidePoint L.mid L.corner → G} {f : L.Gap → G}
    (hq : ∀ x, q (L.chord x) = -q x) (hf : IsLocalPotential L q f)
    (x : Γ.SidePoint L.mid L.corner) :
    f (gapAfter L x) = f (gapBefore L (L.chord x)) := by
  have hΓ := L.trivalent
  rw [hf.jump, hf.gapBefore_eq x.1 x.2.2.1 rfl rfl,
    hf.gapBefore_eq x.1 x.2.2.1 (L.chord_vert x) (L.chord_sheet x), add_assoc]
  refine congrArg _ ?_
  have h0 := hexagonSum_between_eq_zero L hq x
  have h1 := hexagonSum_eq_zero L hq x.1 x.2.2.1
  set y := L.chord x with hy
  have hne : y ≠ x := L.chord_ne x
  have hyt : y.2.2.1 = x.2.2.1 := L.chord_sheet x
  have hyd : y.1 = x.1 ∨ y.1 = Γ.rot x.1 ∨ y.1 = Γ.rot (Γ.rot x.1) :=
    hΓ.eq_or_eq_or_eq_of_vert_eq (L.chord_vert x)
  clear hy
  clear_value y
  have hxsum : q x = hexagonSum L (fun w => if w = x then q w else 0) x.1 x.2.2.1 := by
    classical
    rw [hexagonSum_eq_sum_filter, Finset.sum_ite_eq', if_pos (by simp)]
  have hsplit : hexagonSum L (fun w => if sideKey L x.1 w < sideKey L x.1 x then q w else 0)
        x.1 x.2.2.1 + hexagonSum L (fun w => if w = x then q w else 0) x.1 x.2.2.1 +
      hexagonSum L (fun w => if w ≠ x ∧ arcPosition x w < arcPosition x y then q w else 0)
        x.1 x.2.2.1 =
      hexagonSum L (fun w => if sideKey L x.1 w < sideKey L x.1 y then q w else 0)
        x.1 x.2.2.1 +
      (if sideKey L x.1 y < sideKey L x.1 x then hexagonSum L q x.1 x.2.2.1 else 0) := by
    classical
    have hite : (if sideKey L x.1 y < sideKey L x.1 x then hexagonSum L q x.1 x.2.2.1
        else 0) = hexagonSum L
          (fun w => if sideKey L x.1 y < sideKey L x.1 x then q w else 0) x.1 x.2.2.1 := by
      split_ifs <;> simp [hexagonSum]
    rw [hite]
    simp only [hexagonSum_eq_sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [arcPosition_lt_iff L x w y]
    by_cases hwx : w = x
    · subst hwx
      simp only [lt_self_iff_false, if_false, ne_eq, not_true, false_and, if_true, zero_add,
        add_zero]
      rcases lt_or_gt_of_ne fun e => hne (eq_of_sideKey_eq L hyd hyt e) with h | h <;>
        simp [h, h.not_gt]
    · rcases lt_or_ge (sideKey L x.1 w) (sideKey L x.1 x) with h | h
      · rcases lt_or_ge (sideKey L x.1 y) (sideKey L x.1 x) with h' | h'
        · simp [hwx, h, h', add_comm]
        · simp [hwx, h, h'.not_gt, h.trans_le h']
      · rcases lt_or_ge (sideKey L x.1 y) (sideKey L x.1 x) with h' | h'
        · simp [hwx, h.not_gt, h', (h'.le.trans h).not_gt]
        · simp [hwx, h.not_gt, h'.not_gt]
  rw [h0, h1, ite_self, add_zero, add_zero, ← hxsum] at hsplit
  exact hsplit

/-- The middles of an edge in the two sheets start at one value of a local potential. -/
theorem IsLocalPotential.apply_bottom {q : Γ.SidePoint L.mid L.corner → G} {f : L.Gap → G}
    (hf : IsLocalPotential L q f) (hc : ∀ d i, q ⟨d, true, false, i⟩ = q ⟨d, true, true, i⟩)
    (d : D) : f ⟨d, false, false, 0⟩ = f ⟨d, false, true, 0⟩ := by
  obtain ⟨d', rfl⟩ := Γ.rot.surjective d
  rw [← hf.turn_corner, ← hf.turn_corner, hf.apply_last, hf.apply_last, hf.across]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => hc d' i)

/-- With a local potential, the jumps on the two sheets of an edge have equal sums. -/
theorem IsLocalPotential.sum_mid_eq {q : Γ.SidePoint L.mid L.corner → G} {f : L.Gap → G}
    (hf : IsLocalPotential L q f) (hc : ∀ d i, q ⟨d, true, false, i⟩ = q ⟨d, true, true, i⟩)
    (d : D) : ∑ i, q ⟨d, false, false, i⟩ = ∑ i, q ⟨d, false, true, i⟩ := by
  have h := hf.across d
  rw [← hf.turn_mid, ← hf.turn_mid, hf.apply_last, hf.apply_last, hf.apply_bottom hc] at h
  exact add_left_cancel h

/-- A local potential exists for a jump that is odd along chords, the same on both sheets of each
corner, and of equal sums on the two sheets of each edge. -/
theorem exists_isLocalPotential {q : Γ.SidePoint L.mid L.corner → G}
    (hq : ∀ x, q (L.chord x) = -q x)
    (hc : ∀ d i, q ⟨d, true, false, i⟩ = q ⟨d, true, true, i⟩)
    (hm : ∀ d, ∑ i, q ⟨d, false, false, i⟩ = ∑ i, q ⟨d, false, true, i⟩) :
    ∃ f : L.Gap → G, IsLocalPotential L q f := by
  classical
  have hΓ := L.trivalent
  let T : D → G := fun d => ∑ c, ∑ i, q ⟨d, c, true, i⟩
  have hT : ∀ d, T d + (T (Γ.rot d) + T (Γ.rot (Γ.rot d))) = 0 := fun d => by
    rw [← hexagonSum_eq_zero L hq d true, hexagonSum_eq]
  let root : V → D := Function.surjInv Γ.vert_surjective
  have hroot : ∀ v, Γ.vert (root v) = v := Function.surjInv_eq Γ.vert_surjective
  let G0 : D → G := fun d =>
    if d = root (Γ.vert d) then 0 else
      if Γ.rot (root (Γ.vert d)) = d then T (root (Γ.vert d))
      else T (root (Γ.vert d)) + T (Γ.rot (root (Γ.vert d)))
  have hG0 : ∀ d, G0 (Γ.rot d) = G0 d + T d := by
    intro d
    obtain ⟨r, hr⟩ : ∃ r, root (Γ.vert d) = r := ⟨_, rfl⟩
    have hv : Γ.vert d = Γ.vert r := by rw [← hr, hroot]
    have hr1 := hΓ.rot_ne r
    have hr2 := hΓ.rot_rot_ne r
    have hr3 := hΓ.rot_rot_ne_rot r
    simp only [G0, Γ.vert_rot_apply, hr]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
    · simp [hr1]
    · simp [hr1, hr2, hr3.symm]
    · simp [hr2, hr3.symm, hΓ.rot_rot_rot, add_assoc, hT]
  refine ⟨fun g => G0 g.1 + (if g.2.1 = true then ∑ i, q ⟨g.1, false, true, i⟩ else 0) +
    sideSum L q g.1 g.2.1 g.2.2.1 g.2.2.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨d, c, top, i⟩
    simp only [gapAfter, gapBefore, Fin.val_succ, Fin.val_castSucc, sideSum_succ, add_assoc]
    rfl
  · intro d top
    simp only [Fin.val_last, Fin.val_zero, sideSum_all, sideSum_zero]
    cases top <;> simp [hm]
  · intro d top
    simp only [Fin.val_last, Fin.val_zero, sideSum_all, sideSum_zero, if_true, hG0, T,
      Fintype.sum_bool]
    have h1 : (∑ i, q ⟨d, true, top, i⟩) = ∑ i, q ⟨d, true, true, i⟩ := by
      cases top
      · exact Finset.sum_congr rfl fun i _ => hc d i
      · rfl
    simp [h1]
    abel
  · intro d
    simp [sideSum_zero]

end LatticeConjectures
