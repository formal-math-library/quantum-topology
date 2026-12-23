/-
The code of a twisted diagram with a finger of the loop of the vertical axis.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Corners

/-!
# The code of the fingered twisted diagram

In the code of a twisted diagram the cell `n` of the strip between the loop and its copy joins the
old face of the corner `2` at the extra point.  A finger of the loop, pushed out of that cell from
between its last crossing and the extra point, along the far side of the copy and across the first
`R` circles that cross the copy, carries the face of the base point there.  It crosses the circle
through the `k`th crossing of the loop at `far k` and `near k`, `near k` next to the copy; the
forward end of the loop at `far k` and the backward one at `near k` are named `dir k`.

## Main definitions

* `FloerTheory.BorderedUniqueness.far`, `near`: the crossings of the finger.
* `FloerTheory.BorderedUniqueness.fingerEdge`, `fingerLow`, `fingerUp`: the new code.
* `FloerTheory.BorderedUniqueness.fingerMarked`: its corners in the region of the base point.

## Main results

* `FloerTheory.BorderedUniqueness.fingerEdge_fingerEdge`: the new arcs are an involution.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}

/-- A crossing of the twisted code among those of the fingered one. -/
def kept {N : ℕ} (R : ℕ) (q : Fin N) : Fin (N + (R + R)) :=
  Fin.castAdd (R + R) q

@[simp] theorem kept_inj {N R : ℕ} {q q' : Fin N} : kept R q = kept R q' ↔ q = q' :=
  (Fin.castAdd_injective N (R + R)).eq_iff

variable (s : TwistSite p₀ edge low P n) (R : ℕ)

/-- The crossing of the far side of the finger with the `k`th circle, the last crossing of the
loop at `0`. -/
def far (k : ℕ) : Fin (m + n + (R + R)) :=
  if h : 1 ≤ k ∧ k ≤ R then Fin.natAdd (m + n) (Fin.castAdd R ⟨k - 1, by omega⟩)
  else kept R (old n (s.pt n))

/-- The crossing of the near side of the finger with the `k`th circle, the extra point at `0`. -/
def near (_s : TwistSite p₀ edge low P n) (R k : ℕ) : Fin (m + n + (R + R)) :=
  if h : 1 ≤ k ∧ k ≤ R then Fin.natAdd (m + n) (Fin.natAdd R ⟨k - 1, by omega⟩)
  else kept R (old n p₀)

/-- The end of the finger at `far k` that leads to its tip. -/
def farEnd (k : ℕ) : ZMod 4 :=
  if k = 0 then s.dir n else s.dir k

/-- The end of the finger at `near k` that leads to its tip. -/
def nearEnd (k : ℕ) : ZMod 4 :=
  if k = 0 then 0 else s.dir k

theorem far_zero : far s R 0 = kept R (old n (s.pt n)) := by
  simp [far]

theorem near_zero : near s R 0 = kept R (old n p₀) := by
  simp [near]

theorem far_of_pos {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    far s R k = Fin.natAdd (m + n) (Fin.castAdd R ⟨k - 1, by omega⟩) :=
  dif_pos ⟨h, h'⟩

theorem near_of_pos {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    near s R k = Fin.natAdd (m + n) (Fin.natAdd R ⟨k - 1, by omega⟩) :=
  dif_pos ⟨h, h'⟩

theorem farEnd_of_pos {k : ℕ} (h : 1 ≤ k) : farEnd s k = s.dir k := by
  simp [farEnd, Nat.one_le_iff_ne_zero.1 h]

theorem nearEnd_of_pos {k : ℕ} (h : 1 ≤ k) : nearEnd s k = s.dir k := by
  simp [nearEnd, Nat.one_le_iff_ne_zero.1 h]

@[simp] theorem nearEnd_zero : nearEnd s 0 = 0 := rfl

@[simp] theorem farEnd_zero : farEnd s 0 = s.dir n := rfl

/-- The place of a copy, zero at an old crossing. -/
def place (_s : TwistSite p₀ edge low P n) (q : Fin (m + n)) : ℕ :=
  Fin.addCases (fun _ => 0) (fun i => i.val + 1) q

@[simp] theorem place_old (p : Fin m) : place s (old n p) = 0 := by
  simp [place, old]

theorem place_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) : place s (s.copy k) = k := by
  rw [place, s.addCases_copy _ _ h h']
  exact Nat.sub_add_cancel h

theorem copy_place {q : Fin (m + n)} (h : 1 ≤ place s q) :
    place s q ≤ n ∧ s.copy (place s q) = q := by
  rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨k, hk, hk', rfl⟩
  · simp at h
  · rw [place_copy s hk hk']
    exact ⟨hk', rfl⟩

/-- The end of the twisted code is that at a copy from which the finger has to be crossed. -/
def IsCrossed (d : Fin (m + n) × ZMod 4) : Prop :=
  1 ≤ place s d.1 ∧ place s d.1 ≤ R ∧ d.2 = s.dir (place s d.1) + 1

instance (d : Fin (m + n) × ZMod 4) : Decidable (IsCrossed s R d) := by
  unfold IsCrossed
  infer_instance

/-- The new name of an end of the twisted code. -/
def fingerEnd (d : Fin (m + n) × ZMod 4) : Fin (m + n + (R + R)) × ZMod 4 :=
  if IsCrossed s R d then (far s R (place s d.1), d.2) else (kept R d.1, d.2)

/-- The arcs of the new code. -/
def fingerEdge (d : Fin (m + n + (R + R)) × ZMod 4) : Fin (m + n + (R + R)) × ZMod 4 :=
  Fin.addCases
    (fun q =>
      if (q, d.2) = (old n (s.pt n), s.dir n) ∧ 1 ≤ R then (far s R 1, s.dir 1 + 2)
      else if (q, d.2) = (old n p₀, 0) ∧ 1 ≤ R then (near s R 1, s.dir 1 + 2)
      else if IsCrossed s R (q, d.2) then (near s R (place s q), d.2 + 2)
      else fingerEnd s R (s.twistEdge (q, d.2)))
    (fun i => Fin.addCases
      (fun i =>
        if d.2 = s.dir (i.val + 1) + 3 then (near s R (i.val + 1), s.dir (i.val + 1) + 1)
        else if d.2 = s.dir (i.val + 1) + 2 then (far s R i.val, farEnd s i.val)
        else if d.2 = s.dir (i.val + 1) ∧ i.val + 1 < R then
          (far s R (i.val + 2), s.dir (i.val + 2) + 2)
        else if d.2 = s.dir (i.val + 1) then (near s R R, nearEnd s R)
        else fingerEnd s R (s.twistEdge (s.copy (i.val + 1), d.2)))
      (fun i =>
        if d.2 = s.dir (i.val + 1) + 3 then (kept R (s.copy (i.val + 1)), s.dir (i.val + 1) + 1)
        else if d.2 = s.dir (i.val + 1) + 1 then (far s R (i.val + 1), s.dir (i.val + 1) + 3)
        else if d.2 = s.dir (i.val + 1) + 2 then (near s R i.val, nearEnd s i.val)
        else if i.val + 1 < R then (near s R (i.val + 2), s.dir (i.val + 2) + 2)
        else (far s R R, farEnd s R))
      i)
    d.1

/-- The crossing of the twisted code beside a crossing of the new one. -/
def fingerSite (q : Fin (m + n + (R + R))) : Fin (m + n) :=
  Fin.addCases id
    (fun i => Fin.addCases (fun i => s.copy (i.val + 1)) (fun i => s.copy (i.val + 1)) i) q

/-- The lower curves of the new code: the finger lies on the loop of the vertical axis. -/
def fingerLow : Fin (m + n + (R + R)) → Fin g ⊕ Fin 2 :=
  Fin.addCases s.twistLow fun _ => Sum.inr 0

/-- The upper curves of the new code. -/
def fingerUp (up : Fin m → Fin (g + 1)) (q : Fin (m + n + (R + R))) : Fin (g + 1) :=
  s.twistUp up (fingerSite s R q)

/-- An old corner in whose face a corner of the new code lies, if it is not in a new face. -/
def fingerSource (d : Fin (m + n + (R + R)) × ZMod 4) : Option (Fin m × ZMod 4) :=
  Fin.addCases
    (fun q =>
      if (q, d.2) = (old n p₀, 3) ∧ 1 ≤ R then none
      else if 1 ≤ place s q ∧ place s q ≤ R ∧
          (d.2 = s.dir (place s q) + 1 ∨ d.2 = s.dir (place s q) ∧ place s q < R) then none
      else Sum.elim some (fun k => if k < n then none else some (p₀, 2)) (s.kind (q, d.2)))
    (fun i => Fin.addCases
      (fun i =>
        if d.2 = s.dir (i.val + 1) ∨ d.2 = s.dir (i.val + 1) + 1 then
          some (s.pt (i.val + 1), d.2)
        else if d.2 = s.dir (i.val + 1) + 2 ∧ i.val = 0 then some (p₀, 0)
        else none)
      (fun i =>
        if d.2 = s.dir (i.val + 1) + 1 ∧ i.val = 0 then some (p₀, 0)
        else if d.2 = s.dir (i.val + 1) + 3 ∧ i.val + 1 = R then
          some (s.pt (i.val + 1), s.dir (i.val + 1))
        else none)
      i)
    d.1

/-- The corners in the region of the base point. -/
def fingerMarked : Finset (Fin (m + n + (R + R)) × ZMod 4) :=
  Finset.univ.filter fun d => ∃ e ∈ P, fingerSource s R d = some e

/-! ### Kinds of crossings -/

theorem fingerEdge_kept (q : Fin (m + n)) (j : ZMod 4) :
    fingerEdge s R (kept R q, j) =
      if (q, j) = (old n (s.pt n), s.dir n) ∧ 1 ≤ R then (far s R 1, s.dir 1 + 2)
      else if (q, j) = (old n p₀, 0) ∧ 1 ≤ R then (near s R 1, s.dir 1 + 2)
      else if IsCrossed s R (q, j) then (near s R (place s q), j + 2)
      else fingerEnd s R (s.twistEdge (q, j)) := by
  simp [fingerEdge, kept]

theorem fingerEdge_far {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (j : ZMod 4) :
    fingerEdge s R (far s R k, j) =
      if j = s.dir k + 3 then (near s R k, s.dir k + 1)
      else if j = s.dir k + 2 then (far s R (k - 1), farEnd s (k - 1))
      else if j = s.dir k ∧ k < R then (far s R (k + 1), s.dir (k + 1) + 2)
      else if j = s.dir k then (near s R R, nearEnd s R)
      else fingerEnd s R (s.twistEdge (s.copy k, j)) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [fingerEdge, far_of_pos s R h h']
  simp only [Fin.addCases_right, Fin.addCases_left, Nat.add_sub_cancel]

theorem fingerEdge_near {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (j : ZMod 4) :
    fingerEdge s R (near s R k, j) =
      if j = s.dir k + 3 then (kept R (s.copy k), s.dir k + 1)
      else if j = s.dir k + 1 then (far s R k, s.dir k + 3)
      else if j = s.dir k + 2 then (near s R (k - 1), nearEnd s (k - 1))
      else if k < R then (near s R (k + 1), s.dir (k + 1) + 2)
      else (far s R R, farEnd s R) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [fingerEdge, near_of_pos s R h h']
  simp only [Fin.addCases_right, Nat.add_sub_cancel]

/-- Every crossing of the new code is kept or lies on the finger. -/
theorem eq_kept_or_finger (q : Fin (m + n + (R + R))) :
    (∃ q', q = kept R q') ∨
      ∃ k, 1 ≤ k ∧ k ≤ R ∧ (q = far s R k ∨ q = near s R k) := by
  refine Fin.addCases (fun q' => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) q
  · exact .inl ⟨q', rfl⟩
  · exact .inr ⟨i.val + 1, by omega, i.isLt, .inl (far_of_pos s R (by omega) i.isLt).symm⟩
  · exact .inr ⟨i.val + 1, by omega, i.isLt, .inr (near_of_pos s R (by omega) i.isLt).symm⟩

theorem fingerEnd_crossed {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (hR : R ≤ n) :
    fingerEnd s R (s.copy k, s.dir k + 1) = (far s R k, s.dir k + 1) := by
  have hp := place_copy s h (h'.trans hR)
  rw [fingerEnd, if_pos (by simp [IsCrossed, hp, h, h']), hp]

theorem fingerEnd_of_not {d : Fin (m + n) × ZMod 4} (h : ¬IsCrossed s R d) :
    fingerEnd s R d = (kept R d.1, d.2) :=
  if_neg h

/-- The ends where the finger leaves the loop. -/
def IsRoot (d : Fin (m + n) × ZMod 4) : Prop :=
  (d = (old n (s.pt n), s.dir n) ∨ d = (old n p₀, 0)) ∧ 1 ≤ R

theorem twistEdge_last : s.twistEdge (old n (s.pt n), s.dir n) = (old n p₀, 0) := by
  rw [← s.endImage_dir le_rfl, s.twistEdge_endImage, s.edge_pt n le_rfl, s.endImage_back le_rfl,
    s.pt_succ_last, s.dir_succ_last]
  rfl

theorem isRoot_twistEdge_iff (d : Fin (m + n) × ZMod 4) :
    IsRoot s R (s.twistEdge d) ↔ IsRoot s R d := by
  have h' : s.twistEdge (old n p₀, 0) = (old n (s.pt n), s.dir n) := by
    rw [← twistEdge_last s, s.twistEdge_twistEdge]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← s.twistEdge_twistEdge d]
    rcases h with e | e <;> rw [e]
    exacts [.inr (twistEdge_last s), .inl h']
  · rcases h with e | e <;> rw [e]
    exacts [.inr (twistEdge_last s), .inl h']

/-- The arc of a renamed end is the renamed arc, away from the root of the finger. -/
theorem fingerEdge_fingerEnd (hR : R ≤ n) {d : Fin (m + n) × ZMod 4} (hd : ¬IsRoot s R d) :
    fingerEdge s R (fingerEnd s R d) = fingerEnd s R (s.twistEdge d) := by
  obtain ⟨q, j⟩ := d
  by_cases hc : IsCrossed s R (q, j)
  · obtain ⟨h, h', hj⟩ := hc
    obtain ⟨hn, hq⟩ := copy_place s (q := q) h
    rw [← hq, show j = s.dir (place s q) + 1 from hj, fingerEnd_crossed s R h h' hR,
      fingerEdge_far s R h h', if_neg (TwistSite.add_ne_add_of_ne _ (by decide)),
      if_neg (TwistSite.add_ne_add_of_ne _ (by decide)),
      if_neg fun e => TwistSite.self_ne_add _ (by decide) e.1.symm,
      if_neg (TwistSite.self_ne_add _ (by decide)).symm]
  · rw [fingerEnd_of_not s R hc, fingerEdge_kept, if_neg, if_neg, if_neg hc]
    · exact fun e => hd ⟨.inr e.1, e.2⟩
    · exact fun e => hd ⟨.inl e.1, e.2⟩

theorem fingerEdge_crossed {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (hR : R ≤ n) :
    fingerEdge s R (kept R (s.copy k), s.dir k + 1) = (near s R k, s.dir k + 3) := by
  have hp := place_copy s h (h'.trans hR)
  have hne : ∀ p : Fin m, s.copy k ≠ old n p := s.copy_ne_old h (h'.trans hR)
  rw [fingerEdge_kept, if_neg fun e => hne _ (Prod.ext_iff.1 e.1).1,
    if_neg fun e => hne _ (Prod.ext_iff.1 e.1).1, if_pos (by simp [IsCrossed, hp, h, h']), hp]
  exact Prod.ext rfl (add_assoc _ _ _)

theorem fingerEdge_far_root (hR : 1 ≤ R) :
    fingerEdge s R (far s R 0, farEnd s 0) = (far s R 1, s.dir 1 + 2) := by
  rw [far_zero, farEnd_zero, fingerEdge_kept, if_pos ⟨rfl, hR⟩]

theorem fingerEdge_near_root (hR : 1 ≤ R) (hn : R ≤ n) :
    fingerEdge s R (near s R 0, nearEnd s 0) = (near s R 1, s.dir 1 + 2) := by
  rw [near_zero, nearEnd_zero, fingerEdge_kept, if_neg, if_pos ⟨rfl, hR⟩]
  exact fun e => s.pt_ne (hR.trans hn) le_rfl (old_inj.1 (Prod.ext_iff.1 e.1).1).symm

/-- The arcs of the far side, towards the tip. -/
theorem fingerEdge_far_fwd {k : ℕ} (h : k < R) :
    fingerEdge s R (far s R k, farEnd s k) = (far s R (k + 1), s.dir (k + 1) + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fingerEdge_far_root s R h
  · rw [farEnd_of_pos s hk, fingerEdge_far s R hk h.le,
      if_neg (TwistSite.self_ne_add _ (by decide)), if_neg (TwistSite.self_ne_add _ (by decide)),
      if_pos ⟨rfl, h⟩]

/-- The arcs of the far side, towards the root. -/
theorem fingerEdge_far_two {k : ℕ} (h : k < R) :
    fingerEdge s R (far s R (k + 1), s.dir (k + 1) + 2) = (far s R k, farEnd s k) := by
  rw [fingerEdge_far s R (by omega) h, if_neg (TwistSite.add_ne_add_of_ne _ (by decide)),
    if_pos rfl]
  rfl

/-- The arcs of the near side, towards the tip. -/
theorem fingerEdge_near_fwd (hn : R ≤ n) {k : ℕ} (h : k < R) :
    fingerEdge s R (near s R k, nearEnd s k) = (near s R (k + 1), s.dir (k + 1) + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fingerEdge_near_root s R h hn
  · rw [nearEnd_of_pos s hk, fingerEdge_near s R hk h.le,
      if_neg (TwistSite.self_ne_add _ (by decide)), if_neg (TwistSite.self_ne_add _ (by decide)),
      if_neg (TwistSite.self_ne_add _ (by decide)), if_pos h]

/-- The arcs of the near side, towards the root. -/
theorem fingerEdge_near_two {k : ℕ} (h : k < R) :
    fingerEdge s R (near s R (k + 1), s.dir (k + 1) + 2) = (near s R k, nearEnd s k) := by
  rw [fingerEdge_near s R (by omega) h, if_neg (TwistSite.add_ne_add_of_ne _ (by decide)),
    if_neg (TwistSite.add_ne_add_of_ne _ (by decide)), if_pos rfl]
  rfl

/-- The tip, from the far side. -/
theorem fingerEdge_far_tip (hR : 1 ≤ R) :
    fingerEdge s R (far s R R, farEnd s R) = (near s R R, nearEnd s R) := by
  rw [fingerEdge_far s R hR le_rfl, farEnd_of_pos s hR,
    if_neg (TwistSite.self_ne_add _ (by decide)), if_neg (TwistSite.self_ne_add _ (by decide)),
    if_neg fun e => lt_irrefl R e.2, if_pos rfl]

/-- The tip, from the near side. -/
theorem fingerEdge_near_tip (hR : 1 ≤ R) :
    fingerEdge s R (near s R R, nearEnd s R) = (far s R R, farEnd s R) := by
  rw [fingerEdge_near s R hR le_rfl, nearEnd_of_pos s hR,
    if_neg (TwistSite.self_ne_add _ (by decide)), if_neg (TwistSite.self_ne_add _ (by decide)),
    if_neg (TwistSite.self_ne_add _ (by decide)), if_neg (lt_irrefl R)]

/-- The short arc from the far side to the near one. -/
theorem fingerEdge_far_three {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    fingerEdge s R (far s R k, s.dir k + 3) = (near s R k, s.dir k + 1) := by
  rw [fingerEdge_far s R h h', if_pos rfl]

/-- The short arc from the near side to the far one. -/
theorem fingerEdge_near_one {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    fingerEdge s R (near s R k, s.dir k + 1) = (far s R k, s.dir k + 3) := by
  rw [fingerEdge_near s R h h', if_neg (TwistSite.add_ne_add_of_ne _ (by decide)), if_pos rfl]

/-- The short arc from the near side to the copy. -/
theorem fingerEdge_near_three {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    fingerEdge s R (near s R k, s.dir k + 3) = (kept R (s.copy k), s.dir k + 1) := by
  rw [fingerEdge_near s R h h', if_pos rfl]

/-- Each end of the new code is a renamed end or an end of an arc at the finger. -/
theorem finger_end_cases (hR : R ≤ n) (d : Fin (m + n + (R + R)) × ZMod 4) :
    (∃ e, ¬IsRoot s R e ∧ d = fingerEnd s R e) ∨
      (∃ k, 1 ≤ k ∧ k ≤ R ∧ (d = (kept R (s.copy k), s.dir k + 1) ∨
        d = (near s R k, s.dir k + 3) ∨ d = (near s R k, s.dir k + 1) ∨
        d = (far s R k, s.dir k + 3))) ∨
      (∃ k, k < R ∧ (d = (far s R k, farEnd s k) ∨ d = (far s R (k + 1), s.dir (k + 1) + 2) ∨
        d = (near s R k, nearEnd s k) ∨ d = (near s R (k + 1), s.dir (k + 1) + 2))) ∨
      (1 ≤ R ∧ (d = (far s R R, farEnd s R) ∨ d = (near s R R, nearEnd s R))) := by
  obtain ⟨q, j⟩ := d
  rcases eq_kept_or_finger s R q with ⟨q, rfl⟩ | ⟨k, h, h', e⟩
  · by_cases hr : IsRoot s R (q, j)
    · obtain ⟨e | e, h⟩ := hr <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e <;>
        refine .inr (.inr (.inl ⟨0, h, ?_⟩))
      · exact .inl (by rw [far_zero, farEnd_zero])
      · exact .inr (.inr (.inl (by rw [near_zero, nearEnd_zero])))
    · by_cases hc : IsCrossed s R (q, j)
      · obtain ⟨h, h', hj⟩ := hc
        exact .inr (.inl ⟨_, h, h', .inl (by
          rw [(copy_place s (q := q) h).2, show j = s.dir (place s q) + 1 from hj])⟩)
      · exact .inl ⟨_, hr, (fingerEnd_of_not s R hc).symm⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rcases TwistSite.eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl
    · rcases h'.eq_or_lt with rfl | hlt
      · exact .inr (.inr (.inr ⟨h, e.imp (fun e => by rw [e, farEnd_of_pos s h])
          fun e => by rw [e, nearEnd_of_pos s h]⟩))
      · refine .inr (.inr (.inl ⟨i + 1, hlt, ?_⟩))
        rcases e with rfl | rfl
        exacts [.inl (by rw [farEnd_of_pos s h]), .inr (.inr (.inl (by rw [nearEnd_of_pos s h])))]
    · rcases e with rfl | rfl
      · refine .inl ⟨(s.copy (i + 1), s.dir (i + 1) + 1), ?_, (fingerEnd_crossed s R h h' hR).symm⟩
        rintro ⟨e | e, -⟩ <;>
          exact s.copy_ne_old h (h'.trans hR) _ (Prod.ext_iff.1 e).1
      · exact .inr (.inl ⟨_, h, h', .inr (.inr (.inl rfl))⟩)
    · refine .inr (.inr (.inl ⟨i, h', ?_⟩))
      rcases e with rfl | rfl
      exacts [.inr (.inl rfl), .inr (.inr (.inr rfl))]
    · rcases e with rfl | rfl
      exacts [.inr (.inl ⟨_, h, h', .inr (.inr (.inr rfl))⟩),
        .inr (.inl ⟨_, h, h', .inr (.inl rfl)⟩)]

/-- **The new arcs are an involution.** -/
theorem fingerEdge_fingerEdge (hR : R ≤ n) (d : Fin (m + n + (R + R)) × ZMod 4) :
    fingerEdge s R (fingerEdge s R d) = d := by
  rcases finger_end_cases s R hR d with ⟨e, he, rfl⟩ |
    ⟨k, h, h', rfl | rfl | rfl | rfl⟩ | ⟨k, h, rfl | rfl | rfl | rfl⟩ | ⟨h, rfl | rfl⟩
  · rw [fingerEdge_fingerEnd s R hR he,
      fingerEdge_fingerEnd s R hR (fun h => he ((isRoot_twistEdge_iff s R e).1 h)),
      s.twistEdge_twistEdge]
  · rw [fingerEdge_crossed s R h h' hR, fingerEdge_near_three s R h h']
  · rw [fingerEdge_near_three s R h h', fingerEdge_crossed s R h h' hR]
  · rw [fingerEdge_near_one s R h h', fingerEdge_far_three s R h h']
  · rw [fingerEdge_far_three s R h h', fingerEdge_near_one s R h h']
  · rw [fingerEdge_far_fwd s R h, fingerEdge_far_two s R h]
  · rw [fingerEdge_far_two s R h, fingerEdge_far_fwd s R h]
  · rw [fingerEdge_near_fwd s R hR h, fingerEdge_near_two s R h]
  · rw [fingerEdge_near_two s R h, fingerEdge_near_fwd s R hR h]
  · rw [fingerEdge_far_tip s R h, fingerEdge_near_tip s R h]
  · rw [fingerEdge_near_tip s R h, fingerEdge_far_tip s R h]

end FloerTheory.BorderedUniqueness
