/-
Lemmas only: the ring pattern read in a flat patch gives the conditions of a forest of pushes.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.FlatPatch

/-!
# The ring pattern in a flat patch

A push of the ring pattern read in a flat patch can be made
(`FloerLinks.Detection.FlatPatch.canPush_of_isRingPush`); its door is that of the patch or a
new side of a push of less rank, where no square has another level
(`FloerLinks.Detection.FlatPatch.exists_parent_isRingPush`); no two have a new vertex in common
and all inner points are new.  A square of the border hangs from the ring in the same way
(`FloerLinks.Detection.FlatPatch.isNewSide_cellAcross`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} {sq : ι → Square} {a : TongueState ι} {k j r r' : ℕ} {c c' p : ℕ × ℕ}
  {d d' : CellSide}

/-- The new corners of a cell are the last two round it from its door. -/
theorem isNewPoint_iff : IsNewPoint c d p ↔ p = cellRound c d 2 ∨ p = cellRound c d 3 := by
  cases d <;> simp [IsNewPoint, cellRound, Prod.ext_iff] <;> omega

/-- The cells of the ring pattern are in the array. -/
theorem IsRingPush.lt (hk : 7 ≤ k) (hj' : j + 4 ≤ k) (h : IsRingPush k j c d r) :
    c.1 < k ∧ c.2 < k := by
  simp only [IsRingPush] at h
  omega

/-- The cell at the segment `x` of a side of the array. -/
def borderCell (k : ℕ) : CellSide → ℕ → ℕ × ℕ
  | .bottom, x => (x, 0)
  | .top, x => (x, k - 1)
  | .left, x => (0, x)
  | .right, x => (k - 1, x)

/-- The point `x` of a side of the array. -/
def borderPoint (k : ℕ) : CellSide → ℕ → ℕ × ℕ
  | .bottom, x => (x, 0)
  | .top, x => (x, k)
  | .left, x => (0, x)
  | .right, x => (k, x)

/-- Entered from the opposite side, the cell at a segment has the two ends of the segment for its
new corners and inner ends of its door. -/
theorem borderCell_spec {e : CellSide} {x : ℕ} (hx : 1 ≤ x) (hx' : x + 2 ≤ k) :
    ((borderCell k e x).1 < k ∧ (borderCell k e x).2 < k) ∧
      (∀ p, IsNewPoint (borderCell k e x) e.opposite p ↔
        p = borderPoint k e x ∨ p = borderPoint k e (x + 1)) ∧
      IsInnerPoint k (cellRound (borderCell k e x) e.opposite 0) ∧
      IsInnerPoint k (cellRound (borderCell k e x) e.opposite 1) := by
  cases e <;>
    refine ⟨by simp [borderCell]; omega, fun p => ?_, by
      simp [borderCell, CellSide.opposite, cellRound, IsInnerPoint]; omega, by
      simp [borderCell, CellSide.opposite, cellRound, IsInnerPoint]; omega⟩ <;>
    simp [borderCell, borderPoint, CellSide.opposite, IsNewPoint, Prod.ext_iff] <;> omega

namespace FlatPatch

variable (P : FlatPatch sq a k)

/-- The new vertices of a push are the points at its new corners. -/
theorem pushVertex_new_iff {w : Vertex} :
    w = P.pushVertex c d 2 ∨ w = P.pushVertex c d 3 ↔
      ∃ p, IsNewPoint c d p ∧ w = P.point p := by
  simp only [isNewPoint_iff, or_and_right, exists_or, exists_eq_left]
  cases h : P.orient <;> simp [pushVertex, place, h, or_comm]

/-- Across its door a cell finds a new side of every push that is not entered there. -/
theorem isNewSide_cellAcross (hne : cellAcross c d ≠ c) (hd : d' ≠ d.opposite) :
    IsNewSide (P.pushVertex (cellAcross c d) d' 0) (P.pushVertex (cellAcross c d) d' 1)
      (P.pushVertex (cellAcross c d) d' 2) (P.pushVertex (cellAcross c d) d' 3)
      (P.pushVertex c d 0) (P.pushVertex c d 1) := by
  obtain ⟨x, y⟩ := c
  cases d <;> simp only [cellAcross, ne_eq, Prod.mk.injEq] at hne
  case bottom =>
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 from fun e => hne (by simp [e]))
    cases h : P.orient <;> cases d' <;> simp [CellSide.opposite] at hd <;>
      simp [IsNewSide, pushVertex, place, h, cellRound, cellAcross, Nat.succ_eq_add_one]
  case left =>
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 from fun e => hne (by simp [e]))
    cases h : P.orient <;> cases d' <;> simp [CellSide.opposite] at hd <;>
      simp [IsNewSide, pushVertex, place, h, cellRound, cellAcross, Nat.succ_eq_add_one]
  all_goals
    cases h : P.orient <;> cases d' <;> simp [CellSide.opposite] at hd <;>
      simp [IsNewSide, pushVertex, place, h, cellRound, cellAcross]

/-- **Every push of the ring pattern can be made in a flat patch.** -/
theorem canPush_of_isRingPush (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    (h : IsRingPush k j c d r) :
    CanPush sq a (P.cell c) (P.pushVertex c d 0) (P.pushVertex c d 1) (P.pushVertex c d 2)
      (P.pushVertex c d 3) := by
  have hin : ∀ i : Fin 4, i = 2 ∨ i = 3 → IsInnerPoint k (cellRound c d i) := fun i hi =>
    h.inner hk hj hj' (isNewPoint_iff.2 (hi.imp (congrArg _) (congrArg _)))
  refine P.canPush (h.lt hk hj') d (fun i hi => .inl (hin i hi)) fun i j hij => ?_
  rcases hij with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, -⟩
  exacts [.inr (.inl (hin _ (.inl rfl))), .inl (hin _ (.inl rfl)), .inl (hin _ (.inr rfl))]

/-- **The door of a push of the ring pattern** is that of the patch, or a new side of a push of
less rank on which every square has the level of the patch. -/
theorem exists_parent_isRingPush (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    (h : IsRingPush k j c d r) :
    (c = (j, 0) ∧ d = .bottom) ∨ ∃ c' d' r', IsRingPush k j c' d' r' ∧ r' < r ∧
      IsNewSide (P.pushVertex c' d' 0) (P.pushVertex c' d' 1) (P.pushVertex c' d' 2)
        (P.pushVertex c' d' 3) (P.pushVertex c d 0) (P.pushVertex c d 1) ∧
      (P.level = 0 → ∀ s, a.lev s = 1 →
        edgeSign sq a.τ s (P.pushVertex c d 0) (P.pushVertex c d 1) = 0) := by
  rcases h.exists_parent hk hj hj' with hc | ⟨d', r', h', hlt, hd⟩
  · subst hc
    exact .inl ⟨rfl, ((isRingPush_entry k j).unique hk hj hj' h).1.symm⟩
  have hne : cellAcross c d ≠ c := fun e => by
    rw [e] at h'
    exact hlt.ne (h'.unique hk hj hj' h).2
  have hside := P.isNewSide_cellAcross hne hd
  refine .inr ⟨_, d', r', h', hlt, hside, fun hl s hs => ?_⟩
  obtain ⟨p, hp, hxy⟩ : ∃ p, IsNewPoint (cellAcross c d) d' p ∧
      (P.pushVertex c d 0 = P.point p ∨ P.pushVertex c d 1 = P.point p) := by
    rcases hside with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · obtain ⟨p, hp, hw⟩ := P.pushVertex_new_iff.1 (.inl e)
      exact ⟨p, hp, .inr hw⟩
    · obtain ⟨p, hp, hw⟩ := P.pushVertex_new_iff.1 (.inl e)
      exact ⟨p, hp, .inl hw⟩
    · obtain ⟨p, hp, hw⟩ := P.pushVertex_new_iff.1 (.inr e)
      exact ⟨p, hp, .inl hw⟩
  exact P.slit_of_inner (h'.inner hk hj hj' hp) hl hxy s hs

/-- The ends of the door of the patch. -/
theorem pushVertex_root : P.pushVertex (j, 0) .bottom 0 =
      P.point (if P.orient then (j, 0) else (j + 1, 0)) ∧
    P.pushVertex (j, 0) .bottom 1 = P.point (if P.orient then (j + 1, 0) else (j, 0)) := by
  cases h : P.orient <;> simp [pushVertex, place, h, cellRound]

/-- No two cells are entered by one door. -/
theorem eq_of_door_eq (hc : c.1 < k ∧ c.2 < k) (hc' : c'.1 < k ∧ c'.2 < k)
    (h₀ : P.pushVertex c d 0 = P.pushVertex c' d' 0)
    (h₁ : P.pushVertex c d 1 = P.pushVertex c' d' 1) : c = c' ∧ d = d' := by
  have hle : ∀ {c : ℕ × ℕ}, c.1 < k ∧ c.2 < k → ∀ d i,
      (cellRound c d i).1 ≤ k ∧ (cellRound c d i).2 ≤ k := fun {c} hc d i => by
    have := isCellCorner_cellRound c d i
    simp only [IsCellCorner] at this
    omega
  have e₀ := P.point_inj _ _ (hle hc _ _).1 (hle hc _ _).2 (hle hc' _ _).1 (hle hc' _ _).2 h₀
  have e₁ := P.point_inj _ _ (hle hc _ _).1 (hle hc _ _).2 (hle hc' _ _).1 (hle hc' _ _).2 h₁
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  cases h : P.orient <;> cases d <;> cases d' <;>
    simp [place, h, cellRound] at e₀ e₁ ⊢ <;> omega

/-- **A segment of the border hangs from the ring pattern**: the cell at it has for its door a
new side of a push of the pattern, except at the two segments of the side of the door next to
it. -/
theorem exists_parent_borderCell (hk : 7 ≤ k) (hj : 1 ≤ j) (e : CellSide) {x : ℕ} (hx : 1 ≤ x)
    (hx' : x + 2 ≤ k) (hdoor : e = .bottom → x < j ∨ j + 2 ≤ x) :
    ∃ c' d' r', IsRingPush k j c' d' r' ∧
      IsNewSide (P.pushVertex c' d' 0) (P.pushVertex c' d' 1) (P.pushVertex c' d' 2)
        (P.pushVertex c' d' 3) (P.pushVertex (borderCell k e x) e.opposite 0)
        (P.pushVertex (borderCell k e x) e.opposite 1) := by
  have hne : cellAcross (borderCell k e x) e.opposite ≠ borderCell k e x := by
    cases e <;> simp [borderCell, CellSide.opposite, cellAcross, Prod.ext_iff] <;> omega
  obtain ⟨d', r', h, hd⟩ : ∃ d' r',
      IsRingPush k j (cellAcross (borderCell k e x) e.opposite) d' r' ∧ d' ≠ e := by
    cases e
    · exact exists_ringPush_bottom hk hx hx' (hdoor rfl)
    · simpa [borderCell, CellSide.opposite, cellAcross, show k - 1 - 1 = k - 2 by omega] using
        exists_ringPush_top hk hx hx'
    · exact exists_ringPush_left hj hx hx'
    · simpa [borderCell, CellSide.opposite, cellAcross, show k - 1 - 1 = k - 2 by omega] using
        exists_ringPush_right hk hx hx'
  refine ⟨_, d', r', h, P.isNewSide_cellAcross hne ?_⟩
  cases e <;> simpa [CellSide.opposite] using hd

/-- **Every inner point is new for a push of the ring pattern.** -/
theorem exists_isRingPush_of_inner (hodd : k % 2 = 1) (hk : 7 ≤ k) (hj : 1 ≤ j) (hj' : j + 4 ≤ k)
    (hp : IsInnerPoint k p) :
    ∃ c d r, IsRingPush k j c d r ∧
      (P.point p = P.pushVertex c d 2 ∨ P.point p = P.pushVertex c d 3) := by
  obtain ⟨c, ⟨d, r, h, hn⟩, -⟩ := existsUnique_ringPush hodd hk hj hj' hp
  exact ⟨c, d, r, h, P.pushVertex_new_iff.2 ⟨p, hn, rfl⟩⟩

end FlatPatch

end FloerLinks.Detection
