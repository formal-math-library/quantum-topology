/-
Webs that close coloured ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.PathVectors
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovieGauge
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Action

/-!
# Webs that close coloured ladders

A path of colourings of a ladder gives heights on its bricks: the number of uprights with a pigment
on the left of the brick.  Above and below the ladder its uprights turn to the right and meet those
of the mirror image of a second ladder with the same ends.  So two coloured ladders with the same
ends are shown by two webs with families of heights that agree outside the ladders.

* `FoamCat.Sl2.exists_levels`: the colouring of every level from a path.
* `FoamCat.Sl2.closingHeight`, `FoamCat.Sl2.isHeightFamily_closingHeight`: the closing web.
* `FoamCat.Sl2.exists_closing`: closing webs for two ladders.
-/

open PresentedBicategory GlFoam GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ : Labels m}

/-- The number of the first `t` uprights with a pigment. -/
def leftCount (f : Fin m → Bool) (t : ℤ) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin m => ((s : ℕ) : ℤ) < t), ((f s).toNat : ℤ)

/-- On the left of all uprights there is nothing. -/
theorem leftCount_of_nonpos (f : Fin m → Bool) {t : ℤ} (ht : t ≤ 0) : leftCount f t = 0 :=
  Finset.sum_eq_zero fun s hs => absurd (Finset.mem_filter.1 hs).2 (by omega)

/-- The next upright. -/
theorem leftCount_succ (f : Fin m → Bool) (s : Fin m) :
    leftCount f ((s : ℕ) + 1) = leftCount f (s : ℕ) + (f s).toNat := by
  have : (Finset.univ.filter fun t : Fin m => ((t : ℕ) : ℤ) < (s : ℕ) + 1) =
      insert s (Finset.univ.filter fun t : Fin m => ((t : ℕ) : ℤ) < (s : ℕ)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [leftCount, this, Finset.sum_insert (by simp), leftCount]
  ring

/-- The count grows by at most one. -/
theorem leftCount_step (f : Fin m → Bool) (t : ℤ) :
    0 ≤ leftCount f (t + 1) - leftCount f t ∧ leftCount f (t + 1) - leftCount f t ≤ 1 := by
  by_cases h : 0 ≤ t ∧ t < m
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    have := leftCount_succ f ⟨t, by omega⟩
    simp only at this
    have hb := Bool.toNat_le (f ⟨t, by omega⟩)
    omega
  · have : leftCount f (t + 1) = leftCount f t := by
      refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun _ _ => rfl
      have := s.2
      omega
    omega

/-- A move changes the count of its pigment between its uprights. -/
theorem leftCount_move {a : Step m} {p : Bool} {R : Colouring m} (h : Colouring.CanMove a p R)
    (q : Bool) (t : ℤ) : leftCount (Colouring.move a p R q) t =
      leftCount (R q) t + if q = p ∧ t = (a.2 : ℕ) + 1 then (a.1 : ℤ) else 0 := by
  by_cases hq : q = p
  · subst hq
    have key : ∀ s, ((Colouring.move a q R q s).toNat : ℤ) = (R q s).toNat +
        ((if s = a.target then 1 else 0) - if s = a.source then 1 else 0) := fun s => by
      have hne := a.source_ne_target
      by_cases h₁ : s = a.target
      · simp [h₁, Colouring.move_target, h.2, hne.symm]
      · by_cases h₂ : s = a.source
        · simp [h₂, Colouring.move_source, h.1, hne]
        · simp [Colouring.move_of_site h₂ h₁, h₁, h₂]
    simp only [leftCount, key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1
    rcases Int.units_eq_one_or a.1 with e | e <;>
      simp only [Step.source, Step.target, Step.left, Step.right, e, if_true,
        show (-1 : ℤˣ) ≠ 1 by decide, if_false, Units.val_one, Units.val_neg] <;>
      split_ifs <;> omega
  · rw [if_neg fun h => hq h.1, add_zero, show Colouring.move a p R q = R q from
      funext (Colouring.move_of_ne hq)]

/-- Two colourings are one step apart: the counts change in one column and in one direction. -/
def IsNear (L R : Colouring m) : Prop :=
  ∃ k d : ℤ, k < m ∧ (d = 1 ∨ d = -1) ∧ ∀ p, ∃ c : ℤ, (c = 0 ∨ c = 1) ∧
    ∀ t, leftCount (L p) t = leftCount (R p) t + if t = k then d * c else 0

/-- A colouring is near itself. -/
theorem IsNear.refl (R : Colouring m) : IsNear R R :=
  ⟨m - 1, 1, by omega, Or.inl rfl, fun p => ⟨0, Or.inl rfl, fun t => by simp⟩⟩

/-- The colourings above and below a rung are near. -/
theorem isNear_of_rungMove {r : Rung m} {L R : Colouring m} (h : Colouring.rungMove r L R) :
    IsNear L R := by
  have hd : ∀ a : Step m, (a.1 : ℤ) = 1 ∨ (a.1 : ℤ) = -1 := fun a => by
    rcases Int.units_eq_one_or a.1 with e | e <;> simp [e]
  cases r with
  | single a =>
    obtain ⟨p, hp, rfl⟩ := h
    refine ⟨(a.2 : ℕ) + 1, a.1, by omega, hd a, fun q => ⟨if q = p then 1 else 0, ?_, fun t => ?_⟩⟩
    · split_ifs <;> simp
    · rw [leftCount_move hp]
      split_ifs <;> simp_all
  | double a =>
    obtain ⟨p, hp, hp', rfl⟩ := h
    refine ⟨(a.2 : ℕ) + 1, a.1, by omega, hd a, fun q => ⟨1, Or.inr rfl, fun t => ?_⟩⟩
    rw [leftCount_move ((Colouring.canMove_move_of_ne (by simp)).2 hp'), leftCount_move hp]
    cases p <;> cases q <;> simp

/-- **The levels of a path.**  A path of colourings of a ladder without its empty rows gives a
colouring at every level. -/
theorem exists_levels (w : Rows m) {t : List (Colouring m)}
    (ht : IsPath Colouring.fits Colouring.rungMove (some ℓ) w.reduceOption t) (k : ℤ) :
    ∃ R : ℤ → Colouring m, (∀ j ≤ k, t.head? = some (R j)) ∧
      (∀ j, k + w.length ≤ j → t.getLast? = some (R j)) ∧
      (∀ j : ℕ, j ≤ w.length → wordAct Rung.act (w.drop j).reduceOption (some ℓ) =
        some (Colouring.labels (R (k + j)))) ∧
      (∀ j, IsNear (R j) (R (j + 1))) ∧
      ∀ b, (∀ j, k ≤ j → j ≤ k + w.length → levelColouring m b j = R j) → rowPath b w k = t := by
  induction w generalizing t k with
  | nil =>
    obtain ⟨⟨c, rfl⟩, c', hc', hok⟩ := ht
    obtain rfl : c = c' := by simpa using hc'
    exact ⟨fun _ => c, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => by rwa [List.drop_nil],
      fun _ => .refl c, fun b hb => by rw [rowPath, hb k le_rfl (by simp)]⟩
  | cons r w ih =>
    cases r with
    | none =>
      obtain ⟨R, h₁, h₂, h₃, h₄, h₅⟩ := ih ht (k + 1)
      refine ⟨R, fun j hj => h₁ j (by omega), fun j hj => h₂ j (by simp at hj; omega),
        fun j hj => ?_, h₄, fun b hb => h₅ b fun j hj hj' => hb j (by omega) ?_⟩
      on_goal 2 => simpa using (by omega : j ≤ k + (w.length + 1))
      cases j with
      | zero =>
        have e := (h₁ k (by omega)).symm.trans (h₁ (k + 1) le_rfl)
        rw [Option.some_inj] at e
        simpa [e] using h₃ 0 (by simp)
      | succ j =>
        have := h₃ j (by simpa using hj)
        rwa [List.drop_succ_cons, Nat.cast_succ, add_comm (j : ℤ), ← add_assoc]
    | some r =>
      have hc := ht
      obtain ⟨⟨c, d, s, rfl, hstep, hs⟩, e, he, hok⟩ := ht
      obtain ⟨R, h₁, h₂, h₃, h₄, h₅⟩ := ih (t := d :: s) ⟨hs, e, by simpa using he, hok⟩ (k + 1)
      obtain ⟨R', e₁, e₂⟩ : ∃ R' : ℤ → Colouring m, (∀ j ≤ k, R' j = c) ∧ ∀ j, k < j → R' j = R j :=
        ⟨fun j => if j ≤ k then c else R j, fun j hj => if_pos hj, fun j hj => if_neg hj.not_ge⟩
      refine ⟨R', fun j hj => by simp [e₁ j hj], fun j hj => ?_, fun j hj => ?_, fun j => ?_,
        fun b hb => ?_⟩
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj
        rw [e₂ j (by omega), ← h₂ j (by omega), List.getLast?_cons_cons]
      · cases j with
        | zero =>
          rw [Nat.cast_zero, add_zero, e₁ k le_rfl]
          exact hc.1.ok_head Colouring.fits_step he hok
        | succ j =>
          have := h₃ j (by simpa using hj)
          rwa [List.drop_succ_cons, Nat.cast_succ, add_comm (j : ℤ), ← add_assoc,
            e₂ _ (by omega)]
      · rcases lt_trichotomy j k with hj | rfl | hj
        · rw [e₁ j hj.le, e₁ _ hj]
          exact .refl c
        · have := h₁ (j + 1) le_rfl
          rw [List.head?_cons, Option.some_inj] at this
          rw [e₁ j le_rfl, e₂ _ (by omega), ← this]
          exact isNear_of_rungMove hstep
        · rw [e₂ j hj, e₂ _ (by omega)]
          exact h₄ j
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hb
        rw [rowPath, hb k le_rfl (by omega), e₁ k le_rfl, h₅ b fun j hj hj' => by
          rw [hb j (by omega) (by omega), e₂ j (by omega)]]

/-- All pigments step to one side. -/
def OneSide (f : Bool → ℤ) : Prop :=
  ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧ ∀ p, 0 ≤ ρ * f p ∧ ρ * f p ≤ 1

/-- The other side. -/
theorem OneSide.neg {f g : Bool → ℤ} (h : OneSide f) (hg : ∀ p, g p = -f p) : OneSide g := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨-ρ, by omega, fun p => by simpa [hg] using h p⟩

/-- The counts at neighbouring columns. -/
theorem oneSide_count (R : Colouring m) {t t' : ℤ} (h : t - t' ≤ 1) (h' : t' - t ≤ 1) :
    OneSide fun p => leftCount (R p) t - leftCount (R p) t' := by
  obtain rfl | rfl | rfl : t = t' ∨ t = t' + 1 ∨ t' = t + 1 := by omega
  · exact ⟨1, Or.inl rfl, fun p => by simp⟩
  · exact ⟨1, Or.inl rfl, fun p => by simpa using leftCount_step (R p) t'⟩
  · exact ⟨-1, Or.inr rfl, fun p => by simpa using leftCount_step (R p) t⟩

/-- The counts above and below a rung. -/
theorem IsNear.vertical {L R : Colouring m} (h : IsNear L R) (t : ℤ) :
    OneSide fun p => leftCount (R p) t - leftCount (L p) t := by
  obtain ⟨k, d, -, hd, h⟩ := h
  refine ⟨-d, by omega, fun p => ?_⟩
  obtain ⟨c, hc, h⟩ := h p
  beta_reduce
  rw [h t]
  rcases hd with rfl | rfl <;> rcases hc with rfl | rfl <;> split_ifs <;> omega

/-- The counts above and below a rung at neighbouring columns. -/
theorem IsNear.diagonal {L R : Colouring m} (h : IsNear L R) (t : ℤ) :
    OneSide fun p => leftCount (R p) t - leftCount (L p) (t + 1) := by
  obtain ⟨k, d, -, hd, h⟩ := h
  refine ⟨-1, by omega, fun p => ?_⟩
  obtain ⟨c, hc, h⟩ := h p
  have h₁ := leftCount_step (R p) t
  have h₂ := leftCount_step (L p) t
  have e₁ := h t
  have e₂ := h (t + 1)
  beta_reduce
  by_cases ht : t + 1 = k
  · rw [if_neg (by omega)] at e₁
    omega
  · rw [if_neg ht] at e₂
    omega

/-- The colourings of the levels of a ladder with `L` rows, continued upwards and downwards. -/
structure IsLevels (L : ℕ) (R : ℤ → Colouring m) : Prop where
  /-- Nothing changes above. -/
  above : ∀ j ≤ 0, R j = R 0
  /-- Nothing changes below. -/
  below : ∀ j : ℤ, L ≤ j → R j = R L
  /-- At most one rung between two levels. -/
  near : ∀ j, IsNear (R j) (R (j + 1))

/-- The heights of the left half of the web that closes a ladder: its uprights turn to the right
above and below the ladder. -/
def halfHeight (L : ℕ) (R : ℤ → Colouring m) (p : Bool) (i j : ℤ) : ℤ :=
  leftCount (R j p) (min i (min (i + j) (m + L - j)))

namespace IsLevels

variable {L : ℕ} {R R' : ℤ → Colouring m}

/-- The heights of a half across a segment of the first kind. -/
theorem oneSide_zero (h : IsLevels L R) {i : ℤ} (hi : i ≤ m) (j : ℤ) :
    OneSide fun p => halfHeight L R p i j - halfHeight L R p i (j - 1) := by
  unfold halfHeight
  by_cases hj : 0 < j ∧ j ≤ L
  · rw [min_eq_left (by omega : i ≤ min (i + j) (m + L - j)),
      min_eq_left (by omega : i ≤ min (i + (j - 1)) (m + L - (j - 1)))]
    simpa using (h.near (j - 1)).vertical i
  · have e : R (j - 1) = R j := by
      rcases le_or_gt j 0 with h0 | h0
      · rw [h.above j h0, h.above (j - 1) (by omega)]
      · rw [h.below j (by omega), h.below (j - 1) (by omega)]
    rw [e]
    exact oneSide_count _ (by omega) (by omega)

/-- The heights of a half across a segment of the second kind. -/
theorem oneSide_one (R : ℤ → Colouring m) (i j : ℤ) :
    OneSide fun p => halfHeight L R p (i - 1) j - halfHeight L R p i j :=
  oneSide_count _ (by omega) (by omega)

/-- The heights of a half across a segment of the third kind. -/
theorem oneSide_two (h : IsLevels L R) {i : ℤ} (hi : i ≤ m) (j : ℤ) :
    OneSide fun p => halfHeight L R p (i - 1) (j + 1) - halfHeight L R p i j := by
  unfold halfHeight
  by_cases hj : 0 ≤ j ∧ j < L
  · rw [min_eq_left (by omega : i ≤ min (i + j) (m + L - j)),
      min_eq_left (by omega : i - 1 ≤ min (i - 1 + (j + 1)) (m + L - (j + 1)))]
    simpa using (h.near j).diagonal (i - 1)
  · have e : R (j + 1) = R j := by
      rcases lt_or_ge j 0 with h0 | h0
      · rw [h.above j h0.le, h.above (j + 1) (by omega)]
      · rw [h.below j (by omega), h.below (j + 1) (by omega)]
    rw [e]
    exact oneSide_count _ (by omega) (by omega)

/-- The number of uprights with a pigment is the same on all levels. -/
theorem leftCount_eq (h : IsLevels L R) (p : Bool) (j : ℤ) :
    leftCount (R j p) m = leftCount (R 0 p) m := by
  rcases le_or_gt j 0 with hj | hj
  · rw [h.above j hj]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
    clear hj
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨k, d, hk, -, h'⟩ := h.near n
      obtain ⟨c, -, h'⟩ := h' p
      rw [← ih, h', if_neg hk.ne', add_zero, Nat.cast_succ]

/-- Two halves with the same ends fit together. -/
theorem halfHeight_middle (h : IsLevels L R) (h' : IsLevels L R') (h₀ : R 0 = R' 0)
    (h₁ : R L = R' L) (p : Bool) (j : ℤ) : halfHeight L R p m j = halfHeight L R' p m j := by
  unfold halfHeight
  rcases lt_or_ge j 0 with hj | hj
  · rw [h.above j hj.le, h'.above j hj.le, h₀]
  · rcases lt_or_ge (L : ℤ) j with hj' | hj'
    · rw [h.below j hj'.le, h'.below j hj'.le, h₁]
    · rw [min_eq_left (by omega), h.leftCount_eq, h'.leftCount_eq, h₀]

end IsLevels

/-- The left half ends. -/
theorem halfHeight_eq_zero {L : ℕ} (R : ℤ → Colouring m) (p : Bool) {i j : ℤ}
    (h : i ≤ 0 ∨ i + j ≤ 0 ∨ m + L ≤ j) : halfHeight L R p i j = 0 :=
  leftCount_of_nonpos _ (by omega)

/-- The heights of a pigment of the web that closes a ladder: a ladder with the levels `R` and the
mirror image of one with the levels `R'`. -/
def closingHeight (L : ℕ) (R R' : ℤ → Colouring m) (p : Bool) : ℤ × ℤ →₀ ℤ :=
  Finsupp.onFinset (Finset.Icc 0 (2 * m : ℤ) ×ˢ Finset.Icc (-m : ℤ) (m + L))
    (fun q => if q.1 ≤ m then halfHeight L R p q.1 q.2 else
      halfHeight L R' p (2 * m - q.1) (q.2 + q.1 - m)) fun q hq => by
    contrapose! hq
    simp only [Finset.mem_product, Finset.mem_Icc] at hq
    split_ifs <;> exact halfHeight_eq_zero _ _ (by omega)

section Closing

variable {L : ℕ} {R R' : ℤ → Colouring m}

/-- The left half of the closing web. -/
theorem closingHeight_left (R R' : ℤ → Colouring m) (p : Bool) {i : ℤ} (hi : i ≤ m) (j : ℤ) :
    closingHeight L R R' p (i, j) = halfHeight L R p i j := if_pos hi

/-- The right half of the closing web. -/
theorem closingHeight_right (h : IsLevels L R) (h' : IsLevels L R') (h₀ : R 0 = R' 0)
    (h₁ : R L = R' L) (p : Bool) {i : ℤ} (hi : m ≤ i) (j : ℤ) :
    closingHeight L R R' p (i, j) = halfHeight L R' p (2 * m - i) (j + i - m) := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [closingHeight_left _ _ _ le_rfl, h.halfHeight_middle h' h₀ h₁]
    congr 1 <;> ring
  · exact if_neg hi.not_ge

/-- **The closing web.**  The heights of the two pigments are a family. -/
theorem isHeightFamily_closingHeight (h : IsLevels L R) (h' : IsLevels L R') (h₀ : R 0 = R' 0)
    (h₁ : R L = R' L) : IsHeightFamily (∑ x, closingHeight L R R' (finTwoEquiv x))
      fun x => closingHeight L R R' (finTwoEquiv x) := by
  refine ⟨rfl, fun a s => ?_⟩
  suffices key : OneSide fun p => jump (closingHeight L R R' p) s by
    obtain ⟨ρ, hρ, hx⟩ := key
    exact sign_rule_of_side hρ (fun x => hx (finTwoEquiv x)) (jump_sum _ _ s).symm a
  obtain ⟨⟨i, j⟩, k⟩ := s
  have right := fun p {i} hi j => closingHeight_right h h' h₀ h₁ p (i := i) hi j
  rcases le_or_gt i m with hi | hi
  · fin_cases k
    · simpa [jump, leftBrick, rightBrick, closingHeight_left _ _ _ hi] using h.oneSide_zero hi j
    · simpa [jump, leftBrick, rightBrick, closingHeight_left _ _ _ hi,
        closingHeight_left _ _ _ (show i - 1 ≤ m by omega)] using IsLevels.oneSide_one R i j
    · simpa [jump, leftBrick, rightBrick, closingHeight_left _ _ _ hi,
        closingHeight_left _ _ _ (show i - 1 ≤ m by omega)] using h.oneSide_two hi j
  · have e : ∀ (p : Bool) (q : ℤ), closingHeight L R R' p (i - 1, q) =
        halfHeight L R' p (2 * m - i + 1) (q + i - 1 - m) := fun p q => by
      rw [right p (by omega)]
      congr 1 <;> ring
    fin_cases k
    · simpa [jump, leftBrick, rightBrick, right _ hi.le, show j - 1 + i - m = j + i - m - 1 by ring]
        using h'.oneSide_zero (show 2 * m - i ≤ m by omega) (j + i - m)
    · refine (h'.oneSide_two (show 2 * m - i + 1 ≤ m by omega) (j + i - 1 - m)).neg fun p => ?_
      simp [jump, leftBrick, rightBrick, right _ hi.le, e,
        show j + i - 1 - m + 1 = j + i - m by ring]
    · refine (IsLevels.oneSide_one (L := L) R' (2 * m - i + 1) (j + i - m)).neg fun p => ?_
      simp [jump, leftBrick, rightBrick, right _ hi.le, e,
        show j + 1 + i - 1 - m = j + i - m by ring]

/-- The heights of the closing web in the ladder. -/
theorem closingHeight_apply (R R' : ℤ → Colouring m) (p : Bool) {i j : ℤ} (hi : i ≤ m)
    (hj : 0 ≤ j) (hj' : j ≤ L) : closingHeight L R R' p (i, j) = leftCount (R j p) i := by
  rw [closingHeight_left _ _ _ hi, halfHeight, min_eq_left (by omega)]

/-- The colourings of the closing web in the ladder. -/
theorem levelColouring_closingHeight (R R' : ℤ → Colouring m) {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ L) :
    levelColouring m (fun x => closingHeight L R R' (finTwoEquiv x)) j = R j := by
  funext p s
  have h := leftCount_succ (R j p) s
  simp only [levelColouring, Equiv.apply_symm_apply]
  rw [closingHeight_apply _ _ _ (by omega) hj hj', closingHeight_apply _ _ _ (by omega) hj hj', h]
  cases R j p s <;> simp

/-- The closing web shows the ladder. -/
theorem shows_closingHeight {w : Rows m} (R R' : ℤ → Colouring m)
    (hR : ∀ j : ℕ, j ≤ w.length → wordAct Rung.act (w.drop j).reduceOption (some ℓ) =
      some (Colouring.labels (R j))) :
    Shows ℓ w (∑ x, closingHeight w.length R R' (finTwoEquiv x)) := by
  intro j hj
  refine ⟨_, hR j hj, fun i hi => ?_⟩
  have h := fun p => closingHeight_apply (L := w.length) R R' p (i := i) (j := j) (by omega)
    (by omega) (by omega)
  have h₀ := fun p => (closingHeight_apply (L := w.length) R R' p (i := 0) (j := 0) (by omega)
    le_rfl (by omega)).trans (leftCount_of_nonpos _ le_rfl)
  simp only [Fin.sum_univ_two, Finsupp.add_apply, h, h₀, add_zero, zero_add, leftCount,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => by simp) fun s _ => ?_
  rw [Colouring.labels_val, Colouring.number, Nat.cast_add]
  rfl

end Closing

/-- **Closing ladders.**  Coloured ladders with the same ends are shown by two webs with families of
heights that agree outside the ladders, which can have any number of rows. -/
theorem exists_closing {u v : List (Rung m)} {s t : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) u s)
    (ht : IsPath Colouring.fits Colouring.rungMove (some ℓ) v t) (h₀ : s.head? = t.head?)
    (h₁ : s.getLast? = t.getLast?) (n : ℕ) :
    ∃ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ) (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2),
      p.reduceOption = u ∧ q.reduceOption = v ∧ p.length = q.length ∧ n ≤ p.length ∧
        Shows ℓ p H₀ ∧ Shows ℓ q H ∧ AgreeOutside m p.length H₀ H ∧
          IsOutside m p.length b₀.1 b.1 ∧ rowPath b₀.1 p 0 = s ∧ rowPath b.1 q 0 = t := by
  have rows : ∀ (w : List (Rung m)) (k : ℕ), w.length ≤ k → ∃ p : Rows m,
      p.reduceOption = w ∧ p.length = k := fun w k hk =>
    ⟨w.map some ++ List.replicate (k - w.length) none, by simp [List.reduceOption],
      by simp [hk]⟩
  obtain ⟨p, rfl, hp⟩ := rows u (n + u.length + v.length) (by omega)
  obtain ⟨q, rfl, hq⟩ := rows v p.length (by omega)
  obtain ⟨R, a₁, a₂, a₃, a₄, a₅⟩ := exists_levels p hs 0
  obtain ⟨R', b₁, b₂, b₃, b₄, b₅⟩ := exists_levels q ht 0
  simp only [zero_add] at a₂ a₃ a₅ b₂ b₃ b₅
  have hR : IsLevels p.length R := ⟨fun j hj => Option.some_injective _ <|
    (a₁ j hj).symm.trans (a₁ 0 le_rfl), fun j hj => Option.some_injective _ <|
    (a₂ j hj).symm.trans (a₂ _ le_rfl), a₄⟩
  have hR' : IsLevels p.length R' := ⟨fun j hj => Option.some_injective _ <|
    (b₁ j hj).symm.trans (b₁ 0 le_rfl), fun j hj => Option.some_injective _ <|
    (b₂ j (by omega)).symm.trans (b₂ _ (by omega)), b₄⟩
  have e₀ : R' 0 = R 0 := Option.some_injective _ <|
    (b₁ 0 le_rfl).symm.trans (h₀.symm.trans (a₁ 0 le_rfl))
  have e₁ : R' p.length = R p.length := Option.some_injective _ <|
    (b₂ _ (by omega)).symm.trans (h₁.symm.trans (a₂ _ le_rfl))
  have out : IsOutside m p.length (fun x => closingHeight p.length R R (finTwoEquiv x))
      fun x => closingHeight p.length R' R (finTwoEquiv x) := fun x i j hij => by
    rcases le_or_gt i m with hi | hi
    · rw [closingHeight_left _ _ _ hi, closingHeight_left _ _ _ hi]
      obtain h | h | h | h : i ≤ 0 ∨ i = m ∨ j ≤ 0 ∨ p.length ≤ j := by omega
      · rw [halfHeight_eq_zero _ _ (Or.inl h), halfHeight_eq_zero _ _ (Or.inl h)]
      · rw [h, hR'.halfHeight_middle hR e₀ e₁]
      · rw [halfHeight, halfHeight, hR'.above j h, hR.above j h, e₀]
      · rw [halfHeight, halfHeight, hR'.below j h, hR.below j h, e₁]
    · rw [closingHeight_right hR hR rfl rfl _ hi.le, closingHeight_right hR' hR e₀ e₁ _ hi.le]
  refine ⟨p, q, _, _, ⟨_, isHeightFamily_closingHeight hR hR rfl rfl⟩,
    ⟨_, isHeightFamily_closingHeight hR' hR e₀ e₁⟩, rfl, rfl, hq.symm, by omega,
    shows_closingHeight R R a₃, by simpa only [hq] using shows_closingHeight (w := q) R' R b₃,
    fun i j hij => by simpa using congrArg₂ (· + ·) (out 0 i j hij) (out 1 i j hij), out,
    a₅ _ fun j hj hj' => levelColouring_closingHeight _ _ hj hj',
    b₅ _ fun j hj hj' => levelColouring_closingHeight _ _ hj (by omega)⟩

end FoamCat.Sl2
