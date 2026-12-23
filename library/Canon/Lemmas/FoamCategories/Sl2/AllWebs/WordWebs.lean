/-
Words of rows as webs on the whole plane.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Drawing
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Ladders
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.PlanePairs
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderStrips

/-!
# Words of rows as webs on the plane

The heights of a word of rows between two sequences of labels are those of a web on all bricks of
the plane. In every large square its rows are the given ones, with repeated levels above and below.
For a ladder this is the web of the ladder.

* `FoamCat.Sl2.AllWebs.isWeb_height`: **the web of a word of rows.**
* `FoamCat.Sl2.AllWebs.height_map_rungRow`: the heights of a ladder.
* `FoamCat.Sl2.AllWebs.isWeb_ladderWeb`: **the web of a ladder** is that of its rows.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {W : ℤ × ℤ → ℤ} {a : ℤ} {u : List Row} {h h' : Level} {ℓ ℓ' : Labels m}

/-! ### Rows of a web -/

/-- The rows of a web, one by one. -/
theorem hasRows_iff : HasRows W a u ↔
    ∀ (k : ℕ) (hk : k < u.length) (i : ℤ), W (i, a + k) = W (i, a + k + 1) + u[k] i := by
  induction u generalizing a with
  | nil => simp [HasRows]
  | cons r u ih =>
    rw [HasRows, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ (_ | k) hk i
      · simpa using h₁ i
      · have := h₂ k (by simpa using hk) i
        rw [List.getElem_cons_succ, Nat.cast_succ, ← add_assoc, add_right_comm a]
        exact this
    · refine fun h => ⟨fun i => ?_, fun k hk i => ?_⟩
      · have := h 0 (Nat.succ_pos _) i
        rwa [Nat.cast_zero, add_zero] at this
      · have := h (k + 1) (Nat.succ_lt_succ hk) i
        rwa [Nat.cast_succ, ← add_assoc, add_right_comm a] at this

/-- Repeated levels. -/
theorem hasRows_replicate {n : ℕ} (h : ∀ i j, a ≤ j → j < a + n → W (i, j) = W (i, j + 1)) :
    HasRows W a (List.replicate n 0) :=
  hasRows_iff.2 fun k hk i => by
    rw [List.length_replicate] at hk
    simpa using h i (a + k) (by omega) (by omega)

/-! ### The heights of a word of rows -/

/-- The heights at a level. -/
theorem height_natCast (h : Level) (u : List Row) (i : ℤ) (k : ℕ) :
    height h u (i, k) = h i + (u.drop k).sum i := by
  rw [height, Int.toNat_natCast]

/-- The heights at and above the last level. -/
theorem height_of_nonpos (h : Level) (u : List Row) (i : ℤ) {j : ℤ} (hj : j ≤ 0) :
    height h u (i, j) = h i + u.sum i := by
  rw [height, Int.toNat_of_nonpos hj, List.drop_zero]

/-- The heights at and below the first level. -/
theorem height_of_length_le (h : Level) (i : ℤ) {j : ℤ} (hj : u.length ≤ j) :
    height h u (i, j) = h i := by
  rw [height, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The rows of a word. -/
theorem hasRows_height (h : Level) (u : List Row) : HasRows (height h u) 0 u :=
  hasRows_iff.2 fun k hk i => by
    rw [zero_add, ← Nat.cast_succ, height_natCast, height_natCast, List.drop_eq_getElem_cons hk,
      List.sum_cons, Finsupp.add_apply]
    ring

/-- A level after a row. -/
theorem act_eq_some_iff {r : Row} {x : Option Level} : r.act x = some h' ↔
    ∃ h, x = some h ∧ IsRow r h ∧ h' = fun i => h i + r i := by
  rcases x with _ | h
  · simp [Row.act]
  · simp only [Row.act, Option.some.injEq, exists_eq_left']
    split_ifs with hr
    · simp [hr, eq_comm]
    · simp [hr]

/-- The level after a word of rows. -/
theorem eq_of_wordAct_eq (hu : wordAct Row.act u (some h) = some h') (i : ℤ) :
    h' i = h i + u.sum i := by
  induction u generalizing h' with
  | nil => simp [Option.some.inj hu]
  | cons r u ih =>
    obtain ⟨h₁, h₂, -, rfl⟩ := act_eq_some_iff.1 hu
    beta_reduce
    rw [ih h₂, List.sum_cons, Finsupp.add_apply]
    ring

/-- Each row fits to the level before. -/
theorem isRow_height (hu : wordAct Row.act u (some h) = some h') {k : ℕ} (hk : k < u.length) :
    IsRow u[k] fun i => height h u (i, k + 1) := by
  induction u generalizing h' k with
  | nil => simp at hk
  | cons r u ih =>
    obtain ⟨h₁, h₂, hr, -⟩ := act_eq_some_iff.1 hu
    cases k with
    | zero =>
      have e : h₁ = fun i => height h (r :: u) (i, (0 : ℕ) + 1) := funext fun i => by
        rw [eq_of_wordAct_eq h₂, ← Nat.cast_succ, height_natCast]
        rfl
      exact e ▸ hr
    | succ k =>
      have e : (fun i => height h u (i, k + 1)) =
          fun i => height h (r :: u) (i, (k + 1 : ℕ) + 1) := funext fun i => by
        rw [← Nat.cast_succ, ← Nat.cast_succ, height_natCast, height_natCast]
        rfl
      exact e ▸ ih h₂ (Nat.lt_of_succ_lt_succ hk)

/-- The heights of a word of rows have labels at most `2`, if its levels have. -/
theorem isPlaneWeb_height (hu : wordAct Row.act u (some h) = some h')
    (hh : ∀ i, (h i - h (i - 1)).natAbs ≤ 2) (hh' : ∀ i, (h' i - h' (i - 1)).natAbs ≤ 2) :
    IsPlaneWeb (height h u) := by
  intro s
  obtain ⟨⟨i, j⟩, hs⟩ : ∃ z, GlFoam.Brick.rightBrick s = z := ⟨_, rfl⟩
  rcases lt_or_ge j 0 with hj | hj
  · have e : ∀ i j, j ≤ 0 → height h u (i, j) = h' i := fun i j hj => by
      rw [height_of_nonpos _ _ _ hj, eq_of_wordAct_eq hu]
    have := hh' i
    rcases leftBrick_cases s with e' | e' | e' <;> rw [e', hs] <;> simp only <;>
      rw [e _ _ (by omega), e _ _ (by omega)] <;> simp [this]
  rcases le_or_gt (u.length : ℤ) j with hl | hl
  · have := hh i
    rcases leftBrick_cases s with e' | e' | e' <;> rw [e', hs] <;> simp only <;>
      rw [height_of_length_le _ _ (by omega), height_of_length_le _ _ (by omega)] <;> simp [this]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hk : k < u.length := by omega
    have h₀ := isRow_height hu hk i
    have h₁ := isRow_height hu hk (i - 1)
    have e := hasRows_iff.1 (hasRows_height h u) k hk
    simp only [zero_add] at e
    have e₁ := e i
    have e₂ := e (i - 1)
    rw [sub_add_cancel] at h₁
    beta_reduce at h₀ h₁
    rcases leftBrick_cases s with e' | e' | e' <;> rw [e', hs] <;> simp only <;> omega

/-- Far on both sides the heights do not change from level to level. -/
theorem exists_sum_drop_eq_zero (u : List Row) :
    ∃ r : ℕ, ∀ (i : ℤ) (k : ℕ), r < i.natAbs → (u.drop k).sum i = 0 := by
  induction u with
  | nil => exact ⟨0, fun i k _ => by simp⟩
  | cons s u ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨max r (s.support.sup Int.natAbs), fun i k hi => ?_⟩
    rw [max_lt_iff] at hi
    cases k with
    | zero =>
      have hs : s i = 0 := by
        by_contra hs
        have := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hs)
        omega
      rw [List.drop_zero, List.sum_cons, Finsupp.add_apply, hs, zero_add]
      exact hr i 0 hi.1
    | succ k => exact hr i k hi.1

/-- The sum of all labels. -/
theorem labelLevel_of_le (ℓ : Labels m) {i : ℤ} (hi : m ≤ i) :
    labelLevel ℓ i = (∑ s, (ℓ s : ℕ) : ℕ) := by
  rw [labelLevel, labelSum, Finset.filter_true_of_mem fun s _ => by omega]
  push_cast
  rfl

/-- **The web of a word of rows** between two sequences of labels. In every large square its rows
are the given ones, with repeated levels above and below, and outside it is straight. -/
theorem isWeb_height (hu : wordAct Row.act u (some (labelLevel ℓ)) = some (labelLevel ℓ')) :
    IsWeb ℓ ℓ' (height (labelLevel ℓ) u) ∧ ∃ r : ℕ, ∀ N ≥ r,
      (∀ p ∉ box N,
        height (labelLevel ℓ) u p = labelSum (if p.2 < 0 then ℓ' else ℓ) p.1.toNat) ∧
        ∃ p q : ℕ, p + u.length + q = 2 * N + 2 ∧ HasRows (height (labelLevel ℓ) u) (-(N + 1 : ℤ))
          (List.replicate p 0 ++ u ++ List.replicate q 0) := by
  obtain ⟨r, hr⟩ := exists_sum_drop_eq_zero u
  have hlab : ∀ (ℓ : Labels m) (i : ℤ), (labelLevel ℓ i - labelLevel ℓ (i - 1)).natAbs ≤ 2 :=
    fun ℓ i => by
      have := labelLevel_succ_le ℓ (i - 1)
      rw [sub_add_cancel] at this
      omega
  have hs : ∀ N ≥ max r u.length, ∀ p ∉ box N,
      height (labelLevel ℓ) u p = labelSum (if p.2 < 0 then ℓ' else ℓ) p.1.toNat := by
    rintro N hN ⟨i, j⟩ hp
    rw [mem_box] at hp
    by_cases hj : j < 0
    · rw [if_pos hj, height_of_nonpos _ _ _ hj.le, ← eq_of_wordAct_eq hu, labelLevel]
    · rw [if_neg hj]
      rcases le_or_gt (u.length : ℤ) j with hj' | hj'
      · rw [height_of_length_le _ _ hj', labelLevel]
      · rw [height, hr i _ (by omega), add_zero, labelLevel]
  refine ⟨⟨isPlaneWeb_height hu (hlab ℓ) (hlab ℓ'), ?_, _, hs _ le_rfl⟩, max r u.length,
    fun N hN => ⟨hs N hN, N + 1, N + 1 - u.length, by omega, hasRows_append.2
      ⟨hasRows_append.2 ⟨hasRows_replicate fun i j _ hj => ?_, ?_⟩,
        hasRows_replicate fun i j hj _ => ?_⟩⟩⟩
  · have := eq_of_wordAct_eq hu (max (r + 1) m)
    rw [show u.sum (max (r + 1) m : ℤ) = 0 from hr _ 0 (by omega), add_zero,
      labelLevel_of_le _ (le_max_right _ _), labelLevel_of_le _ (le_max_right _ _)] at this
    exact_mod_cast this.symm
  · push_cast at hj
    rw [height_of_nonpos _ _ _ (by omega), height_of_nonpos _ _ _ (by omega)]
  · convert hasRows_height (labelLevel ℓ) u using 1
    simp
  · simp only [List.length_append, List.length_replicate] at hj
    push_cast at hj
    rw [height_of_length_le _ _ (by omega), height_of_length_le _ _ (by omega)]

/-! ### Ladders -/

variable {w : Rows m}

/-- **The heights of a ladder** as a word of rows. -/
theorem height_map_rungRow (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') :
    height (labelLevel ℓ) (w.map fun o => o.elim 0 rungRow) = ladderWeb ℓ w := by
  have key : ∀ {w : Rows m} {ℓ' : Labels m}, wordAct Rung.act w.reduceOption (some ℓ) = some ℓ' →
      ∀ i, labelLevel ℓ' i = labelLevel ℓ i + (w.map fun o => o.elim 0 rungRow).sum i := by
    intro w
    induction w with
    | nil => exact fun h i => by simp [← Option.some.inj h]
    | cons r w ih =>
      intro ℓ' h i
      rcases r with _ | r
      · rw [List.map_cons, List.sum_cons, Option.elim_none, zero_add]
        exact ih h i
      · rw [List.reduceOption_cons_of_some, wordAct_cons] at h
        obtain ⟨ν, hν⟩ := exists_of_isSome_act (r := r) (by rw [h]; rfl)
        rw [hν] at h
        rw [labelLevel_act h, ih hν, List.map_cons, List.sum_cons, Finsupp.add_apply,
          Option.elim_some]
        ring
  funext ⟨i, j⟩
  have h := wordAct_drop_eq hw j.toNat
  rw [levelLabels, Int.toNat_natCast] at h
  rw [height, ← List.map_drop, ← key h, ladderWeb, levelLabels, labelLevel]

/-- **The web of a ladder** is that of its rows. In every large square its rows are those of the
ladder, with repeated levels above and below, and outside it is straight. -/
theorem isWeb_ladderWeb (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') :
    IsWeb ℓ ℓ' (ladderWeb ℓ w) ∧ ∃ r : ℕ, ∀ N ≥ r,
      (∀ p ∉ box N, ladderWeb ℓ w p = labelSum (if p.2 < 0 then ℓ' else ℓ) p.1.toNat) ∧
        ∃ p q : ℕ, p + w.length + q = 2 * N + 2 ∧ HasRows (ladderWeb ℓ w) (-(N + 1 : ℤ))
          (List.replicate p 0 ++ (w.map fun o => o.elim 0 rungRow) ++ List.replicate q 0) := by
  have hrows := hasRows_height (labelLevel ℓ) (w.map fun o => o.elim 0 rungRow)
  rw [height_map_rungRow hw] at hrows
  have hact := hrows.wordAct_eq (isPlaneWeb_ladderWeb hw)
  have h₁ : (fun i => ladderWeb ℓ w (i, 0 + ((w.map fun o => o.elim 0 rungRow).length : ℤ))) =
      labelLevel ℓ := funext fun i => by
    rw [ladderWeb, levelLabels_of_length_le (by simp), labelLevel]
  have h₂ : (fun i => ladderWeb ℓ w (i, 0)) = labelLevel ℓ' := funext fun i => by
    rw [ladderWeb, levelLabels_of_nonpos hw le_rfl, labelLevel]
  rw [h₁, h₂] at hact
  have h := isWeb_height hact
  rwa [height_map_rungRow hw, List.length_map] at h

end FoamCat.Sl2.AllWebs
