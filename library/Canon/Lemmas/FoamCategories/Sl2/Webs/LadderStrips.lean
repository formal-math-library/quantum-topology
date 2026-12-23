/-
Ladders in webs in a strip.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderMovies
import Canon.Lemmas.FoamCategories.Sl2.Webs.Translate

/-!
# Replacing a ladder in a web

A ladder in a web in a strip may be replaced by an isomorphic one, if it has rows enough.  If it is
the sum of two shifts of another ladder, then so is the web.

* `FoamCat.Sl2.isPlaneWeb_ladderWeb`: the web of a ladder.
* `FoamCat.Sl2.LadderIso.exists_stripIso`, `FoamCat.Sl2.SplitsTwo.exists_stripSplits`: the results.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ ℓ' : Labels m}
  {u v : List (Rung m)} {p q w : Rows m} {W W' : ℤ × ℤ → ℤ}

/-- The labels over each row of a ladder that exists. -/
theorem exists_wordAct_drop (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') (j : ℕ) :
    ∃ ν, wordAct Rung.act (w.drop j).reduceOption (some ℓ) = some ν := by
  induction w generalizing ℓ' j with
  | nil => exact ⟨ℓ, by simp⟩
  | cons r w ih =>
    cases j with
    | zero => exact ⟨ℓ', hw⟩
    | succ j =>
      cases r with
      | none => exact ih hw j
      | some r =>
        rw [List.reduceOption_cons_of_some, wordAct_cons] at hw
        obtain ⟨ν, hν⟩ := exists_of_isSome_act (r := r) (by rw [hw]; rfl)
        exact ih hν j

/-- The labels over the row `j` are those of the rungs below. -/
theorem wordAct_drop_eq (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') (j : ℕ) :
    wordAct Rung.act (w.drop j).reduceOption (some ℓ) = some (levelLabels ℓ w j) := by
  obtain ⟨ν, hν⟩ := exists_wordAct_drop hw j
  rw [levelLabels, Int.toNat_natCast, hν, Option.getD_some]

/-- The labels above a ladder. -/
theorem levelLabels_of_nonpos (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') {j : ℤ}
    (hj : j ≤ 0) : levelLabels ℓ w j = ℓ' := by
  rw [levelLabels, Int.toNat_of_nonpos hj, List.drop_zero, hw, Option.getD_some]

/-- The labels below a ladder. -/
theorem levelLabels_of_length_le {j : ℤ} (hj : w.length ≤ j) : levelLabels ℓ w j = ℓ := by
  rw [levelLabels, List.drop_eq_nil_of_le (by omega)]
  rfl

/-- Empty rows above and below a ladder. -/
theorem levelLabels_replicate (a b : ℕ) (j : ℤ) : levelLabels ℓ
    (List.replicate a none ++ w ++ List.replicate b none) j = levelLabels ℓ w (j - a) := by
  rw [levelLabels, levelLabels]
  congr 2
  rcases le_or_gt (a : ℤ) j with h | h
  · rw [List.append_assoc, List.drop_append, List.length_replicate, List.reduceOption_append,
      List.drop_replicate, List.reduceOption_replicate_none, List.nil_append, List.drop_append,
      List.reduceOption_append, List.drop_replicate, List.reduceOption_replicate_none,
      List.append_nil, show j.toNat - a = (j - a).toNat by omega]
  · rw [Int.toNat_of_nonpos (show j - a ≤ 0 by omega), List.drop_zero, List.append_assoc,
      List.drop_append, List.length_replicate, List.reduceOption_append, List.drop_replicate,
      List.reduceOption_replicate_none, List.nil_append, show j.toNat - a = 0 by omega,
      List.drop_zero, List.reduceOption_append, List.reduceOption_replicate_none, List.append_nil]

/-- The web of a ladder with empty rows above and below. -/
theorem ladderWeb_replicate (a b : ℕ) (i j : ℤ) : ladderWeb ℓ
    (List.replicate a none ++ w ++ List.replicate b none) (i, j) = ladderWeb ℓ w (i, j - a) := by
  rw [ladderWeb, ladderWeb, levelLabels_replicate]

/-- The height rises by the label of an upright. -/
theorem ladderWeb_succ (ℓ : Labels m) (w : Rows m) (i : Fin m) (j : ℤ) :
    ladderWeb ℓ w (i + 1, j) = ladderWeb ℓ w (i, j) + (levelLabels ℓ w j i : ℕ) := by
  have : ((i : ℕ) + 1 : ℤ).toNat = i + 1 := by omega
  rw [ladderWeb, ladderWeb, this, Int.toNat_natCast, labelSum_succ]

/-- The height on the left of a ladder is zero. -/
theorem ladderWeb_of_nonpos (ℓ : Labels m) (w : Rows m) {i : ℤ} (hi : i ≤ 0) (j : ℤ) :
    ladderWeb ℓ w (i, j) = 0 := by
  rw [ladderWeb, Int.toNat_of_nonpos hi, labelSum]
  simp

/-- The sum of all labels. -/
theorem labelSum_of_le (ℓ : Labels m) {i : ℕ} (hi : m ≤ i) : labelSum ℓ i = labelSum ℓ m := by
  rw [labelSum, labelSum]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The height on the right of a ladder is the sum of the labels. -/
theorem ladderWeb_of_le (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') {i : ℤ}
    (hi : m ≤ i) (j : ℤ) : ladderWeb ℓ w (i, j) = labelSum ℓ m := by
  rw [ladderWeb, labelSum_of_le _ (by omega)]
  have h := wordAct_drop_eq hw j.toNat
  have e : levelLabels ℓ w (j.toNat : ℤ) = levelLabels ℓ w j := by
    rw [levelLabels, levelLabels, Int.toNat_natCast]
  rw [← e]
  exact labelSum_wordAct h

/-- From row to row the height changes at one brick, by at most `2`. -/
theorem exists_ladderWeb_succ (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') (j : ℤ) :
    ∃ i₀ c : ℤ, |c| ≤ 2 ∧
      ∀ i, ladderWeb ℓ w (i, j) = ladderWeb ℓ w (i, j + 1) + if i = i₀ then c else 0 := by
  have same : levelLabels ℓ w j = levelLabels ℓ w (j + 1) → ∃ i₀ c : ℤ, |c| ≤ 2 ∧
      ∀ i, ladderWeb ℓ w (i, j) = ladderWeb ℓ w (i, j + 1) + if i = i₀ then c else 0 := fun h =>
    ⟨0, 0, by simp, fun i => by simp [ladderWeb, h]⟩
  rcases lt_or_ge j 0 with hj | hj
  · exact same ((levelLabels_of_nonpos hw hj.le).trans (levelLabels_of_nonpos hw (by omega)).symm)
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  rcases le_or_gt w.length j with hl | hl
  · exact same ((levelLabels_of_length_le (by omega)).trans
      (levelLabels_of_length_le (by omega)).symm)
  have h := wordAct_drop_eq hw j
  have h' := wordAct_drop_eq hw (j + 1)
  rw [List.drop_eq_getElem_cons hl] at h
  push_cast at h'
  cases hr : w[j] with
  | none =>
    rw [hr, List.reduceOption_cons_of_none, h'] at h
    exact same (Option.some_injective _ h).symm
  | some r =>
    rw [hr, List.reduceOption_cons_of_some, wordAct_cons, h'] at h
    refine ⟨(r.step.2 : ℕ) + 1, (r.step.1 : ℤ) * r.label, ?_, fun i => ?_⟩
    · rw [abs_mul]
      rcases Int.units_eq_one_or r.step.1 with e | e <;> cases r <;> simp [e, Rung.label]
    · rw [ladderWeb, ladderWeb, labelSum_act h]
      congr 1
      refine if_congr ?_ rfl rfl
      omega

/-- From column to column the height rises by at most `2`. -/
theorem ladderWeb_rise (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') (i j : ℤ) :
    ladderWeb ℓ w (i, j) ≤ ladderWeb ℓ w (i + 1, j) ∧
      ladderWeb ℓ w (i + 1, j) ≤ ladderWeb ℓ w (i, j) + 2 := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [ladderWeb_of_nonpos _ _ hi.le, ladderWeb_of_nonpos _ _ (by omega)]
    simp
  rcases le_or_gt (m : ℤ) i with hm | hm
  · rw [ladderWeb_of_le hw hm, ladderWeb_of_le hw (by omega)]
    simp
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have := ladderWeb_succ ℓ w ⟨i, by omega⟩ j
  have := (levelLabels ℓ w j ⟨i, by omega⟩).isLt
  simp only at *
  omega

/-- **The web of a ladder** has labels at most `2`. -/
theorem isPlaneWeb_ladderWeb (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') :
    IsPlaneWeb (ladderWeb ℓ w) := by
  have hstep := ladderWeb_rise hw
  intro s
  obtain ⟨⟨i, j⟩, h⟩ : ∃ z, rightBrick s = z := ⟨_, rfl⟩
  obtain ⟨i₀, c, hc, hj⟩ := exists_ladderWeb_succ hw j
  have h₁ := hj i
  have h₂ := hj (i - 1)
  have h₃ := hstep (i - 1) j
  have h₄ := hstep (i - 1) (j + 1)
  rw [sub_add_cancel] at h₃ h₄
  rw [abs_le] at hc
  rcases leftBrick_cases s with e | e | e <;> rw [e, h] <;> simp only
  · split_ifs at h₁ <;> omega
  · omega
  · split_ifs at h₁ h₂ <;> omega

/-- Two webs in a strip that show the ladders with the rows `p` and `q`, equally many, at the brick
`x`, and are the same elsewhere. -/
structure ShownAt (ℓ : Labels m) (p q : Rows m) (x : ℤ × ℤ) (W W' : ℤ × ℤ → ℤ) : Prop where
  /-- The ladders have equally many rows. -/
  length_eq : q.length = p.length
  /-- The ladders are shown. -/
  shows : ∃ c, ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ p.length →
    W (x + (i, j)) = c + ladderWeb ℓ p (i, j) ∧ W' (x + (i, j)) = c + ladderWeb ℓ q (i, j)
  /-- The webs are the same elsewhere. -/
  agree : ∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < p.length) → W' (x + (i, j)) = W (x + (i, j))

/-- Two ladders in all rows of a web can be drawn in equally many rows, with rows enough. -/
theorem exists_shownAt (hp : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ')
    (hq : wordAct Rung.act q.reduceOption (some ℓ) = some ℓ') {a b c : ℤ}
    (hW : ∀ i j : ℤ, 0 ≤ i → i ≤ m → W (i, j) = c + ladderWeb ℓ p (i, j - a) ∧
      W' (i, j) = c + ladderWeb ℓ q (i, j - b))
    (ho : ∀ z : ℤ × ℤ, z.1 ≤ 0 ∨ m ≤ z.1 → W' z = W z) (N : ℕ) : ∃ (p' q' : Rows m) (x : ℤ × ℤ),
      p'.reduceOption = p.reduceOption ∧ q'.reduceOption = q.reduceOption ∧ N ≤ p'.length ∧
        ShownAt ℓ p' q' x W W' := by
  have hred : ∀ (w : Rows m) (n n' : ℕ),
      (List.replicate n none ++ w ++ List.replicate n' none).reduceOption = w.reduceOption :=
    fun w n n' => by
      rw [List.reduceOption_append, List.reduceOption_append, List.reduceOption_replicate_none,
        List.reduceOption_replicate_none, List.nil_append, List.append_nil]
  refine ⟨List.replicate (a - b).toNat none ++ p ++ List.replicate
    (N + (b - a).toNat + q.length) none,
    List.replicate (b - a).toNat none ++ q ++ List.replicate (N + (a - b).toNat + p.length) none,
    (0, min a b), hred _ _ _, hred _ _ _, by simp; omega, by simp; omega,
    ⟨c, fun i j hi hi' _ _ => ?_⟩, fun i j hij => ?_⟩
  · rw [show ((0 : ℤ), min a b) + (i, j) = (i, min a b + j) by simp, ladderWeb_replicate,
      ladderWeb_replicate, (hW i _ hi hi').1, (hW i _ hi hi').2]
    constructor <;> congr 3 <;> omega
  · rw [show ((0 : ℤ), min a b) + (i, j) = (i, min a b + j) by simp]
    by_cases hi : 0 < i ∧ i < m
    · rw [(hW i _ hi.1.le hi.2.le).1, (hW i _ hi.1.le hi.2.le).2, ladderWeb, ladderWeb]
      congr 2
      rcases le_or_gt j 0 with hj | hj
      · rw [levelLabels_of_nonpos hp (by simp only; omega), levelLabels_of_nonpos hq
          (by simp only; omega)]
      · have hl : (a - b).toNat + p.length + (N + (b - a).toNat + q.length) ≤ j := by
          by_contra hl
          exact hij ⟨hi.1, hi.2, hj, by simp; omega⟩
        rw [levelLabels_of_length_le (by simp only; omega), levelLabels_of_length_le
          (by simp only; omega)]
    · exact ho _ (by simp only; omega)

/-- A closed web in which a ladder is seen shows it. -/
theorem shows_of_eq (hw : wordAct Rung.act w.reduceOption (some ℓ) = some ℓ') {H : ℤ × ℤ →₀ ℤ}
    {c : ℤ} (h : ∀ i j : ℕ, i ≤ m → j ≤ w.length → H (i, j) = c + ladderWeb ℓ w (i, j)) :
    Shows ℓ w H := fun j hj => ⟨_, wordAct_drop_eq hw j, fun i hi => by
  have h₀ := h 0 0 (Nat.zero_le _) (Nat.zero_le _)
  push_cast at h₀
  rw [h i j hi hj, h₀, ladderWeb_of_nonpos _ _ le_rfl, add_zero, ladderWeb, Int.toNat_natCast]
  rfl⟩

/-- A relation between closed webs that show two ladders, for the webs in a strip. -/
theorem exists_box_of_shownAt {P : Set (ℤ × ℤ) → (ℤ × ℤ →₀ ℤ) → (ℤ × ℤ →₀ ℤ) → Prop}
    (hP : ∀ {R R' H H'}, R ⊆ R' → P R H H' → P R' H H')
    (hm : ∀ v {R H H'}, P R H H' → P ((v + ·) '' R) (moveHeight v H) (moveHeight v H'))
    (h : ∀ H₀ H, DrawnIn ℓ u v p q H₀ H → P (ladderBricks m p.length) H₀ H)
    (hu : wordAct Rung.act u (some ℓ) = some ℓ') (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (hp : p.reduceOption = u) (hq : q.reduceOption = v) {x : ℤ × ℤ} (hW : ShownAt ℓ p q x W W') :
    ∃ N : ℕ, (∀ p ∉ box N, W' p = W p) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
      (∀ p ∈ box (N + 1), H p = c + W p) → (∀ p, H' p = H p + (W' p - W p)) → P (box N) H H' := by
  obtain ⟨c, hc⟩ := hW.shows
  have hin : ∀ {i j : ℤ}, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ p.length →
      (i, j) ∈ box (max m p.length) := fun h₁ h₂ h₃ h₄ => by
    rw [mem_box]
    simp only [Nat.cast_max]
    omega
  have key := exists_box_comp_add (P := P) hP (W := fun z => W (x + z)) (W' := fun z => W' (x + z))
    (-x) (hm _) ⟨max m p.length, fun ⟨i, j⟩ hz => hW.agree i j fun h => hz
      (hin h.1.le h.2.1.le h.2.2.1.le h.2.2.2.le), fun H H' d _ hH hH' => hP ?_ (h H H' ?_)⟩
  · simpa using key
  · rintro ⟨i, j⟩ ⟨h₁, h₂, h₃, h₄⟩
    exact hin h₁ h₂ h₃ h₄
  · have e : ∀ i j : ℕ, i ≤ m → j ≤ p.length → H (i, j) = d + c + ladderWeb ℓ p (i, j) ∧
        H' (i, j) = d + c + ladderWeb ℓ q (i, j) := fun i j hi hj => by
      obtain ⟨h₁, h₂⟩ := hc i j (by omega) (by omega) (by omega) (by omega)
      have h₃ := hH (i, j) (box_mono (Nat.le_succ _)
        (hin (by omega) (by omega) (by omega) (by omega)))
      have h₄ := hH' (i, j)
      omega
    exact ⟨hp, hq, hW.length_eq, shows_of_eq (hp ▸ hu) fun i j hi hj => (e i j hi hj).1,
      shows_of_eq (hq ▸ hv) fun i j hi hj => (e i j hi (hW.length_eq ▸ hj)).2, fun i j hij => by
        rw [hH', hW.agree i j hij, sub_self, add_zero]⟩

variable [FoamRelations m] (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
  (hu : wordAct Rung.act u (some ℓ) = some ℓ') (hv : wordAct Rung.act v (some ℓ) = some ℓ')
include hφ h0 hu hv

/-- **An isomorphic ladder** in a web, drawn in rows enough, gives an isomorphic web. -/
theorem LadderIso.exists_stripIso (h : LadderIso (some ℓ) u v) :
    ∃ N : ℕ, ∀ (p q : Rows m) (x : ℤ × ℤ) (W W' : ℤ × ℤ → ℤ), p.reduceOption = u →
      q.reduceOption = v → N ≤ p.length → ShownAt ℓ p q x W W' → StripIso φ W W' := by
  obtain ⟨N, hN⟩ := h.exists_webIso hφ h0
  exact ⟨N, fun p q x W W' hp hq hl hW => exists_box_of_shownAt (P := WebIso φ)
    (fun hR h => h.mono hR) (fun v _ _ _ h => h.moveHeight v) (fun H₀ H h => hN p q H₀ H h hl)
    hu hv hp hq hW⟩

/-- **If a ladder in a web is the sum of two shifts** of another one, then so is the web, given rows
enough. -/
theorem SplitsTwo.exists_stripSplits (h : SplitsTwo (some ℓ) u v) :
    ∃ N : ℕ, ∀ (p q : Rows m) (x : ℤ × ℤ) (W W' : ℤ × ℤ → ℤ), p.reduceOption = u →
      q.reduceOption = v → N ≤ p.length → ShownAt ℓ p q x W W' → StripSplits φ W W' := by
  obtain ⟨N, hN⟩ := h.exists_webSplits hφ h0
  exact ⟨N, fun p q x W W' hp hq hl hW => exists_box_of_shownAt (P := WebSplits φ)
    (fun hR h => h.mono hR) (fun v _ _ _ h => h.moveHeight v) (fun H₀ H h => hN p q H₀ H h hl)
    hu hv hp hq hW⟩

end FoamCat.Sl2
