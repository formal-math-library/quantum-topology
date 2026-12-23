/-
The configurations of two points at a splitting vertex, by their order.
-/
import Canon.Lemmas.CategoryTheory.BraidSlideExchange
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingPairing
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingSlots

/-!
# Two points in the order of a splitting vertex

The points of the hexagons have keys in the order of their ranks, and so has an end that stands on
the middle of a leg, at the edge of this middle. Two keys give a configuration of two points
(`SplittingVertex.slotOf`), in which the moves of a visit beside a standing end are chains of
moves. Chords that do not interleave give squares of their moves, and so does a chord with the step
from the standing position of a leg onto its middle.

## Main results

* `FusionTheory.SplittingVertex.squareOK_of_noCross`,
  `FusionTheory.SplittingVertex.squareOK_restKey_left`,
  `FusionTheory.SplittingVertex.squareOK_restKey_right`: the squares.
* `FusionTheory.SplittingVertex.Visit.eqToHom_comp_besideHom`,
  `FusionTheory.SplittingVertex.Visit.swapPair_comp_besideHom`: a visit beside a standing end as
  a chain of moves.
-/

open CategoryTheory MonoidalCategory BraidSlide

universe u

namespace FusionTheory

namespace SplittingVertex

/-- The key of a point: its rank, the indices shifted by one. -/
def Stop.key (x : Stop) : ℕ ×ₗ ℕ := toLex (x.side, x.index + 1)

/-- The key of an end that stands on a leg: before the middles of the two legs, after that of the
root. -/
def restKey : Leg → ℕ ×ₗ ℕ
  | .root => toLex (6, 0)
  | .fst => toLex (3, 0)
  | .snd => toLex (1, 0)

/-- The gap of a key. -/
def keyGap (k : ℕ ×ₗ ℕ) : ℕ :=
  if (ofLex k).1 = 0 then 2 else if (ofLex k).1 ≤ 2 then 1 else 0

/-- The configuration of two points with given keys: the greater one is on the left. -/
def slotOf (x y : ℕ ×ₗ ℕ) : Slot := gapSlot (keyGap x) (keyGap y) (decide (x < y))

/-- A greater key lies in an earlier or equal gap. -/
theorem keyGap_antitone {x y : ℕ ×ₗ ℕ} (h : x ≤ y) : keyGap y ≤ keyGap x := by
  have h' : (ofLex x).1 ≤ (ofLex y).1 := by
    rcases Prod.Lex.le_iff.1 h with h | h <;> omega
  unfold keyGap
  split_ifs <;> omega

/-- The gap of the first point does not depend on the second point. -/
theorem gapFirst_slotOf (x y y' : ℕ ×ₗ ℕ) :
    (slotOf x y).gapFirst = (slotOf x y').gapFirst := by
  simp [slotOf, gapFirst_gapSlot]

/-- The gap of the second point does not depend on the first point. -/
theorem gapSecond_slotOf (x x' y : ℕ ×ₗ ℕ) :
    (slotOf x y).gapSecond = (slotOf x' y).gapSecond := by
  simp [slotOf, gapSecond_gapSlot]

/-- The second point is before the first exactly when the first key is smaller. -/
theorem secondBefore_slotOf (x y : ℕ ×ₗ ℕ) : (slotOf x y).secondBefore = decide (x < y) := by
  rw [slotOf, secondBefore_gapSlot]
  rcases lt_or_ge x y with h | h
  · have := keyGap_antitone h.le
    simp [h, Nat.lt_or_eq_of_le this]
  · have := keyGap_antitone h
    simp [h.not_gt, this]

/-- Exchanging two points with different keys swaps their configuration. -/
theorem swap_slotOf {x y : ℕ ×ₗ ℕ} (h : x ≠ y) : (slotOf x y).swap = slotOf y x := by
  rw [slotOf, slotOf, swap_gapSlot]
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.asymm]

/-- No point has the key of a standing end. -/
theorem Stop.key_ne_restKey (x : Stop) (l : Leg) : x.key ≠ restKey l := by
  intro h
  have := congrArg (fun k => (ofLex k).2) h
  cases l <;> simp [Stop.key, restKey] at this

/-- Keys are ordered as the ranks are. -/
theorem Stop.key_lt_key_iff {x y : Stop} : x.key < y.key ↔ x.rank < y.rank := by
  simp [Stop.key, Stop.rank, Prod.Lex.toLex_lt_toLex]

/-- A point is determined by its key. -/
theorem Stop.key_injective : Function.Injective Stop.key := fun _ _ h =>
  Stop.rank_injective (le_antisymm (not_lt.1 fun h' => (Stop.key_lt_key_iff.2 h').ne h.symm)
    (not_lt.1 fun h' => (Stop.key_lt_key_iff.2 h').ne h))

/-- A standing end and a point are in the configuration of their keys. -/
theorem standSlot_eq (d : Leg) (x : Stop) :
    standSlot d (gap x.pos) = slotOf (restKey d) x.key := by
  rcases x with ⟨(_ | _ | _), (_ | _), i⟩ <;> cases d <;>
    simp [slotOf, keyGap, Stop.key, Stop.side, Stop.pos, gap, restKey, standSlot, absorbSlot,
      gapSlot, Prod.Lex.toLex_lt_toLex]

/-- Off the middle of a leg its standing position and its middle compare alike. -/
theorem restKey_compare {x : Stop} {l : Leg} (h : x.corner = false → x.leg ≠ l) (i : ℕ) :
    (restKey l < x.key ↔ (⟨l, false, i⟩ : Stop).key < x.key) ∧
      (x.key < restKey l ↔ x.key < (⟨l, false, i⟩ : Stop).key) := by
  rcases x with ⟨(_ | _ | _), (_ | _), j⟩ <;> cases l <;>
    simp_all [Stop.key, Stop.side, restKey, Prod.Lex.toLex_lt_toLex]

/-- A standing end lies in the gap of the points on its leg. -/
theorem keyGap_restKey (l : Leg) (i : ℕ) :
    keyGap (restKey l) = keyGap (⟨l, false, i⟩ : Stop).key := by
  cases l <;> rfl

/-- Beside a point off the middle of a leg an end may stand or be on the middle. -/
theorem slotOf_restKey_left {x : Stop} {l : Leg} (h : x.corner = false → x.leg ≠ l) (i : ℕ) :
    slotOf (restKey l) x.key = slotOf (⟨l, false, i⟩ : Stop).key x.key := by
  simp only [slotOf, keyGap_restKey l i, decide_eq_decide.2 (restKey_compare h i).1]

/-- Beside a point off the middle of a leg an end may stand or be on the middle. -/
theorem slotOf_restKey_right {x : Stop} {l : Leg} (h : x.corner = false → x.leg ≠ l) (i : ℕ) :
    slotOf x.key (⟨l, false, i⟩ : Stop).key = slotOf x.key (restKey l) := by
  simp only [slotOf, keyGap_restKey l i, decide_eq_decide.2 (restKey_compare h i).2]

/-! ### Squares -/

/-- The link of a chord in the keys. -/
abbrev Chord.link (c : Chord) : Bool × (ℕ ×ₗ ℕ) × (ℕ ×ₗ ℕ) := (c.over, c.src.key, c.tgt.key)

/-- Two intervals with equal linking on both ends separate in one of two ways. -/
theorem separate_or_separate {α : Type*} [LinearOrder α] {a a' b b' : α}
    (h₂ : b ≠ a') (h₄ : b' ≠ a')
    (h : (a < b ↔ b < a') ↔ (a < b' ↔ b' < a')) :
    ((a < b ↔ a < b') ∧ (a' < b ↔ a' < b')) ∨ ((a < b ↔ a' < b) ∧ (a < b' ↔ a' < b')) := by
  grind

/-- Chords that do not interleave form squares. -/
theorem squareOK_of_noCross {c c' : Chord} (h : c.NoCross c') :
    SquareOK slotOf c.link c'.link := by
  by_cases ho : c.over = c'.over
  · obtain ⟨⟨h₁, h₂, h₃, h₄⟩, hn⟩ := h ho
    simp only [← Stop.key_lt_key_iff] at hn
    refine Or.inr ?_
    simp only [secondBefore_slotOf, decide_eq_decide]
    exact separate_or_separate (Stop.key_injective.ne fun e => h₃ (by rw [e]))
      (Stop.key_injective.ne fun e => h₄ (by rw [e])) hn
  · exact Or.inl ho

/-- The step between the standing position and the middle of a leg, of the first point, forms
squares with the chords of the second that meet this middle in the other sense only. -/
theorem squareOK_restKey_left {c : Chord} {l : Leg} {σ : Bool} (i : ℕ)
    (h₁ : c.src.corner = false → c.src.leg = l → σ ≠ c.over)
    (h₂ : c.tgt.corner = false → c.tgt.leg = l → σ ≠ c.over) :
    SquareOK slotOf (σ, restKey l, (⟨l, false, i⟩ : Stop).key) c.link ∧
      SquareOK slotOf (σ, (⟨l, false, i⟩ : Stop).key, restKey l) c.link := by
  by_cases hσ : σ = c.over
  · have e₁ := (restKey_compare (fun hc hl => h₁ hc hl hσ) i).1
    have e₂ := (restKey_compare (fun hc hl => h₂ hc hl hσ) i).1
    constructor <;> refine Or.inr (Or.inr ?_) <;>
      simp only [secondBefore_slotOf, decide_eq_decide]
    exacts [⟨e₁, e₂⟩, ⟨e₁.symm, e₂.symm⟩]
  · exact ⟨Or.inl hσ, Or.inl hσ⟩

/-- The same with the step that of the second point. -/
theorem squareOK_restKey_right {c : Chord} {l : Leg} {ρ : Bool} (i : ℕ)
    (h₁ : c.src.corner = false → c.src.leg = l → ρ ≠ c.over)
    (h₂ : c.tgt.corner = false → c.tgt.leg = l → ρ ≠ c.over) :
    SquareOK slotOf c.link (ρ, restKey l, (⟨l, false, i⟩ : Stop).key) ∧
      SquareOK slotOf c.link (ρ, (⟨l, false, i⟩ : Stop).key, restKey l) := by
  by_cases hρ : ρ = c.over
  · have e₁ := (restKey_compare (fun hc hl => h₁ hc hl hρ) i).2
    have e₂ := (restKey_compare (fun hc hl => h₂ hc hl hρ) i).2
    constructor <;> refine Or.inr (Or.inl ?_) <;>
      simp only [secondBefore_slotOf, decide_eq_decide]
    exacts [⟨e₁, e₂⟩, ⟨e₁.symm, e₂.symm⟩]
  · exact ⟨Or.inl fun h => hρ h.symm, Or.inl fun h => hρ h.symm⟩

/-! ### Visits as chains -/

/-- The chain of a visit in the keys. -/
def Visit.links {x z : Stop} (v : Visit x z) : List (Bool × (ℕ ×ₗ ℕ)) :=
  v.chords.map fun c => (c.over, c.tgt.key)

/-- The chain of a visit leads from the key of its start to that of its end. -/
theorem Visit.chainEnd_links : ∀ {x z : Stop} (v : Visit x z), chainEnd x.key v.links = z.key
  | _, _, .nil _ => rfl
  | _, _, .cons _ v => v.chainEnd_links

/-- The links of a visit are those of its chords. -/
theorem Visit.exists_of_mem_links : ∀ {x z : Stop} (v : Visit x z) {y : _},
    y ∈ BraidSlide.links x.key v.links → ∃ c ∈ v.chords, y = c.link
  | _, _, .nil _, _, h => by simp [Visit.links, Visit.chords, BraidSlide.links] at h
  | _, _, .cons c v, y, h => by
    simp only [Visit.links, Visit.chords, List.map_cons, BraidSlide.links, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨c, List.mem_cons_self .., rfl⟩
    · obtain ⟨c', hc', rfl⟩ := v.exists_of_mem_links h
      exact ⟨c', List.mem_cons_of_mem _ hc', rfl⟩

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The moves of a visit beside a standing end are a chain of the second point. -/
theorem Visit.eqToHom_comp_besideHom (s t : M) (d : Leg) (F : Frame M) :
    ∀ {x z : Stop} (v : Visit x z) (h : standWord T s t F (slotOf (restKey d) x.key) = _)
      (h' : standWord T s t F (slotOf (restKey d) (chainEnd x.key v.links)) = _),
      letI := B.braidedCategory
      eqToHom h ≫ (v.besideHom B s t d F).hom =
        (chainSecond (simpleObj T s) (simpleObj T t)
          [simpleObj T (F .fst), simpleObj T (F .snd)] slotOf (restKey d) x.key v.links).hom ≫
            eqToHom h'
  | _, _, .nil _, h, h' => by
    let _ := B.braidedCategory
    change eqToHom h ≫ 𝟙 _ = 𝟙 _ ≫ eqToHom h'
    rw [Category.comp_id, Category.id_comp]
    rfl
  | _, _, .cons c v, h, h' => by
    let _ := B.braidedCategory
    change eqToHom h ≫ (moveSecond _ _ _ _ _ _ _).hom ≫ (v.besideHom B s t d F).hom =
      ((moveSecond _ _ _ _ _ _ _).hom ≫ (chainSecond _ _ _ slotOf _ c.tgt.key v.links).hom) ≫
        eqToHom h'
    rw [moveSecond_congr _ _ _ _ _ (standSlot_eq d c.src) (standSlot_eq d c.tgt)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg₂ (· ≫ ·) rfl (v.eqToHom_comp_besideHom s t d F _ _)

/-- The moves of a visit beside a standing end are a chain of the first point, with the names
exchanged. -/
theorem Visit.swapPair_comp_besideHom (s t : M) (d : Leg) (F : Frame M) :
    ∀ {x z : Stop} (v : Visit x z) (h : standWord T t s F (slotOf x.key (restKey d)).swap = _)
      (h' : standWord T t s F (slotOf (chainEnd x.key v.links) (restKey d)).swap = _),
      letI := B.braidedCategory
      (swapPair (simpleObj T s) (simpleObj T t) (slotOf x.key (restKey d))
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
        eqToHom h ≫ (v.besideHom B t s d F).hom =
      (chainFirst (simpleObj T s) (simpleObj T t)
          [simpleObj T (F .fst), simpleObj T (F .snd)] slotOf x.key v.links (restKey d)).hom ≫
        (swapPair (simpleObj T s) (simpleObj T t) (slotOf (chainEnd x.key v.links) (restKey d))
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫ eqToHom h'
  | _, _, .nil _, h, h' => by
    let _ := B.braidedCategory
    change _ ≫ eqToHom h ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ eqToHom h'
    rw [Category.comp_id, Category.id_comp]
    rfl
  | _, _, .cons c v, h, h' => by
    let _ := B.braidedCategory
    have e : ∀ y : Stop, standSlot d (gap y.pos) = (slotOf y.key (restKey d)).swap := fun y =>
      (standSlot_eq d y).trans (swap_slotOf (y.key_ne_restKey d)).symm
    change _ ≫ eqToHom h ≫ (moveSecond _ _ _ _ _ _ _).hom ≫ (v.besideHom B t s d F).hom =
      ((moveFirst _ _ _ _ _ _ _).hom ≫ (chainFirst _ _ _ slotOf c.tgt.key v.links _).hom) ≫
        (swapPair _ _ (slotOf (chainEnd c.tgt.key v.links) (restKey d)) _).hom ≫ eqToHom h'
    rw [moveSecond_congr _ _ _ _ _ (e c.src) (e c.tgt)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← moveFirst_swap, Category.assoc]
    exact congrArg₂ (· ≫ ·) rfl (v.swapPair_comp_besideHom s t d F _ _)

end SplittingVertex

end FusionTheory
