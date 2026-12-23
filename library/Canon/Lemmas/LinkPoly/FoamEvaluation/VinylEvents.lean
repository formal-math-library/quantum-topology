/-
The events of two colours at the levels of a coloured web of a word.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventGauge
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylLevels
import Mathlib.Data.List.Flatten
import Mathlib.Data.Finset.Prod

/-!
# Events of two colours

In the web of a word with colours at its levels a thick edge is positive for the colours `i`, `j`
at an end at which its strands have `j` at the left and `i` at the right position.  Its merge
point, above, is then the down of a reference and its split point, below, an up.  The events are
ordered by the number of the strand of colour `i` among those of that colour and then along the
level, so that the order does not change when distant letters change places.  Letters carry
labels, and a point is named by a label and by whether it is the split point.

* `GlFoam.Vinyl.IsPositiveAt`, `GlFoam.Vinyl.strandRank`.
* `GlFoam.Vinyl.rankEvents`, `GlFoam.Vinyl.levelEvents`, `GlFoam.Vinyl.choiceGauge`.
* `GlFoam.Vinyl.eventExcess_levelEvents`: they balance in a closed web.
* `GlFoam.Vinyl.levelEvents_insert`: a change of a segment that adds one pair of events.
-/

namespace GlFoam

namespace Vinyl

variable {k : ℕ} {C α : Type*} [DecidableEq C] (i j : C)

/-- The strands of the letter `a` have `j` at the left and `i` at the right position. -/
def IsPositiveAt (a : ℕ) (y : Fin k → C) : Prop :=
  ∃ h : a + 1 < k, y ⟨a, by omega⟩ = j ∧ y ⟨a + 1, h⟩ = i

instance (a : ℕ) (y : Fin k → C) : Decidable (IsPositiveAt i j a y) :=
  inferInstanceAs (Decidable (∃ _ : a + 1 < k, _))

/-- The number of strands of colour `i` before the right position of the letter `a`. -/
def strandRank (a : ℕ) (y : Fin k → C) : ℕ :=
  (Finset.univ.filter fun p : Fin k => (p : ℕ) < a + 1 ∧ y p = i).card

/-- The events of the `r`th strand of colour `i` at one letter between two levels. -/
def letterEvents (r : ℕ) (x : ℕ × α) (y z : Fin k → C) : List (Bool × α × Bool) :=
  (if IsPositiveAt i j x.1 y ∧ strandRank i x.1 y = r then [(false, x.2, false)] else []) ++
    if IsPositiveAt i j x.1 z ∧ strandRank i x.1 z = r then [(true, x.2, true)] else []

/-- The events of the `r`th strand of colour `i` along labelled letters. -/
def rankEvents (r : ℕ) : List (ℕ × α) → (Fin k → C) → List Bool → List (Bool × α × Bool)
  | [], _, _ => []
  | x :: L, y, bs =>
    letterEvents i j r x y (crossLevel x.1 (bs.headD false) y) ++
      rankEvents r L (crossLevel x.1 (bs.headD false) y) bs.tail

/-- The events of `i` and `j`: strand after strand. -/
def levelEvents (L : List (ℕ × α)) (y : Fin k → C) (bs : List Bool) : List (Bool × α × Bool) :=
  (List.range k).flatMap fun r => rankEvents i j r L y bs

/-- The gauge of the events: their gauge with the number of the references added. -/
def choiceGauge (L : List (ℕ × α)) (y : Fin k → C) (bs : List Bool) : ℤ :=
  eventGauge 0 (levelEvents i j L y bs) + (eventPoints true (levelEvents i j L y bs)).length

/-- The events of a concatenated word are those of the parts, the second at the bottom of the first.
-/
theorem rankEvents_append (r : ℕ) : ∀ (A B : List (ℕ × α)) (y : Fin k → C) (bs bs' : List Bool),
    bs.length = A.length →
      rankEvents i j r (A ++ B) y (bs ++ bs') = rankEvents i j r A y bs ++
        rankEvents i j r B (bottomLevel (A.map Prod.fst) y bs) bs'
  | [], B, y, bs, bs', h => by
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 h
    rfl
  | x :: A, B, y, [], bs', h => by simp at h
  | x :: A, B, y, b :: bs, bs', h => by
    simp only [List.cons_append, rankEvents, List.headD_cons, List.tail_cons, List.map_cons,
      bottomLevel, rankEvents_append r A B _ bs bs' (Nat.succ.inj h), List.append_assoc]

omit [DecidableEq C] in
/-- The bottom level of a concatenated word is computed part by part. -/
theorem bottomLevel_append : ∀ (v w : List ℕ) (y : Fin k → C) (bs bs' : List Bool),
    bs.length = v.length →
      bottomLevel (v ++ w) y (bs ++ bs') = bottomLevel w (bottomLevel v y bs) bs'
  | [], w, y, bs, bs', h => by
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 h
    rfl
  | a :: v, w, y, [], bs', h => by simp at h
  | a :: v, w, y, b :: bs, bs', h => by
    simp only [List.cons_append, bottomLevel, List.headD_cons, List.tail_cons,
      bottomLevel_append v w _ bs bs' (Nat.succ.inj h)]

/-- A strand rank is below the number of strands. -/
theorem strandRank_lt {a : ℕ} {y : Fin k → C} (h : IsPositiveAt i j a y) (hij : i ≠ j) :
    strandRank i a y < k := by
  obtain ⟨ha, hj, -⟩ := h
  refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.subset_univ _, fun e => ?_⟩)) (Finset.card_fin k).le
  have := (Finset.mem_filter.1 (e ▸ Finset.mem_univ (⟨a, by omega⟩ : Fin k))).2.2
  exact hij (this.symm.trans hj)

/-- The pairs of strands with `j` at the left and `i` at the right. -/
def invertedPairs (y : Fin k → C) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ y p.1 = j ∧ y p.2 = i

/-- Crossing at a letter changes the inverted pairs at the letter only. -/
theorem card_invertedPairs_crossLevel (a : ℕ) (b : Bool) (y : Fin k → C) :
    ((invertedPairs i j (crossLevel a b y)).card : ℤ) -
        (if IsPositiveAt i j a (crossLevel a b y) then 1 else 0) =
      (invertedPairs i j y).card - if IsPositiveAt i j a y then 1 else 0 := by
  by_cases h : a + 1 < k ∧ b = true
  swap
  · have : crossLevel a b y = y := by
      unfold crossLevel
      split_ifs with h₁ h₂
      exacts [absurd ⟨h₁, h₂⟩ h, rfl, rfl]
    rw [this]
  obtain ⟨ha, rfl⟩ := h
  set p : Fin k := ⟨a, by omega⟩
  set q : Fin k := ⟨a + 1, ha⟩
  have hcard : ∀ z : Fin k → C, ((invertedPairs i j z).card : ℤ) -
      (if IsPositiveAt i j a z then 1 else 0) = ((invertedPairs i j z).erase (p, q)).card := by
    intro z
    have hmem : (p, q) ∈ invertedPairs i j z ↔ IsPositiveAt i j a z := by
      refine ⟨fun hm => ?_, fun ⟨_, h₁, h₂⟩ => ?_⟩
      · obtain ⟨-, -, h₁, h₂⟩ := Finset.mem_filter.1 hm
        exact ⟨ha, h₁, h₂⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self a, h₁, h₂⟩
    by_cases hz : IsPositiveAt i j a z
    · rw [if_pos hz, Finset.card_erase_of_mem (hmem.2 hz)]
      have := Finset.card_pos.2 ⟨_, hmem.2 hz⟩
      omega
    · rw [if_neg hz, Finset.erase_eq_of_notMem (mt hmem.1 hz), sub_zero]
  rw [hcard, hcard, show crossLevel a true y = y ∘ Equiv.swap p q by simp [crossLevel, ha, p, q]]
  congr 1
  have key : ∀ z : Fin k → C, ∀ x ∈ (invertedPairs i j (z ∘ Equiv.swap p q)).erase (p, q),
      (Equiv.swap p q x.1, Equiv.swap p q x.2) ∈ (invertedPairs i j z).erase (p, q) := by
    intro z x hx
    simp only [invertedPairs, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, ne_eq, Prod.ext_iff] at hx ⊢
    obtain ⟨hne, hlt, h₁, h₂⟩ := hx
    refine ⟨?_, ?_, h₁, h₂⟩
    · rintro ⟨e₁, e₂⟩
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e₁
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e₂
      rw [e₁, e₂] at hlt
      simp [p, q, Fin.lt_def] at hlt
    · simp only [Equiv.swap_apply_def, Fin.lt_def, p, q, Fin.ext_iff, apply_ite Fin.val]
        at hne hlt ⊢
      split_ifs at hlt ⊢ <;> omega
  refine Finset.card_bij' (fun x _ => (Equiv.swap p q x.1, Equiv.swap p q x.2))
    (fun x _ => (Equiv.swap p q x.1, Equiv.swap p q x.2)) (key y) ?_ (fun x _ => by simp)
    fun x _ => by simp
  intro x hx
  refine key (y ∘ Equiv.swap p q) x ?_
  have e : (y ∘ Equiv.swap p q) ∘ Equiv.swap p q = y := funext fun s => by simp
  rwa [e]

/-- The excess of concatenated lists is the sum of their excesses. -/
theorem eventExcess_flatMap_range (f : ℕ → List (Bool × α × Bool)) (n : ℕ) :
    eventExcess ((List.range n).flatMap f) = ∑ r ∈ Finset.range n, eventExcess (f r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.range_succ, List.flatMap_append, eventExcess_append, Finset.sum_range_succ, ih]

/-- The excess of the events is the change of the number of inverted pairs. -/
theorem eventExcess_levelEvents (hij : i ≠ j) : ∀ (L : List (ℕ × α)) (y : Fin k → C)
    (bs : List Bool), eventExcess (levelEvents i j L y bs) =
      (invertedPairs i j (bottomLevel (L.map Prod.fst) y bs)).card - (invertedPairs i j y).card
  | [], y, bs => by
    simp only [levelEvents, rankEvents, eventExcess_flatMap_range, List.map_nil, bottomLevel,
      sub_self]
    exact Finset.sum_eq_zero fun r _ => rfl
  | x :: L, y, bs => by
    set z := crossLevel x.1 (bs.headD false) y with hz
    have ih := eventExcess_levelEvents hij L z bs.tail
    have hl : ∑ r ∈ Finset.range k, eventExcess (letterEvents i j r x y z) =
        (if IsPositiveAt i j x.1 z then 1 else 0) - if IsPositiveAt i j x.1 y then 1 else 0 := by
      have one : ∀ w : Fin k → C, ∑ r ∈ Finset.range k,
          (if IsPositiveAt i j x.1 w ∧ strandRank i x.1 w = r then (1 : ℤ) else 0) =
            if IsPositiveAt i j x.1 w then 1 else 0 := by
        intro w
        by_cases hw : IsPositiveAt i j x.1 w
        · simp [hw, Finset.sum_ite_eq, strandRank_lt i j hw hij]
        · simp [hw]
      rw [← one z, ← one y, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [letterEvents, eventExcess_append]
      split_ifs <;> simp [eventExcess, eventPoints]
    have hx := card_invertedPairs_crossLevel i j x.1 (bs.headD false) y
    rw [← hz] at hx
    simp only [levelEvents, eventExcess_flatMap_range, rankEvents, eventExcess_append,
      Finset.sum_add_distrib, List.map_cons, bottomLevel] at ih ⊢
    rw [← hz, hl, ih]
    omega

/-- The events of a closed web balance. -/
theorem length_eventPoints_levelEvents (hij : i ≠ j) {L : List (ℕ × α)} {y : Fin k → C}
    {bs : List Bool} (h : bottomLevel (L.map Prod.fst) y bs = y) :
    (eventPoints true (levelEvents i j L y bs)).length =
      (eventPoints false (levelEvents i j L y bs)).length := by
  have := eventExcess_levelEvents i j hij L y bs
  rw [h, sub_self, eventExcess] at this
  omega

variable {β : Type*} (ρ : α × Bool → β × Bool)

/-- The events with their points renamed. -/
def mapEvents (l : List (Bool × α × Bool)) : List (Bool × β × Bool) :=
  l.map fun e => (e.1, ρ e.2)

/-- **Insertion.**  If in every strand the events of the new segment are those of the old one
renamed, but for one pair at one strand, the same holds for the events of the whole web. -/
theorem levelEvents_insert {A B : List (ℕ × α)} {A' B' : List (ℕ × β)} {S : List (ℕ × α)}
    {S' : List (ℕ × β)} {y : Fin k → C} {bA bS bS' bB : List Bool}
    (hA : bA.length = A.length) (hA' : A'.map Prod.fst = A.map Prod.fst)
    (hAev : ∀ r, rankEvents i j r A' y bA = mapEvents ρ (rankEvents i j r A y bA))
    (hS : bS.length = S.length) (hS' : bS'.length = S'.length)
    (hlevel : ∀ z : Fin k → C, z = bottomLevel (A.map Prod.fst) y bA →
      bottomLevel (S'.map Prod.fst) z bS' = bottomLevel (S.map Prod.fst) z bS)
    (hBev : ∀ r (z : Fin k → C),
      rankEvents i j r B' z bB = mapEvents ρ (rankEvents i j r B z bB))
    {r₀ : ℕ} (hr₀ : r₀ < k) (pair : List (Bool × β × Bool))
    (hother : ∀ r (z : Fin k → C), r ≠ r₀ → z = bottomLevel (A.map Prod.fst) y bA →
      rankEvents i j r S' z bS' = mapEvents ρ (rankEvents i j r S z bS))
    (hpair : ∀ z : Fin k → C, z = bottomLevel (A.map Prod.fst) y bA → ∃ P Q,
      rankEvents i j r₀ S z bS = P ++ Q ∧
        rankEvents i j r₀ S' z bS' = mapEvents ρ P ++ pair ++ mapEvents ρ Q) :
    ∃ P Q, levelEvents i j (A ++ (S ++ B)) y (bA ++ (bS ++ bB)) = P ++ Q ∧
      levelEvents i j (A' ++ (S' ++ B')) y (bA ++ (bS' ++ bB)) =
        mapEvents ρ P ++ pair ++ mapEvents ρ Q := by
  have hA'l : bA.length = A'.length := by
    rw [hA, ← List.length_map Prod.fst, ← hA', List.length_map]
  set z := bottomLevel (A.map Prod.fst) y bA with hz
  set v := bottomLevel (S.map Prod.fst) z bS with hv
  have e₀ : ∀ r, rankEvents i j r (A ++ (S ++ B)) y (bA ++ (bS ++ bB)) =
      rankEvents i j r A y bA ++ (rankEvents i j r S z bS ++ rankEvents i j r B v bB) := fun r => by
    rw [rankEvents_append i j r A _ y bA _ hA, rankEvents_append i j r S _ _ bS _ hS]
  have e₁ : ∀ r, rankEvents i j r (A' ++ (S' ++ B')) y (bA ++ (bS' ++ bB)) =
      mapEvents ρ (rankEvents i j r A y bA) ++
        (rankEvents i j r S' z bS' ++ mapEvents ρ (rankEvents i j r B v bB)) := fun r => by
    rw [rankEvents_append i j r A' _ y bA _ hA'l, rankEvents_append i j r S' _ _ bS' _ hS', hA',
      hlevel z rfl, hAev, hBev]
  obtain ⟨P, Q, hP, hQ⟩ := hpair z rfl
  obtain ⟨n, hn⟩ : ∃ n, k = r₀ + 1 + n := ⟨k - (r₀ + 1), by omega⟩
  have hsplit : List.range k = List.range r₀ ++ r₀ :: (List.range n).map (r₀ + 1 + ·) := by
    rw [hn, List.range_add, List.range_succ, List.append_assoc]
    rfl
  refine ⟨(List.range r₀).flatMap (fun r => rankEvents i j r (A ++ (S ++ B)) y (bA ++ (bS ++ bB)))
      ++ (rankEvents i j r₀ A y bA ++ P),
    (Q ++ rankEvents i j r₀ B v bB) ++ ((List.range n).map (r₀ + 1 + ·)).flatMap
      (fun r => rankEvents i j r (A ++ (S ++ B)) y (bA ++ (bS ++ bB))), ?_, ?_⟩
  · simp only [levelEvents, hsplit, List.flatMap_append, List.flatMap_cons, e₀ r₀, hP,
      List.append_assoc]
  · have hsame : ∀ r, r ≠ r₀ → rankEvents i j r (A' ++ (S' ++ B')) y (bA ++ (bS' ++ bB)) =
        mapEvents ρ (rankEvents i j r (A ++ (S ++ B)) y (bA ++ (bS ++ bB))) := fun r hr => by
      rw [e₁, e₀, hother r z hr rfl]
      simp only [mapEvents, List.map_append]
    have hflat : ∀ l : List ℕ, (∀ r ∈ l, r ≠ r₀) →
        l.flatMap (fun r => rankEvents i j r (A' ++ (S' ++ B')) y (bA ++ (bS' ++ bB))) =
          mapEvents ρ (l.flatMap fun r =>
            rankEvents i j r (A ++ (S ++ B)) y (bA ++ (bS ++ bB))) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons r l ih =>
        rw [List.flatMap_cons, List.flatMap_cons, hsame r (hl r (by simp)),
          ih fun s hs => hl s (List.mem_cons_of_mem r hs)]
        simp [mapEvents]
    simp only [levelEvents, hsplit, List.flatMap_append, List.flatMap_cons, e₁ r₀, hQ]
    rw [hflat _ (fun r hr => (List.mem_range.1 hr).ne), hflat _ (fun r hr => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hr
      omega)]
    simp [mapEvents]

omit ρ in
/-- A straight letter appears with its pair, the merge point first, or with none. -/
theorem rankEvents_unit (r a : ℕ) (l : α) (y : Fin k → C) :
    rankEvents i j r [(a, l)] y [false] =
      if IsPositiveAt i j a y ∧ strandRank i a y = r then [(false, l, false), (true, l, true)]
      else [] := by
  by_cases h : IsPositiveAt i j a y ∧ strandRank i a y = r <;>
    simp [rankEvents, letterEvents, crossLevel, h]

/-- A letter split in two keeps its events and has, at the level between the two, the pair of the
split point of the first and the merge point of the second. -/
theorem rankEvents_split (r a : ℕ) (l : α) (l₁ l₂ : β) (b b' : Bool) (y : Fin k → C)
    (hl : ρ (l, false) = (l₁, false)) (hl' : ρ (l, true) = (l₂, true)) :
    ∃ P Q, rankEvents i j r [(a, l)] y [xor b b'] = P ++ Q ∧
      rankEvents i j r [(a, l₁), (a, l₂)] y [b, b'] = mapEvents ρ P ++
        ((if IsPositiveAt i j a (crossLevel a b y) ∧ strandRank i a (crossLevel a b y) = r then
          [(true, l₁, true), (false, l₂, false)] else []) ++ mapEvents ρ Q) := by
  have hz : crossLevel a b' (crossLevel a b y) = crossLevel a (xor b b') y := by
    unfold crossLevel
    cases b <;> cases b' <;> split_ifs <;> simp_all [Function.comp_assoc]
    ext
    simp
  simp only [rankEvents, letterEvents, List.headD_cons, List.tail_cons, List.append_nil, hz]
  refine ⟨_, _, rfl, ?_⟩
  by_cases h₁ : IsPositiveAt i j a y ∧ strandRank i a y = r <;>
    by_cases h₂ : IsPositiveAt i j a (crossLevel a b y) ∧ strandRank i a (crossLevel a b y) = r <;>
    by_cases h₃ : IsPositiveAt i j a (crossLevel a (xor b b') y) ∧
      strandRank i a (crossLevel a (xor b b') y) = r <;>
    simp [mapEvents, h₁, h₂, h₃, hl, hl']

omit ρ in
/-- Distant letters have their events in different strands or none, so their order does not
matter. -/
theorem rankEvents_exchange (hij : i ≠ j) (r : ℕ) {a a' : ℕ} (h : a + 1 < a' ∨ a' + 1 < a)
    (ha : a + 1 < k) (ha' : a' + 1 < k) (l l' : α) (b b' : Bool) (y : Fin k → C) :
    rankEvents i j r [(a', l'), (a, l)] y [b', b] =
      rankEvents i j r [(a, l), (a', l')] y [b, b'] := by
  have hsame : ∀ {c d : ℕ} (hc : c + 1 < k) (e : Bool), (c + 1 < d ∨ d + 1 < c) →
      ∀ w : Fin k → C, (IsPositiveAt i j c (crossLevel d e w) ↔ IsPositiveAt i j c w) ∧
        strandRank i c (crossLevel d e w) = strandRank i c w := by
    intro c d hc e hcd w
    unfold crossLevel
    split_ifs with hd he
    · refine ⟨exists_congr fun _ => ?_, ?_⟩
      · simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne] <;>
          simp only [ne_eq, Fin.ext_iff] <;> omega
      · refine Finset.card_bij' (fun p _ => Equiv.swap ⟨d, by omega⟩ ⟨d + 1, hd⟩ p)
          (fun p _ => Equiv.swap ⟨d, by omega⟩ ⟨d + 1, hd⟩ p) ?_ ?_
          (fun p _ => Equiv.swap_apply_self _ _ p) fun p _ => Equiv.swap_apply_self _ _ p
        all_goals
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            Equiv.swap_apply_self] at hp ⊢
          refine ⟨?_, hp.2⟩
          have := hp.1
          simp only [Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
          split_ifs <;> omega
    all_goals exact ⟨Iff.rfl, rfl⟩
  have hcomm : crossLevel a b (crossLevel a' b' y) = crossLevel a' b' (crossLevel a b y) := by
    unfold crossLevel
    simp only [dif_pos ha, dif_pos ha']
    cases b <;> cases b' <;> simp [Function.comp_assoc]
    refine congrArg (y ∘ ·) (funext fun p => ?_)
    simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega
  have e₁ := hsame ha b' h y
  have e₂ := hsame ha b' h (crossLevel a b y)
  have e₃ := hsame ha' b h.symm y
  have e₄ := hsame ha' b h.symm (crossLevel a' b' y)
  set low : ℕ → ℕ := fun c => (Finset.univ.filter fun p : Fin k => (p : ℕ) < c ∧ y p = i).card
  have hlow : ∀ {c : ℕ} (hc : c + 1 < k) (e : Bool),
      IsPositiveAt i j c y ∧ strandRank i c y = r ∨
        IsPositiveAt i j c (crossLevel c e y) ∧ strandRank i c (crossLevel c e y) = r →
      r = low c ∧ low c < low (c + 2) := by
    intro c hc e hor
    obtain ⟨hi, hr⟩ : (y ⟨c, by omega⟩ = i ∨ y ⟨c + 1, hc⟩ = i) ∧ r = low c := by
      rcases hor with ⟨⟨_, h₁, h₂⟩, hr⟩ | ⟨⟨_, h₁, h₂⟩, hr⟩ <;> subst hr <;>
        refine ⟨?_, congrArg Finset.card (Finset.ext fun p => ?_)⟩
      · exact Or.inr h₂
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun hp => ⟨fun hpc => ?_, fun hpc => by omega⟩
        by_contra hle
        exact hij (hp.symm.trans ((congrArg y (Fin.ext (by simp only; omega))).trans h₁))
      · simp only [crossLevel, dif_pos hc] at h₂
        split_ifs at h₂
        · exact Or.inl (by simpa using h₂)
        · exact Or.inr h₂
      · have hval : ∀ q : Fin k, (q : ℕ) < c → crossLevel c e y q = y q := fun q hq => by
          unfold crossLevel
          split_ifs
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
          all_goals rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hpc, hp⟩ => ?_, fun ⟨hpc, hp⟩ => ⟨by omega, by rwa [hval p hpc]⟩⟩
        by_cases hlt : (p : ℕ) < c
        · exact ⟨hlt, by rwa [hval p hlt] at hp⟩
        · exact absurd (hp.symm.trans ((congrArg _ (Fin.ext (by simp only; omega))).trans h₁)) hij
    refine ⟨hr, Finset.card_lt_card ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun p hp => ?_, fun e => ?_⟩
    · simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, by omega, hp.2.2⟩
    · rcases hi with hi | hi <;> have := (Finset.ext_iff.1 e _).2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, hi⟩) <;> simp at this
  have hmono : ∀ {c d : ℕ}, c ≤ d → low c ≤ low d := fun {c d} hcd =>
    Finset.card_le_card fun p hp => by
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, by omega, hp.2.2⟩
  simp only [rankEvents, letterEvents, List.headD_cons, List.tail_cons, List.append_nil, hcomm,
    e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2]
  simp only [← hcomm, e₄.1, e₄.2]
  by_cases hA : IsPositiveAt i j a y ∧ strandRank i a y = r ∨
      IsPositiveAt i j a (crossLevel a b y) ∧ strandRank i a (crossLevel a b y) = r
  · obtain ⟨hr, hlt⟩ := hlow ha b hA
    have hA' : ¬ (IsPositiveAt i j a' y ∧ strandRank i a' y = r ∨
        IsPositiveAt i j a' (crossLevel a' b' y) ∧ strandRank i a' (crossLevel a' b' y) = r) := by
      intro h'
      obtain ⟨hr', hlt'⟩ := hlow ha' b' h'
      rcases h with h | h
      · have := hmono (c := a + 2) (d := a') (by omega)
        omega
      · have := hmono (c := a' + 2) (d := a) (by omega)
        omega
    rw [not_or] at hA'
    simp only [hA'.1, hA'.2, if_false, List.nil_append, List.append_nil]
    congr 1
  · rw [not_or] at hA
    simp only [hA.1, hA.2, if_false, List.nil_append, List.append_nil]
    congr 1

end Vinyl

end GlFoam
