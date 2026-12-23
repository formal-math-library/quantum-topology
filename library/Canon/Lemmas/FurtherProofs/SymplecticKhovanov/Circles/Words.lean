/-
Words of small arcs: the order of the arcs, and the circles of two words.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Dotted

/-!
# Words of small arcs and their circles

A crossingless matching is made by small arcs, one after the other.  Every small arc of the matching
may be the last one, and every other arc may be put in before the arcs that it encloses and after
everything else.  The circles of two matchings do not change under a snake, and small circles can
be moved to the left end.

## Main results

* `SymplecticKhovanov.ArcWord.exists_first_arc`: the first arc that closes is small.
* `SymplecticKhovanov.ArcWord.circles_collapse`, `SymplecticKhovanov.ArcWord.circles_moveOut`: the
  circles after a snake round a block, and when a small circle moves.
* `SeidelSmith.ArcCalculus.exists_arcs_eq_cup`, `SeidelSmith.ArcCalculus.exists_arcs_eq_block`: the
  order of the arcs.
-/

open SeidelSmith ArcCalculus

namespace SymplecticKhovanov.ArcWord

variable {u v w t : List ℕ} {i j k m x : ℕ} {a : ℕ → ℕ}

/-- The new points are partners. -/
theorem cup_self (i : ℕ) (a : ℕ → ℕ) : cup i a i = i + 1 := if_pos rfl

/-- The new points are partners. -/
theorem cup_succ_self (i : ℕ) (a : ℕ → ℕ) : cup i a (i + 1) = i := by
  rw [cup, if_neg (by omega), if_pos rfl]

/-- The partner of a point on the left of a new arc. -/
theorem cup_of_lt (h : x < i) : cup i a x = skip i 2 (a x) := by
  rw [← cup_skip, skip_of_lt h]

/-- Every point is new or old. -/
theorem eq_or_exists_skip (i x : ℕ) : x = i ∨ x = i + 1 ∨ ∃ z, skip i 2 z = x := by
  by_cases h : x = i ∨ x = i + 1
  · exact h.imp_right .inl
  · refine .inr (.inr ⟨if x < i then x else x - 2, ?_⟩)
    unfold skip
    split_ifs <;> omega

/-- Two arcs may be put in in either order. -/
theorem cup_cup (h : i ≤ j) (a : ℕ → ℕ) : cup i (cup j a) = cup (j + 2) (cup i a) := by
  funext x
  rcases eq_or_exists_skip i x with rfl | rfl | ⟨z, rfl⟩
  · rw [cup_self, cup_of_lt (by omega), cup_self, skip_of_lt (by omega)]
  · rw [cup_succ_self, cup_of_lt (by omega), cup_succ_self, skip_of_lt (by omega)]
  · rw [cup_skip]
    rcases eq_or_exists_skip j z with rfl | rfl | ⟨y, rfl⟩
    · rw [cup_self, skip_of_le (by omega), skip_of_le h, cup_self]
    · rw [cup_succ_self, skip_of_le h, skip_of_le (by omega), Nat.add_right_comm, cup_succ_self]
    · have h2 (z : ℕ) : skip (j + 2) 2 (skip i 2 z) = skip i 2 (skip j 2 z) := by
        unfold skip
        split_ifs <;> omega
      rw [cup_skip, ← h2, ← h2, cup_skip, cup_skip]

/-- An arc that is not small encloses a small one. -/
theorem exists_arc_between (h : x + 1 < partner u x) :
    ∃ i, x < i ∧ i + 1 < partner u x ∧ partner u i = i + 1 := by
  induction u generalizing x with
  | nil => exact absurd h (by simp [partner])
  | cons k u ih =>
    change x + 1 < cup k (partner u) x at h
    change ∃ i, x < i ∧ i + 1 < cup k (partner u) x ∧ cup k (partner u) i = i + 1
    by_cases hk : x < k ∧ k + 1 < cup k (partner u) x
    · exact ⟨k, hk.1, hk.2, cup_self _ _⟩
    · rcases eq_or_exists_skip k x with rfl | rfl | ⟨z, rfl⟩
      · rw [cup_self] at h
        omega
      · rw [cup_succ_self] at h
        omega
      · rw [cup_skip] at h hk ⊢
        obtain ⟨i, h1, h2, h3⟩ := ih (x := z) (by unfold skip at *; split_ifs at * <;> omega)
        refine ⟨skip k 2 i, ?_, ?_, ?_⟩
        · unfold skip at *
          split_ifs at * <;> omega
        · unfold skip at *
          split_ifs at * <;> omega
        · rw [cup_skip, h3]
          unfold skip at *
          split_ifs at * <;> omega

/-- The first arc that closes is small. -/
theorem exists_first_arc (hu : Fits u) (hne : u ≠ []) :
    ∃ i, partner u i = i + 1 ∧ ∀ p ≤ i, p < partner u p := by
  induction u with
  | nil => exact absurd rfl hne
  | cons k u ih =>
    change ∃ i, cup k (partner u) i = i + 1 ∧ ∀ p ≤ i, p < cup k (partner u) p
    have key (i : ℕ) (h : ∀ p < i, p < partner u p) (hk : i ≤ k) :
        ∀ p < i, p < cup k (partner u) p := fun p hp => by
      rw [cup_of_lt (by omega)]
      have := h p hp
      unfold skip
      split_ifs <;> omega
    rcases eq_or_ne u [] with rfl | hu'
    · obtain rfl : k = 0 := by have := hu.1; simpa using this
      exact ⟨0, cup_self _ _, fun p hp => by rw [Nat.le_zero.1 hp, cup_self]; omega⟩
    · obtain ⟨i, h1, h2⟩ := ih hu.2 hu'
      rcases Nat.lt_or_ge (i + 1) k with hk | hk
      · refine ⟨i, ?_, fun p hp => key (i + 1) (fun p hp => h2 p (by omega)) (by omega) p ?_⟩
        · rw [cup_of_lt (by omega), h1, skip_of_lt hk]
        · omega
      · refine ⟨k, cup_self _ _, fun p hp => ?_⟩
        rcases hp.eq_or_lt with rfl | hp
        · rw [cup_self]
          omega
        · exact key k (fun p hp => h2 p (by omega)) le_rfl p hp

/-! ### Blocks -/

/-- A block may be moved. -/
theorem isBlock_map_add {r : ℕ} (ht : IsBlock r t) (k : ℕ) : IsBlock (r + k) (t.map (· + k)) := by
  induction t with
  | nil => trivial
  | cons i t ih =>
    obtain ⟨h1, h2, ht⟩ := ht
    exact ⟨Nat.add_le_add_right h1 k, by rw [List.length_map]; dsimp only; omega, ih ht⟩

/-- A block leaves the arcs outside it alone. -/
theorem partner_block_skip {r : ℕ} (ht : IsBlock r t) (u : List ℕ) (x : ℕ) :
    partner (t ++ u) (skip r (2 * t.length) x) = skip r (2 * t.length) (partner u x) := by
  induction t with
  | nil => simp [skip]
  | cons i t ih =>
    obtain ⟨h1, h2, ht⟩ := ht
    change cup i (partner (t ++ u)) _ = _
    rw [List.length_cons, ← skip_skip h1 h2, cup_skip, ih ht, skip_skip h1 h2]

/-- The arcs of a block do not depend on the arcs outside it. -/
theorem partner_block {r : ℕ} (ht : IsBlock r t) (u v : List ℕ) (k : ℕ) (h1 : r ≤ x)
    (h2 : x < r + 2 * t.length) :
    (r ≤ partner (t ++ u) x ∧ partner (t ++ u) x < r + 2 * t.length) ∧
      partner (t.map (· + k) ++ v) (x + k) = partner (t ++ u) x + k := by
  induction t generalizing x with
  | nil => exact absurd h2 (by simp; omega)
  | cons i t ih =>
    obtain ⟨h3, h4, ht⟩ := ht
    rw [List.length_cons] at h2 ⊢
    change (r ≤ cup i (partner (t ++ u)) x ∧ cup i (partner (t ++ u)) x < _) ∧
      cup (i + k) (partner (t.map (· + k) ++ v)) (x + k) = cup i (partner (t ++ u)) x + k
    rcases eq_or_exists_skip i x with rfl | rfl | ⟨z, rfl⟩
    · rw [cup_self, cup_self]
      omega
    · rw [cup_succ_self, Nat.add_right_comm, cup_succ_self]
      omega
    · obtain ⟨⟨h5, h6⟩, h7⟩ := ih ht (x := z) (by unfold skip at *; split_ifs at * <;> omega)
        (by unfold skip at *; split_ifs at * <;> omega)
      have h8 (y : ℕ) : skip (i + k) 2 (y + k) = skip i 2 y + k := by
        unfold skip
        split_ifs <;> omega
      rw [cup_skip, ← h8, cup_skip, h7, h8]
      refine ⟨?_, rfl⟩
      unfold skip
      split_ifs <;> omega

/-- A block fits between the points that are there. -/
theorem fits_block {r : ℕ} (ht : IsBlock r t) (hu : Fits u) (hr : r ≤ 2 * u.length) :
    Fits (t ++ u) := by
  induction t with
  | nil => exact hu
  | cons i t ih =>
    obtain ⟨h1, h2, ht⟩ := ht
    exact ⟨by rw [List.append_eq, List.length_append]; omega, ih ht⟩

/-! ### Circles -/

/-- Two points are linked by the arcs of two words. -/
def Linked (u v : List ℕ) : Setoid ℕ :=
  Relation.EqvGen.setoid fun x y => partner u x = y ∨ partner v x = y

/-- An arc of the first word. -/
theorem linked_left (u v : List ℕ) (x : ℕ) : Linked u v x (partner u x) := .rel _ _ (.inl rfl)

/-- An arc of the second word. -/
theorem linked_right (u v : List ℕ) (x : ℕ) : Linked u v x (partner v x) := .rel _ _ (.inr rfl)

/-- The circles are given by the links. -/
theorem circles_iff (hu : Fits u) (hv : Fits v) (hm : u.length = m) (hm' : v.length = m)
    (x y : Fin (2 * m)) : circles m u v x y ↔ Linked u v x y := by
  refine ⟨fun h => Setoid.eqvGen_le (s := (Linked u v).comap Fin.val)
    (fun a b h => .rel _ _ h) h, fun h => ?_⟩
  let f (a : ℕ) : Fin (2 * m) := if h : a < 2 * m then ⟨a, h⟩ else x
  have key {w : List ℕ} (hw : Fits w) (hm : w.length = m) (a : ℕ) :
      a < 2 * m ↔ partner w a < 2 * m := by
    subst hm
    exact ⟨partner_lt hw, fun h => partner_partner w a ▸ partner_lt hw h⟩
  have hf : Linked u v ≤ (circles m u v).comap f := Setoid.eqvGen_le fun a b h => by
    have hab : a < 2 * m ↔ b < 2 * m := by
      rcases h with rfl | rfl
      exacts [key hu hm a, key hv hm' a]
    change circles m u v (f a) (f b)
    by_cases ha : a < 2 * m
    · simp only [f, ha, hab.1 ha, dif_pos]
      exact .rel _ _ h
    · simp only [f, ha, mt hab.2 ha, dif_neg, not_false_eq_true]
      exact .refl _
  have := hf h
  change circles m u v (f x) (f y) at this
  simpa only [f, x.2, y.2, dif_pos] using this

/-- Two pairs of words with the same circles. -/
theorem linked_iff {u' v' : List ℕ} {f g : ℕ → ℕ}
    (hf : ∀ x, Linked u' v' (f x) (f (partner u x)) ∧ Linked u' v' (f x) (f (partner v x)))
    (hg : ∀ x, Linked u v (g x) (g (partner u' x)) ∧ Linked u v (g x) (g (partner v' x)))
    (hgf : ∀ x, Linked u v (g (f x)) x) (x y : ℕ) :
    Linked u v x y ↔ Linked u' v' (f x) (f y) := by
  refine ⟨fun h => Setoid.eqvGen_le (s := (Linked u' v').comap f) ?_ h, fun h => ?_⟩
  · rintro a _ (rfl | rfl)
    exacts [(hf a).1, (hf a).2]
  · have h1 : Linked u' v' ≤ (Linked u v).comap g := Setoid.eqvGen_le <| by
      rintro a _ (rfl | rfl)
      exacts [(hg a).1, (hg a).2]
    exact Setoid.trans' _ (Setoid.symm' _ (hgf x)) (Setoid.trans' _ (h1 h) (hgf y))

/-- A small circle goes to the left end. -/
theorem circles_moveOut (hu : Fits (j :: u)) (hv : Fits (j :: v)) (hm : u.length = m)
    (hm' : v.length = m) (x y : Fin (2 * (m + 1)))
    (hg : ∀ p < 2 * (m + 1), moveOut j p < 2 * (m + 1)) :
    circles (m + 1) (j :: u) (j :: v) x y ↔
      circles (m + 1) (0 :: u) (0 :: v) ⟨moveOut j x, hg x x.2⟩ ⟨moveOut j y, hg y y.2⟩ := by
  let g (p : ℕ) : ℕ := if p < 2 then p + j else if p < j + 2 then p - 2 else p
  have h1 (x : ℕ) : g (moveOut j x) = x := by
    unfold g moveOut
    split_ifs <;> omega
  have h2 (x : ℕ) : moveOut j (g x) = x := by
    unfold g moveOut
    split_ifs <;> omega
  have h3 (w : List ℕ) (x : ℕ) : partner (j :: w) (g x) = g (partner (0 :: w) x) := by
    have h4 (z : ℕ) : g (skip 0 2 z) = skip j 2 z := by
      unfold g skip
      split_ifs <;> omega
    change cup j (partner w) (g x) = g (cup 0 (partner w) x)
    rcases eq_or_exists_skip 0 x with rfl | rfl | ⟨z, rfl⟩
    · rw [cup_self, show g 0 = j from Nat.zero_add j, cup_self]
      exact Nat.add_comm j 1
    · rw [cup_succ_self, show g (0 + 1) = j + 1 from Nat.add_comm 1 j, cup_succ_self]
      exact (Nat.zero_add j).symm
    · rw [cup_skip, h4, h4, cup_skip]
  have h4 (w : List ℕ) (x : ℕ) :
      moveOut j (partner (j :: w) x) = partner (0 :: w) (moveOut j x) := by
    rw [← h2 (partner (0 :: w) _), ← h3, h1]
  rw [circles_iff hu hv (congrArg (· + 1) hm) (congrArg (· + 1) hm'),
    circles_iff (u := 0 :: u) (v := 0 :: v) ⟨Nat.zero_le _, hu.2⟩ ⟨Nat.zero_le _, hv.2⟩
      (congrArg (· + 1) hm) (congrArg (· + 1) hm')]
  refine linked_iff (f := moveOut j) (g := g) (fun x => ?_) (fun x => ?_) (fun x => ?_) x y
  · rw [h4, h4]
    exact ⟨linked_left _ _ _, linked_right _ _ _⟩
  · rw [← h3, ← h3]
    exact ⟨linked_left _ _ _, linked_right _ _ _⟩
  · rw [h1]

/-- A snake round a block does not change the circles. -/
theorem circles_collapse (ht : IsBlock j t) (hu : Fits (j :: u))
    (hv : Fits ((j + 1) :: v)) (hm : u.length = m) (hm' : t.length + v.length = m)
    (x y : Fin (2 * (m + 1)))
    (hg : ∀ p < 2 * (m + 1), collapse j t.length p < 2 * m) :
    circles (m + 1) (j :: u) (t.map (· + 2) ++ (j + 1) :: v) x y ↔
      circles m u (t ++ v) ⟨collapse j t.length x, hg x x.2⟩
        ⟨collapse j t.length y, hg y y.2⟩ := by
  generalize hl : t.length = l at hm' hg ⊢
  have ht' : IsBlock (j + 2) (t.map (· + 2)) := isBlock_map_add ht 2
  have hlt : (t.map (· + 2)).length = l := (List.length_map ..).trans hl
  have hv1 : j + 1 ≤ 2 * v.length := hv.1
  rw [circles_iff hu (fits_block ht' hv (by rw [List.length_cons]; omega)) (congrArg (· + 1) hm)
      (by rw [List.length_append, List.length_cons, hlt]; omega),
    circles_iff hu.2 (fits_block ht hv.2 (by omega)) hm (by rw [List.length_append, hl, hm'])]
  generalize hw : t.map (· + 2) ++ (j + 1) :: v = w
  have h1 (z : ℕ) : collapse j l (skip j 2 z) = z := by
    unfold collapse skip
    split_ifs <;> omega
  have h2 (z : ℕ) : partner (j :: u) (skip j 2 z) = skip j 2 (partner u z) := cup_skip _ _ _
  have h3 (z : ℕ) : partner w (skip (j + 2) (2 * l) z) =
      skip (j + 2) (2 * l) (cup (j + 1) (partner v) z) := by
    rw [← hw, ← hlt]
    exact partner_block_skip ht' _ z
  have h4 : partner w (j + 1) = j + 2 + 2 * l := by
    have := h3 (j + 1)
    rwa [cup_self, skip_of_lt (by omega), skip_of_le le_rfl] at this
  have h5 : Linked (j :: u) w (j + 2 + 2 * l) (j + 1) :=
    Setoid.symm' _ (h4 ▸ linked_right (j :: u) w (j + 1))
  have h6 : Linked (j :: u) w (j + 2 + 2 * l) j :=
    Setoid.trans' _ h5 (Setoid.symm' _ (cup_self j (partner u) ▸ linked_left (j :: u) w j))
  have h7 (z : ℕ) : Linked (j :: u) w (skip j 2 (skip j (2 * l) z))
      (skip (j + 2) (2 * l) (skip (j + 1) 2 z)) := by
    rcases eq_or_ne z j with rfl | hz
    · rwa [skip_of_le (r := z) le_rfl, skip_of_le (r := z) (by omega),
        skip_of_lt (r := z + 1) (by omega), skip_of_lt (by omega), Nat.add_right_comm]
    · rw [show skip j 2 (skip j (2 * l) z) = skip (j + 2) (2 * l) (skip (j + 1) 2 z) by
        unfold skip
        split_ifs <;> omega]
  have h8 (z : ℕ) : collapse j l (skip (j + 2) (2 * l) (skip (j + 1) 2 z)) = skip j (2 * l) z := by
    unfold collapse skip
    split_ifs <;> omega
  have h9 : collapse j l j = j + 2 * l := by
    unfold collapse
    split_ifs <;> omega
  have h10 : collapse j l (j + 1) = j + 2 * l := by
    unfold collapse
    split_ifs <;> omega
  refine linked_iff (f := collapse j l) (g := skip j 2) (fun x => ⟨?_, ?_⟩) (fun x => ⟨?_, ?_⟩)
    (fun x => ?_) x y
  · rcases eq_or_exists_skip j x with rfl | rfl | ⟨z, rfl⟩
    · change Linked u (t ++ v) (collapse x l x) (collapse x l (cup x (partner u) x))
      rw [cup_self, h9, h10]
    · change Linked u (t ++ v) (collapse j l (j + 1)) (collapse j l (cup j (partner u) (j + 1)))
      rw [cup_succ_self, h9, h10]
    · rw [h2, h1, h1]
      exact linked_left _ _ _
  · by_cases hx : j + 2 ≤ x ∧ x < j + 2 + 2 * l
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ x by omega)
      obtain ⟨h11, h12⟩ := partner_block ht v ((j + 1) :: v) 2 (x := z) (by omega) (by omega)
      have h13 {y : ℕ} (hy : j ≤ y) : collapse j l (y + 2) = y := by
        rw [← skip_of_le hy, h1]
      rw [← hw, h12, h13 (by omega), h13 h11.1]
      exact linked_right _ _ _
    · obtain ⟨z, -, rfl⟩ := exists_skip_eq (m := x + j + 3) hx (by omega) (by omega)
      rw [h3]
      have h13 : collapse j l (j + 2 + 2 * l) = j + 2 * l := by
        unfold collapse
        split_ifs <;> omega
      rcases eq_or_exists_skip (j + 1) z with rfl | rfl | ⟨z, rfl⟩
      · rw [cup_self, skip_of_lt (by omega), skip_of_le le_rfl, h10, h13]
      · rw [cup_succ_self, skip_of_lt (x := j + 1) (by omega), skip_of_le le_rfl, h10, h13]
      · rw [cup_skip, h8, h8, ← hl, ← partner_block_skip ht]
        exact linked_right _ _ _
  · rw [← h2]
    exact linked_left _ _ _
  · by_cases hx : j ≤ x ∧ x < j + 2 * l
    · obtain ⟨h11, h12⟩ := partner_block ht v ((j + 1) :: v) 2 hx.1 (by omega)
      rw [skip_of_le hx.1, skip_of_le h11.1, ← h12, ← hw]
      exact linked_right _ _ _
    · obtain ⟨z, -, rfl⟩ := exists_skip_eq (m := x + j + 1) hx (by omega) (by omega)
      have h11 := partner_block_skip ht v z
      rw [hl] at h11
      rw [h11]
      refine Setoid.trans' _ (h7 z) (Setoid.trans' _ ?_ (Setoid.symm' _ (h7 _)))
      have h12 := h3 (skip (j + 1) 2 z)
      rw [cup_skip] at h12
      rw [← h12]
      exact linked_right _ _ _
  · rcases eq_or_exists_skip j x with rfl | rfl | ⟨z, rfl⟩
    · rwa [h9, skip_of_le (by omega), Nat.add_right_comm]
    · rwa [h10, skip_of_le (by omega), Nat.add_right_comm]
    · rw [h1]

end SymplecticKhovanov.ArcWord

namespace SeidelSmith.ArcCalculus

open SymplecticKhovanov SymplecticKhovanov.ArcWord

variable {Obj V : Type*} {S : ArcCalculus Obj V} {i j : ℕ} {u : List ℕ}

/-- Every small arc of a matching may be put in last. -/
theorem exists_arcs_eq_cup {a : Obj} (ha : S.size a = 1) (h : S.cup 2 a = S.cup 0 a)
    (hu : Fits (u ++ [0])) (hne : u ≠ []) (hi : partner (u ++ [0]) i = i + 1) :
    ∃ u', Fits (i :: (u' ++ [0])) ∧ u.length = u'.length + 1 ∧
      S.arcs u a = S.cup i (S.arcs u' a) ∧ partner (u ++ [0]) = partner (i :: (u' ++ [0])) := by
  induction u generalizing i with
  | nil => exact absurd rfl hne
  | cons k u ih =>
    obtain ⟨hk, hu⟩ := hu
    change k ≤ 2 * (u ++ [0]).length at hk
    change ArcWord.cup k (partner (u ++ [0])) i = i + 1 at hi
    change ∃ u', (i ≤ 2 * (u' ++ [0]).length ∧ Fits (u' ++ [0])) ∧ u.length + 1 = u'.length + 1 ∧
      S.cup k (S.arcs u a) = S.cup i (S.arcs u' a) ∧
        ArcWord.cup k (partner (u ++ [0])) = ArcWord.cup i (partner (u' ++ [0]))
    simp only [List.length_append, List.length_singleton] at hk ⊢
    rcases eq_or_exists_skip k i with rfl | rfl | ⟨z, rfl⟩
    · exact ⟨u, ⟨hk, hu⟩, rfl, rfl, rfl⟩
    · rw [cup_succ_self] at hi
      omega
    · rw [cup_skip] at hi
      have hz : partner (u ++ [0]) z = z + 1 ∧ (z + 2 ≤ k ∨ k ≤ z) := by
        unfold skip at hi
        split_ifs at hi <;> omega
      obtain ⟨hz, hkz⟩ := hz
      rcases eq_or_ne u [] with rfl | hne'
      · have h0 : z = 0 := by
          rcases eq_or_exists_skip 0 z with rfl | rfl | ⟨y, rfl⟩
          · rfl
          · exact absurd hz (by rw [show partner ([] ++ [0]) (0 + 1) = 0 from rfl]; omega)
          · rw [show partner ([] ++ [0]) (skip 0 2 y) = skip 0 2 y from cup_skip 0 id y] at hz
            omega
        subst h0
        have hk : k = 0 ∨ k = 2 := by simp at hk; omega
        rcases hk with rfl | rfl
        · exact ⟨[], ⟨by simp [skip], hu⟩, rfl, h.symm, (ArcWord.cup_cup le_rfl id)⟩
        · exact ⟨[], ⟨by simp [skip], hu⟩, rfl, h, (ArcWord.cup_cup le_rfl id).symm⟩
      · obtain ⟨u', ⟨h1, h1'⟩, h2, h3, h4⟩ := ih hu hne' hz
        rw [List.length_append, List.length_singleton] at h1
        rcases hkz with hkz | hkz
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
          refine ⟨k :: u', ⟨?_, ?_, h1'⟩, by simpa using h2, ?_, ?_⟩
          · rw [skip_of_lt (by omega), List.length_cons]
            omega
          · change k ≤ 2 * (u' ++ [0]).length
            rw [List.length_append, List.length_singleton]
            omega
          · rw [h3, skip_of_lt (by omega)]
            exact (S.cup_cup (by omega) (by simp; omega)).symm
          · rw [h4, skip_of_lt (by omega)]
            exact (ArcWord.cup_cup (by omega) _).symm
        · refine ⟨k :: u', ⟨?_, ?_, h1'⟩, by simpa using h2, ?_, ?_⟩
          · rw [skip_of_le hkz, List.length_cons]
            omega
          · change k ≤ 2 * (u' ++ [0]).length
            rw [List.length_append, List.length_singleton]
            omega
          · rw [h3, skip_of_le hkz]
            exact S.cup_cup hkz (by simp; omega)
          · rw [h4, skip_of_le hkz]
            exact ArcWord.cup_cup hkz _

/-- Every arc, not at the left end, may be put in before the block that it encloses, and
after everything else. -/
theorem exists_arcs_eq_block {a : Obj} (ha : S.size a = 1) (h : S.cup 2 a = S.cup 0 a)
    (hu : Fits (u ++ [0])) (hj : j + 1 < partner (u ++ [0]) (j + 1)) :
    ∃ t u', IsBlock j t ∧ Fits ((j + 1) :: (u' ++ [0])) ∧
      u.length = t.length + u'.length + 1 ∧
      S.arcs u a = S.arcs (t.map (· + 2)) (S.cup (j + 1) (S.arcs u' a)) ∧
      partner (u ++ [0]) = partner (t.map (· + 2) ++ (j + 1) :: (u' ++ [0])) := by
  induction hn : u.length generalizing u with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    change j + 1 < ArcWord.cup 0 id (j + 1) at hj
    rcases eq_or_exists_skip 0 (j + 1) with h0 | h0 | ⟨y, h0⟩
    · omega
    · rw [h0, cup_succ_self] at hj
      omega
    · rw [← h0, cup_skip] at hj
      exact absurd hj (lt_irrefl _)
  | succ n ih =>
    have hne : u ≠ [] := by
      rintro rfl
      simp at hn
    by_cases h1 : partner (u ++ [0]) (j + 1) = j + 2
    · obtain ⟨u', h2, h3, h4, h5⟩ := exists_arcs_eq_cup ha h hu hne h1
      exact ⟨[], u', trivial, h2, by simpa [hn] using h3, h4, h5⟩
    · obtain ⟨i, hi, h2, h3⟩ := exists_arc_between (u := u ++ [0]) (x := j + 1) (by omega)
      obtain ⟨u', h4, h5, h6, h7⟩ := exists_arcs_eq_cup ha h hu hne h3
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      rw [h7] at h2
      change _ < ArcWord.cup _ (partner (u' ++ [0])) _ at h2
      rw [cup_of_lt hi] at h2
      have h8 : i + 2 ≤ partner (u' ++ [0]) (j + 1) := by
        unfold skip at h2
        split_ifs at h2 <;> omega
      obtain ⟨t, u'', h9, h10, h11, h12, h13⟩ := ih h4.2 (by omega) (by omega)
      have h14 := partner_block_skip (isBlock_map_add h9 2) ((j + 1) :: (u'' ++ [0])) (j + 1)
      rw [skip_of_lt (by omega), ← h13] at h14
      change _ = skip _ _ (ArcWord.cup _ _ _) at h14
      rw [cup_self, skip_of_le le_rfl, List.length_map] at h14
      refine ⟨i :: t, u'', ⟨by omega, by omega, h9⟩, h10, by simp; omega, ?_, ?_⟩
      · rw [h6, h12]
        rfl
      · rw [h7]
        change ArcWord.cup _ (partner (u' ++ [0])) = _
        rw [h13]
        rfl

end SeidelSmith.ArcCalculus
