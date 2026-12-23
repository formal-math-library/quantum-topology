/-
Closed webs that show a ladder, read level by level.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SquarePairs
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordWebs
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LadderDiscs

/-!
# Closed webs that show a ladder

A closed web that shows a ladder, with nothing on its left and right, is seen in a square as the web
of the rungs of the ladder, which is read level by level. The levels of a colouring of the closed
web are those of the colourings of the uprights.

* `FoamCat.Sl2.AllWebs.eq_height_of_mem_box`: **the heights in a square.**
* `FoamCat.Sl2.AllWebs.map_rowPath_eq_pairs`: **the levels of a colouring.**
* `FoamCat.Sl2.AllWebs.eq_add_height`: **two ladders in the same surroundings.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m K L N a n : ℕ} {ℓ ℓ' : Labels m} {u v : List (Rung m)} {H G₀ G : ℤ × ℤ →₀ ℤ} {i j : ℤ}

/-- The heights of the web of a ladder are those of its levels. -/
theorem height_eq_labelLevel (h : wordAct Rung.act (u.drop j.toNat) (some ℓ) = some ℓ') :
    height (labelLevel ℓ) (u.map rungRow) (i, j) = labelLevel ℓ' i := by
  rw [height, ← List.map_drop, eq_of_wordAct_eq (wordAct_map_rungRow h)]

/-- The rungs below a row of a ladder. -/
theorem reduceOption_drop_map_some (u : List (Rung m)) (K j : ℕ) :
    ((u.map some ++ List.replicate K none).drop j).reduceOption = u.drop j := by
  rw [List.drop_append, List.reduceOption_append, ← List.map_drop, List.drop_replicate]
  simp [List.reduceOption, List.filterMap_map]

/-- A closed web that shows a ladder has the heights of its levels. -/
theorem apply_eq_height (hs : Shows ℓ (u.map some ++ List.replicate K none) H) (h₀ : H (0, 0) = 0)
    (hi : 0 ≤ i) (hi' : i ≤ m) (hj : 0 ≤ j) (hj' : j ≤ u.length + K) :
    H (i, j) = height (labelLevel ℓ) (u.map rungRow) (i, j) := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  obtain ⟨ℓ', hℓ', e⟩ := hs j (by simp; omega)
  rw [reduceOption_drop_map_some] at hℓ'
  rw [height_eq_labelLevel hℓ', e i (by omega), h₀, zero_add]
  rfl

/-- The rungs of a ladder change no heights on its left and right. -/
theorem sum_map_rungRow_eq_zero (u : List (Rung m)) (hi : i ≤ 0 ∨ m ≤ i) :
    (u.map rungRow).sum i = 0 := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, rungRow_apply, if_neg (by omega),
      add_zero]

/-- On the left and right of the uprights the heights do not change. -/
theorem labelLevel_clamp (ℓ : Labels m) (i : ℤ) :
    labelLevel ℓ (max 0 (min i m)) = labelLevel ℓ i := by
  simp only [labelLevel, labelSum]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Outside a ladder the heights of its web do not change. -/
theorem height_clamp (ℓ : Labels m) {u : List (Rung m)} (hL : u.length ≤ L) (i j : ℤ) :
    height (labelLevel ℓ) (u.map rungRow) (max 0 (min i m), max 0 (min j L)) =
      height (labelLevel ℓ) (u.map rungRow) (i, j) := by
  have e : (u.map rungRow).drop (max 0 (min j L)).toNat = (u.map rungRow).drop j.toNat := by
    by_cases hj : j ≤ L
    · congr 1
      omega
    · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
  rw [height, height, labelLevel_clamp, e, ← List.map_drop]
  by_cases hi : 0 ≤ i ∧ i ≤ m
  · rw [max_eq_right (by omega), min_eq_left hi.2]
  · rw [sum_map_rungRow_eq_zero _ (by omega), sum_map_rungRow_eq_zero _ (by omega)]

/-- A pigment does not change its height where the closed web does not. -/
theorem family_eq_of_path (b : HeightFamily H 2) (x : Fin 2) (f : ℤ → ℤ × ℤ)
    (hf : ∀ k, IsNearBrick (f (k + 1)) (f k)) {s t : ℤ}
    (h : ∀ k, s ≤ k → k ≤ t → H (f k) = H (f s)) {k : ℤ} (hk : s ≤ k) (hk' : k ≤ t) :
    b.1 x (f k) = b.1 x (f s) := by
  induction k, hk using Int.leInduction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih (by omega)]
    have := follows_heightFamily b x (hf k)
    rw [h _ (by omega) hk', h k hk (by omega), sub_self, Follows, Int.sign_zero, or_self] at this
    omega

/-- On the left of the closed web a pigment has the height zero. -/
theorem family_eq_zero (left : ∀ i j : ℤ, i ≤ 0 → H (i, j) = 0) (b : HeightFamily H 2) (x : Fin 2)
    (hi : i ≤ 0) : b.1 x (i, j) = 0 := by
  obtain ⟨M, hM⟩ := ((b.1 x).support.image Prod.fst).bddBelow
  have h₀ : b.1 x (min i (M - 1), j) = 0 := by
    by_contra h
    have : M ≤ min i (M - 1) := hM (Finset.mem_image_of_mem Prod.fst (Finsupp.mem_support_iff.2 h))
    omega
  rw [← h₀]
  exact family_eq_of_path b x (fun i => (i, j)) (fun k => by simp [IsNearBrick])
    (fun k _ hk => by rw [left k j (by omega), left _ j (by omega)]) (min_le_left ..) le_rfl

/-- The colourings of the uprights that are given by the levels of a pair of heights. -/
theorem map_rowPath {b : Fin 2 → ℤ × ℤ →₀ ℤ} {c : Fin 2 → ℤ × ℤ → ℤ} :
    ∀ {u : List (Rung m)} {j : ℤ},
      (∀ k ≤ u.length, pairOf (levelColouring m b (j + k)) = fun p i => c p (i, j + k)) →
      levelColouring m b (j + u.length + K) = levelColouring m b (j + u.length) →
        (rowPath b (u.map some ++ List.replicate K none) j).map pairOf = pairs c j (u.length + 1)
  | [], j, h, h' => by
    have e : ∀ (K : ℕ) (j : ℤ), rowPath b (List.replicate K (none : Option (Rung m))) j =
        [levelColouring m b (j + K)] := fun K => by
      induction K with
      | zero => intro j; simp [rowPath]
      | succ K ih =>
        intro j
        rw [List.replicate_succ, rowPath, ih]
        push_cast
        rw [add_right_comm, add_assoc]
    have := h 0 le_rfl
    simp only [List.length_nil, Nat.cast_zero, add_zero] at h' this
    rw [List.map_nil, List.nil_append, e, h', List.map_singleton, this]
    rfl
  | r :: u, j, h, h' => by
    have e : ∀ k : ℕ, j + 1 + k = j + (k + 1 : ℕ) := fun k => by push_cast; ring
    have h₀ := h 0 (Nat.zero_le _)
    rw [Nat.cast_zero, add_zero] at h₀
    rw [List.map_cons, List.cons_append, rowPath, List.map_cons, h₀, List.length_cons, pairs,
      map_rowPath (c := c) (fun k hk => ?_) (by rwa [e])]
    rw [e]
    exact h _ (Nat.succ_le_succ hk)

section Seen

variable (hs : Shows ℓ (u.map some ++ List.replicate K none) H)
  (left : ∀ i j : ℤ, i ≤ 0 → H (i, j) = 0)
  (right : ∀ i j : ℤ, m ≤ i → i ≤ m + N → -a ≤ j → j ≤ u.length + K + a → H (i, j) = H (m, 0))
include hs left right

/-- **In a square** a closed web that shows a ladder is the web of its rungs. -/
theorem eq_height_of_mem_box (hst : IsStraight m (u.length + K) a H) (hN : n ≤ N) (ha : n ≤ a)
    {z : ℤ × ℤ} (hz : z ∈ box n) : H z = height (labelLevel ℓ) (u.map rungRow) z := by
  obtain ⟨i, j⟩ := z
  rw [mem_box] at hz
  simp only at hz
  rw [← height_clamp ℓ (L := u.length + K) (by omega), ← apply_eq_height hs (left 0 0 le_rfl)
    (by omega) (by omega) (by omega) (by push_cast; omega)]
  rcases le_total i 0 with hi | hi
  · rw [left i j hi, left _ _ (by omega)]
  rcases le_total i m with hi' | hi'
  · rw [min_eq_left hi', max_eq_right hi]
    rcases le_total j 0 with hj | hj
    · rw [hst.above i j hi hi' (by omega) hj, min_eq_left (by omega), max_eq_left hj]
    rcases le_total j (u.length + K : ℕ) with hj' | hj'
    · rw [min_eq_left hj', max_eq_right hj]
    · rw [hst.below i j hi hi' hj' (by omega), min_eq_right hj', max_eq_right (by omega)]
  · rw [right i j hi' (by omega) (by omega) (by omega), min_eq_right hi', max_eq_right (by omega)]
    exact (hst.right _ (by omega) (by omega)).symm

/-- A level of a colouring of the closed web is that of the colouring of the uprights. -/
theorem pairOf_levelColouring (hm : m ≤ n) (hN : n ≤ N) (b : HeightFamily H 2) {j : ℕ} (hj : j ≤ n)
    (hj' : j ≤ u.length + K) :
    pairOf (levelColouring m b.1 j) = fun p i => squarePair n b.1 p (i, j) := by
  funext p
  have e : ∀ i : ℤ, squarePair n b.1 p (i, j) = b.1 p (max (-(n : ℤ)) (min n i), j) := fun i => by
    refine congrArg (b.1 p) (Prod.ext rfl ?_)
    change max (-(n : ℤ)) (min n j) = j
    omega
  refine eq_of_forall_succ (n := 0) (fun i hi => ?_) fun i => ?_
  · rw [pairOf_of_nonpos _ _ hi.le, e, family_eq_zero left b p (by omega)]
  · rcases upright_cases m i with ⟨s, rfl⟩ | hi
    · rw [pairOf_succ, e, e, min_eq_right (by omega), min_eq_right (by omega),
        max_eq_right (by omega), max_eq_right (by omega), apply_succ b.2 hs (by simpa using hj')]
      rcases levelColouring m b.1 j (finTwoEquiv p) s <;> simp
    · rw [pairOf_succ_of_notMem _ _ hi, sub_self, e, e, eq_comm, sub_eq_zero]
      rcases hi with hi | hi
      · rw [family_eq_zero left b p (by omega), family_eq_zero left b p (by omega)]
      · have h : ∀ k : ℤ, m ≤ k → k ≤ n → b.1 p (k, j) = b.1 p (m, j) := fun k =>
          family_eq_of_path b p (fun i => (i, (j : ℤ))) (fun k => by simp [IsNearBrick])
            fun k hk hk' => by
              rw [right k j hk (by omega) (by omega) (by omega),
                right m j le_rfl (by omega) (by omega) (by omega)]
        exact (h _ (by omega) (by omega)).trans (h _ (by omega) (by omega)).symm

/-- **The levels of a colouring** of the closed web are those of the colourings of the uprights. -/
theorem map_rowPath_eq_pairs (hm : m ≤ n) (hu : u.length ≤ n) (hN : n ≤ N) (b : HeightFamily H 2) :
    (rowPath b.1 (u.map some ++ List.replicate K none) 0).map pairOf =
      pairs (squarePair n b.1) 0 (u.length + 1) := by
  refine map_rowPath (fun k hk => ?_) ?_
  · rw [zero_add]
    exact pairOf_levelColouring hs left right hm hN b (by omega) (by omega)
  · have hH : ∀ i : ℤ, 0 ≤ i → i ≤ m → ∀ k : ℤ, u.length ≤ k → k ≤ u.length + K →
        H (i, k) = labelLevel ℓ i := fun i hi hi' k hk hk' => by
      rw [apply_eq_height hs (left 0 0 le_rfl) hi hi' (by omega) hk', height_eq_labelLevel]
      rw [List.drop_of_length_le (by omega), wordAct_nil]
    have h : ∀ (x : Fin 2) (i : ℤ), 0 ≤ i → i ≤ m → b.1 x (i, u.length + K) = b.1 x (i, u.length) :=
      fun x i hi hi' => family_eq_of_path b x (fun k => (i, k)) (fun k => by simp [IsNearBrick])
        (fun k hk hk' => by rw [hH i hi hi' k hk hk', hH i hi hi' _ le_rfl (by omega)]) (by omega)
        le_rfl
    funext p s
    rw [zero_add, levelColouring, levelColouring, h _ _ (by omega) (by omega),
      h _ _ (by omega) (by omega)]

end Seen

/-- **Two ladders in the same surroundings** differ like the webs of their rungs. -/
theorem eq_add_height (hG : IsSurrounding ℓ (u.map some ++ List.replicate K none)
      (v.map some ++ List.replicate L none) a G₀ G) (hl : u.length + K = v.length + L)
    (left : G₀ (0, 0) = 0) (z : ℤ × ℤ) : G z = G₀ z +
      (height (labelLevel ℓ) (v.map rungRow) z - height (labelLevel ℓ) (u.map rungRow) z) := by
  obtain ⟨i, j⟩ := z
  have hagree : ∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < u.length + K) → G (i, j) = G₀ (i, j) := by
    simpa [AgreeOutside] using hG.agree
  rw [← height_clamp ℓ (L := u.length + K) (by omega : v.length ≤ _),
    ← height_clamp ℓ (L := u.length + K) (by omega : u.length ≤ _),
    ← apply_eq_height hG.shows left (by omega) (by omega) (by omega) (by push_cast; omega),
    ← apply_eq_height hG.showsTop ((hagree 0 0 (by omega)).trans left) (by omega) (by omega)
      (by omega) (by push_cast; omega)]
  by_cases h : 0 < i ∧ i < m ∧ 0 < j ∧ j < u.length + K
  · rw [min_eq_left (by omega), min_eq_left (by push_cast; omega), max_eq_right (by omega),
      max_eq_right (by omega)]
    ring
  · rw [hagree i j h, hagree _ _ (by push_cast; omega)]
    ring

end FoamCat.Sl2.AllWebs
