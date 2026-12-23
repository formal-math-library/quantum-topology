/-
Two ladders over their mirror images in a web of uprights.
-/
import Canon.Lemmas.FoamCategories.Sl2.LetterMoves
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LadderFamilies
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.NestedCircles

/-!
# Ladders over other ladders

Two ladders with the same ends can be put into a web of uprights, each over the same third ladder
that goes back, such as the mirror image of the first.  Then they are in the same surroundings.  If
the uprights are closed up to circles, the coloured ladders are all closed paths of colourings.

* `FoamCat.Sl2.Shows.upper`, `FoamCat.Sl2.Shows.lower_eq`: webs that show one ladder over another.
* `FoamCat.Sl2.exists_surroundings`: two ladders over a third one.
* `FoamCat.Sl2.exists_mirror`: **two ladders over the mirror image of the first.**
-/

open PresentedBicategory GlFoam GlFoam.Brick

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m a n : ℕ} {ℓ ℓ' : Labels m} {p q v w : Rows m} {O H H' : ℤ × ℤ →₀ ℤ}

/-- A web that shows a ladder over another one shows the upper one. -/
theorem Shows.upper (h : Shows ℓ' (p ++ w) H)
    (hw : wordAct Rung.act w.reduceOption (some ℓ') = some ℓ) : Shows ℓ p H := fun j hj => by
  obtain ⟨ℓ₁, h₁, e₁⟩ := h j (by simp; omega)
  rw [wordAct_drop _ _ _ hj, hw] at h₁
  exact ⟨ℓ₁, h₁, e₁⟩

/-- In the lower one of two ladders the heights depend only on the rungs below. -/
theorem Shows.lower_eq (h : Shows ℓ (p ++ v) H) (h' : Shows ℓ (q ++ w) H')
    (h0 : H' (0, 0) = H (0, 0)) {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ m) {j k : ℕ} (hj : j ≤ v.length)
    (hk : k ≤ w.length) (hjk : (w.drop k).reduceOption = (v.drop j).reduceOption) :
    H' (i, (q.length + k : ℕ)) = H (i, (p.length + j : ℕ)) := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨ℓ₁, h₁, e₁⟩ := h (p.length + j) (by simpa)
  obtain ⟨ℓ₂, h₂, e₂⟩ := h' (q.length + k) (by simpa)
  rw [List.drop_length_add_append] at h₁
  rw [List.drop_length_add_append, hjk] at h₂
  obtain rfl := Option.some_injective _ (h₁.symm.trans h₂)
  rw [e₁ i (by omega), e₂ i (by omega), h0]

/-- Two ladders over a third one.  A web of uprights that go straight on above contains two
ladders, each over the rows `w` that go back, in the same surroundings. -/
theorem exists_surroundings (hu : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ')
    (hv : wordAct Rung.act q.reduceOption (some ℓ) = some ℓ') (hpq : p.length = q.length)
    (hw : wordAct Rung.act w.reduceOption (some ℓ') = some ℓ) (ha : a ≤ n)
    (hn : w = List.replicate n none ++ v) (hO : Shows ℓ' (List.replicate (p ++ w).length none) O)
    (above : ∀ i j : ℤ, 0 ≤ i → i ≤ m → -a ≤ j → j ≤ 0 → O (i, j) = O (i, 0)) :
    ∃ G₀ G, IsSurrounding ℓ p q a G₀ G ∧ Shows ℓ' (p ++ w) G₀ ∧ Shows ℓ' (q ++ w) G ∧
      AgreeOutside m (p ++ w).length O G₀ ∧ AgreeOutside m (p ++ w).length O G := by
  obtain ⟨G₀, h₀, o₀⟩ := hO.exists_agreeOutside (q := p ++ w) (by simp)
    (by rw [List.reduceOption_append, wordAct_append, hw, hu]; simp)
  obtain ⟨G, h, o⟩ := hO.exists_agreeOutside (q := q ++ w) (by simp [hpq])
    (by rw [List.reduceOption_append, wordAct_append, hw, hv]; simp)
  rw [List.length_replicate] at o₀ o
  have h0 : G (0, 0) = G₀ (0, 0) := (o 0 0 (by simp)).trans (o₀ 0 0 (by simp)).symm
  refine ⟨G₀, G, ⟨h₀.upper hw, h.upper hw, fun i j hij => ?_, fun i j hi hi' hj hj' => ?_,
    fun i j hi hi' hj hj' => ?_⟩, h₀, h, o₀, o⟩
  · by_cases hij' : 0 < i ∧ i < m ∧ 0 < j ∧ j < (p ++ w).length
    · obtain ⟨j, rfl⟩ : ∃ k : ℕ, j = (p.length + k : ℕ) := ⟨(j - p.length).toNat, by omega⟩
      have hj : j ≤ w.length := by
        have := hij'.2.2.2
        simp at this
        omega
      have := h₀.lower_eq h h0 hij'.1.le hij'.2.1.le hj hj rfl
      rwa [← hpq] at this
    · rw [o i j hij', o₀ i j hij']
  · rw [o₀ i j (by omega), o₀ i 0 (by omega), above i j hi hi' hj hj']
  · obtain ⟨j, rfl⟩ : ∃ k : ℕ, j = (p.length + k : ℕ) := ⟨(j - p.length).toNat, by omega⟩
    have hwn : n ≤ w.length := by simp [hn]
    exact h₀.lower_eq h₀ rfl hi hi' (j := 0) (k := j) (by omega) (by omega) (by
      rw [hn, List.drop_append_of_le_length (by simp; omega)]
      simp [List.reduceOption_append])

/-- Two ladders with the same ends over the mirror image of the first, in a given web of uprights
that go straight on above. -/
theorem Shows.exists_mirror (hs : Shows ℓ' (List.replicate (p ++ w).length none) O)
    (above : ∀ i j : ℤ, 0 ≤ i → i ≤ m → -a ≤ j → j ≤ 0 → O (i, j) = O (i, 0))
    (hu : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ')
    (hv : wordAct Rung.act q.reduceOption (some ℓ) = some ℓ') (hpq : p.length = q.length)
    (ha : a ≤ n) (hw : w = List.replicate n none ++ (revWord p.reduceOption).map some) :
    ∃ G₀ G, IsSurrounding ℓ p q a G₀ G ∧ Shows ℓ' (p ++ w) G₀ ∧ Shows ℓ' (q ++ w) G ∧
      AgreeOutside m (p ++ w).length O G₀ ∧ AgreeOutside m (p ++ w).length O G ∧
      ∀ (o : HeightFamily O 2) (r : List (Colouring m)),
        r.head? = some (levelColouring m o.1 0) → r.getLast? = some (levelColouring m o.1 0) →
        (IsPath Colouring.fits Colouring.rungMove (some ℓ') (p ++ w).reduceOption r →
          ∃ b : HeightFamily G₀ 2, IsOutside m (p ++ w).length o.1 b.1 ∧
            rowPath b.1 (p ++ w) 0 = r) ∧
        (IsPath Colouring.fits Colouring.rungMove (some ℓ') (q ++ w).reduceOption r →
          ∃ b : HeightFamily G 2, IsOutside m (p ++ w).length o.1 b.1 ∧
            rowPath b.1 (q ++ w) 0 = r) := by
  have hl : (q ++ w).length = (p ++ w).length := by simp [hpq]
  obtain ⟨G₀, G, h, h₀, h₁, o₀, o₁⟩ := exists_surroundings hu hv hpq
    (by
      rw [hw, List.reduceOption_append, reduceOption_map_some]
      simpa using wordAct_revWord hu) ha hw hs above
  refine ⟨G₀, G, h, h₀, h₁, o₀, o₁, fun o r ht ht' => ?_⟩
  rw [← show levelColouring m o.1 (p ++ w).length = levelColouring m o.1 0 by
    have e := (ends_rowPath hs o).2
    rw [rowPath_of_reduceOption_eq_nil (by simp) hs o, List.length_replicate] at e
    exact (Option.some_injective _ e).symm] at ht'
  refine ⟨fun hp => exists_family_of_isPath hs h₀ (by simp) o₀ o hp ht ht', fun hq => ?_⟩
  rw [← hl] at o₁ ht' ⊢
  exact exists_family_of_isPath hs h₁ (by simp [hpq]) o₁ o hq ht ht'

/-- **The mirror surroundings.**  Two ladders with the same ends are put over the mirror image of
the first and closed up by circles.  The coloured ladders are the closed paths of colourings. -/
theorem exists_mirror (hu : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ')
    (hv : wordAct Rung.act q.reduceOption (some ℓ) = some ℓ') (hpq : p.length = q.length)
    (a n : ℕ) : ∃ (w : Rows m) (G₀ G O : ℤ × ℤ →₀ ℤ),
      w.reduceOption = revWord p.reduceOption ∧ n ≤ w.length ∧ IsSurrounding ℓ p q a G₀ G ∧
      Shows ℓ' (p ++ w) G₀ ∧ Shows ℓ' (q ++ w) G ∧
      Shows ℓ' (List.replicate (p ++ w).length none) O ∧ AgreeOutside m (p ++ w).length O G₀ ∧
      AgreeOutside m (p ++ w).length O G ∧ IsClosedUp ℓ' O ∧
      ∀ (o : HeightFamily O 2) (r : List (Colouring m)),
        r.head? = some (levelColouring m o.1 0) → r.getLast? = some (levelColouring m o.1 0) →
        (IsPath Colouring.fits Colouring.rungMove (some ℓ') (p ++ w).reduceOption r →
          ∃ b : HeightFamily G₀ 2, IsOutside m (p ++ w).length o.1 b.1 ∧
            rowPath b.1 (p ++ w) 0 = r) ∧
        (IsPath Colouring.fits Colouring.rungMove (some ℓ') (q ++ w).reduceOption r →
          ∃ b : HeightFamily G 2, IsOutside m (p ++ w).length o.1 b.1 ∧
            rowPath b.1 (q ++ w) 0 = r) := by
  obtain ⟨w, hw⟩ : ∃ w : Rows m, w = List.replicate (max a n) none ++
    (revWord p.reduceOption).map some := ⟨_, rfl⟩
  obtain ⟨O, hO, hs, above, -⟩ := exists_isClosedUp ℓ' a (p ++ w).length
  obtain ⟨G₀, G, h, h₀, h₁, o₀, o₁, h₂⟩ :=
    hs.exists_mirror above hu hv hpq (le_max_left a n) hw
  exact ⟨w, G₀, G, O, by simp [hw, List.reduceOption_append, reduceOption_map_some],
    by simp [hw]; omega, h, h₀, h₁, hs, o₀, o₁, hO, h₂⟩

end FoamCat.Sl2
