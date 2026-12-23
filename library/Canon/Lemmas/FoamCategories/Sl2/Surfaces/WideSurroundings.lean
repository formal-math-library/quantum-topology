/-
Two ladders over their mirror images, with empty columns beside them.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.SumsOfLadders

/-!
# Surroundings with empty columns

Foams between two ladders can use the plane beside the uprights.  So the uprights are closed up
round empty columns, as many as wanted: uprights labelled `0` are added on both sides.

* `FoamCat.Sl2.IsClosedUp.moveHeight`: closed uprights without those labelled `0` on both sides.
* `FoamCat.Sl2.exists_isClosedUp_wide`: **closed uprights with empty columns beside them.**
* `FoamCat.Sl2.exists_mirror_wide`: **two ladders over the mirror image of the first**, with empty
  columns beside them.
-/

open PresentedBicategory GlFoam GlFoam.Brick

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m k e : ℕ} {ℓ ℓ' : Labels m} {p q : Rows m} {O : ℤ × ℤ →₀ ℤ}

/-- The colouring of the uprights in the middle. -/
theorem levelColouring_moveHeight (o : Fin 2 → ℤ × ℤ →₀ ℤ) (j : ℤ) (p : Bool) (s : Fin m) :
    levelColouring m (fun x => moveHeight (-(k : ℤ), 0) (o x)) j p s =
      levelColouring (k + m + e) o j p (padUpright k e s) := by
  simp only [levelColouring, moveHeight_apply, padUpright, Fin.val_castAdd, Fin.val_natAdd,
    Prod.neg_mk, neg_neg, neg_zero, Prod.mk_add_mk, zero_add, Nat.cast_add, add_assoc]

/-- **Closed uprights without those labelled `0`** on the left and on the right. -/
theorem IsClosedUp.moveHeight (h : IsClosedUp (padLabels (0 : Labels k) ℓ (0 : Labels e)) O) :
    IsClosedUp ℓ (moveHeight (-(k : ℤ), 0) O) where
  exists_mem_iff i := by
    obtain ⟨s, hs⟩ : ∃ s, s = segmentOf (Sl2.moveHeight (-(k : ℤ), 0) O) i := ⟨_, rfl⟩
    have hjump : ∀ H, jump (Sl2.moveHeight (-(k : ℤ), 0) H) s =
        jump H (-(-(k : ℤ), 0) + s.1, s.2) := fun H => by
      rw [← jump_moveHeight (-(k : ℤ), 0) H, add_neg_cancel_left]
    have hne := jump_segmentOf_ne _ i
    rw [← hs, hjump] at hne
    obtain ⟨i', hi'⟩ := exists_segmentOf_eq hne
    obtain ⟨j, hj⟩ := h.exists_mem_iff i'
    have hmem : ∀ (o : HeightFamily O 2) x,
        x ∈ familyColouring (Sl2.moveHeight (-(k : ℤ), 0) O) (familyEquiv (-(k : ℤ), 0) O o).1 i ↔
          x ∈ familyColouring O o.1 i' := fun o x => by
      simp only [familyColouring, Finset.mem_filter, Finset.mem_univ, true_and, ← hs, hi', ← hjump]
      rfl
    -- the upright is not labelled `0`
    obtain ⟨c, hc⟩ := exists_labels_eq (padLabels (0 : Labels k) ℓ (0 : Labels e))
    obtain ⟨o, -⟩ := h.exists_eq c hc
    rw [← o.2.1, jump_sum] at hne
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hx' := (hj o x).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hi']⟩)
    have hj₀ : padLabels (0 : Labels k) ℓ (0 : Labels e) j ≠ 0 := fun h₀ => by
      have := labels_eq_iff_toNat.1 (h.labels_eq o) j
      rw [h₀] at this
      revert hx' this
      generalize finTwoEquiv x = p
      cases p <;> simp +contextual
    obtain ⟨t, rfl⟩ : ∃ t, j = padUpright k e t := by
      clear hj hx'
      revert hj₀
      refine Fin.addCases (fun j => Fin.addCases (fun t h => ?_) (fun t _ => ⟨t, rfl⟩) j)
        (fun t h => ?_) j <;> simp [padLabels] at h
    refine ⟨t, fun o x => ?_⟩
    obtain ⟨o, rfl⟩ := (familyEquiv _ O).surjective o
    rw [hmem, hj o, ← levelColouring_moveHeight]
    rfl
  labels_eq o := by
    obtain ⟨o, rfl⟩ := (familyEquiv _ O).surjective o
    refine labels_eq_iff_toNat.2 fun s => ?_
    have := labels_eq_iff_toNat.1 (h.labels_eq o) (padUpright k e s)
    rwa [padLabels_padUpright, ← levelColouring_moveHeight, ← levelColouring_moveHeight] at this
  exists_eq c hc := by
    obtain ⟨o, ho⟩ := h.exists_eq
      (fun p => Fin.append (Fin.append (fun _ => false) (c p)) fun _ => false)
      (labels_eq_iff_toNat.2 fun s => by
        refine Fin.addCases (fun s => Fin.addCases (fun s => ?_) (fun s => ?_) s) (fun s => ?_) s
        all_goals simp [padLabels, labels_eq_iff_toNat.1 hc])
    refine ⟨familyEquiv _ O o, funext fun p => funext fun s => ?_⟩
    refine (levelColouring_moveHeight (e := e) o.1 0 p s).trans ?_
    rw [ho]
    simp [padUpright]

/-- **Closed uprights with empty columns beside them**, which go straight on for `a` rows above and
below a ladder without rungs.  On their left there is nothing. -/
theorem exists_isClosedUp_wide (ℓ : Labels m) (N a n : ℕ) : ∃ O : ℤ × ℤ →₀ ℤ,
    IsClosedUp ℓ O ∧ Shows ℓ (List.replicate n none) O ∧
      (∀ i j : ℤ, -N ≤ i → i ≤ m + N → -a ≤ j → j ≤ n + a → O (i, j) = O (i, 0)) ∧
        (∀ i j : ℤ, i ≤ 0 → O (i, j) = 0) ∧ ∀ i : ℤ, m ≤ i → i ≤ m + N → O (i, 0) = O (m, 0) := by
  obtain ⟨O, hO, hs, above, left⟩ :=
    exists_isClosedUp (padLabels (0 : Labels N) ℓ (0 : Labels N)) a (n + a)
  have h₀ : ∀ i : ℕ, labelSum (0 : Labels N) i = 0 := fun i => by simp [labelSum]
  have row : ∀ i j : ℕ, i ≤ N + m + N → j ≤ n + a → O (i, j) = labelSum ℓ (i - N) :=
    fun i j hi hj => by
      obtain ⟨ℓ', h, e⟩ := hs j (by simpa)
      obtain rfl : _ = ℓ' := Option.some_injective _ (by simpa using h)
      rw [e i hi, left 0 0 fun s hs => absurd hs (by omega), ← labelSum, padLabels, labelSum_append,
        labelSum_append, h₀, h₀, zero_add, zero_add, add_zero]
  have key : ∀ i j : ℤ, -N ≤ i → i ≤ m + N → -a ≤ j → j ≤ n + a →
      moveHeight (-(N : ℤ), 0) O (i, j) = labelSum ℓ i.toNat :=
    fun i j hi hi' hj hj' => by
      obtain ⟨i, rfl⟩ : ∃ k : ℕ, i = k - N := ⟨(i + N).toNat, by omega⟩
      rw [moveHeight_apply, show -(-(N : ℤ), (0 : ℤ)) + ((i : ℤ) - N, j) = (↑i, j) by simp,
        show ((i : ℤ) - N).toNat = i - N by omega]
      rcases le_total 0 j with h | h
      · lift j to ℕ using h
        exact row i j (by omega) (by omega)
      · rw [above i j (by omega) (by push_cast; omega) hj h]
        exact row i 0 (by omega) (by omega)
  refine ⟨_, hO.moveHeight, fun j hj => ⟨ℓ, by simp, fun i hi => ?_⟩, fun i j hi hi' hj hj' => ?_,
    fun i j hi => ?_, fun i hi hi' => ?_⟩
  · rw [List.length_replicate] at hj
    rw [key i j (by omega) (by omega) (by omega) (by omega), key 0 0 (by omega) (by omega)
      (by omega) (by omega)]
    simp [labelSum]
  · rw [key i j hi hi' hj hj', key i 0 hi hi' (by omega) (by omega)]
  · rw [moveHeight_apply]
    refine left _ _ fun s hs => ?_
    have hsN : s.1 < N := by simp at hs; omega
    rw [show s = Fin.castAdd N (Fin.castAdd m ⟨s, hsN⟩) from rfl, padLabels, Fin.append_left,
      Fin.append_left, Pi.zero_apply]
  · rw [key i 0 (by omega) hi' (by omega) (by omega), key m 0 (by omega) (by omega) (by omega)
      (by omega), Int.toNat_natCast, labelSum_of_le ℓ (by omega)]

/-- **The mirror surroundings with empty columns beside them.**  Two ladders with the same ends are
put over the mirror image of the first and closed up by circles, which leave `N` columns empty on
both sides.  On the left there is nothing. -/
theorem exists_mirror_wide (hu : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ')
    (hv : wordAct Rung.act q.reduceOption (some ℓ) = some ℓ') (hpq : p.length = q.length)
    (N a n : ℕ) : ∃ (w : Rows m) (G₀ G O : ℤ × ℤ →₀ ℤ),
      w.reduceOption = revWord p.reduceOption ∧ n ≤ w.length ∧ IsSurrounding ℓ p q a G₀ G ∧
      Shows ℓ' (p ++ w) G₀ ∧ Shows ℓ' (q ++ w) G ∧
      Shows ℓ' (List.replicate (p ++ w).length none) O ∧ AgreeOutside m (p ++ w).length O G₀ ∧
      AgreeOutside m (p ++ w).length O G ∧ IsClosedUp ℓ' O ∧
      (∀ (o : HeightFamily O 2) (r : List (Colouring m)),
        r.head? = some (levelColouring m o.1 0) → r.getLast? = some (levelColouring m o.1 0) →
        (IsPath Colouring.fits Colouring.rungMove (some ℓ') (p ++ w).reduceOption r →
          ∃ b : HeightFamily G₀ 2, IsOutside m (p ++ w).length o.1 b.1 ∧
            rowPath b.1 (p ++ w) 0 = r) ∧
        (IsPath Colouring.fits Colouring.rungMove (some ℓ') (q ++ w).reduceOption r →
          ∃ b : HeightFamily G 2, IsOutside m (p ++ w).length o.1 b.1 ∧
            rowPath b.1 (q ++ w) 0 = r)) ∧
      (∀ i j : ℤ, i ≤ 0 → G₀ (i, j) = 0 ∧ G (i, j) = 0) ∧
      ∀ i j : ℤ, m ≤ i → i ≤ m + N → -a ≤ j → j ≤ (p ++ w).length + a →
        G₀ (i, j) = G₀ (m, 0) ∧ G (i, j) = G (m, 0) := by
  obtain ⟨w, hw⟩ : ∃ w : Rows m, w = List.replicate (max a n) none ++
    (revWord p.reduceOption).map some := ⟨_, rfl⟩
  obtain ⟨O, hO, hs, hj, hl, hr⟩ := exists_isClosedUp_wide ℓ' N a (p ++ w).length
  obtain ⟨G₀, G, h, h₀, h₁, o₀, o₁, h₂⟩ := hs.exists_mirror
    (fun i j hi hi' hj' hj'' => hj i j (by omega) (by omega) hj' (by omega)) hu hv hpq
    (le_max_left a n) hw
  refine ⟨w, G₀, G, O, by simp [hw, List.reduceOption_append, reduceOption_map_some],
    by simp [hw]; omega, h, h₀, h₁, hs, o₀, o₁, hO, h₂, fun i j hi => ?_,
    fun i j hi hi' hj₁ hj₂ => ?_⟩
  · rw [o₀ i j (by omega), o₁ i j (by omega)]
    exact ⟨hl i j hi, hl i j hi⟩
  · rw [o₀ i j (by omega), o₀ m 0 (by omega), o₁ i j (by omega), o₁ m 0 (by omega),
      hj i j (by omega) hi' hj₁ hj₂, hr i hi hi']
    exact ⟨rfl, rfl⟩

end FoamCat.Sl2
