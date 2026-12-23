/-
Nested circles: the uprights of a ladder without rungs, closed off.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.ClosedUprights
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Closing
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Raise
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Vanishing

/-!
# Nested circles

The web that closes off a ladder without rungs consists of nested circles, one for each upright. So
the colours of all its edges are those of the uprights.

* `FoamCat.Sl2.nestedCircles`: the closing web.
* `FoamCat.Sl2.isClosedUp_nestedCircles`, `FoamCat.Sl2.exists_isClosedUp`: closed uprights.
-/

open PresentedBicategory GlFoam GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2

variable {m L : ℕ} {k : ℤ}

/-- The number of circles round a brick, when a ladder with `L` rows without rungs is closed off. -/
def circleDepth (m L : ℕ) (i j : ℤ) : ℤ :=
  if i ≤ m then min i (min (i + j) (m + L - j))
  else min (2 * m - i) (min (m + j) (2 * m + L - i - j))

/-- The closing web of a ladder without rungs. -/
theorem closingHeight_const (c : Colouring m) (p : Bool) (i j : ℤ) :
    closingHeight L (fun _ => c) (fun _ => c) p (i, j) = leftCount (c p) (circleDepth m L i j) := by
  unfold circleDepth
  split_ifs with h
  · exact closingHeight_left _ _ p h j
  · refine (if_neg h).trans (congrArg (leftCount (c p)) ?_)
    omega

variable {H : ℤ × ℤ →₀ ℤ} {b : Fin 2 → ℤ × ℤ →₀ ℤ}

/-- The colourings move up with the heights. -/
theorem levelColouring_raise (k : ℤ) (b : Fin 2 → ℤ × ℤ →₀ ℤ) (j : ℤ) :
    levelColouring m (fun x => raise k (b x)) j = levelColouring m b (j + k) := rfl

/-- Where the heights depend on the number of circles, so do those of the pigments. -/
theorem apply_eq_of_circleDepth (hb : IsHeightFamily H b) {f : ℤ → ℤ} (hk : 0 ≤ k) (hk' : k ≤ L)
    (hH : ∀ i j, H (i, j) = f (circleDepth m L i (j + k))) (x : Fin 2) {i j : ℤ}
    (h : 0 ≤ circleDepth m L i (j + k)) : b x (i, j) = b x (circleDepth m L i (j + k), 0) := by
  have step : ∀ s : Segment, circleDepth m L (leftBrick s).1 ((leftBrick s).2 + k) =
      circleDepth m L (rightBrick s).1 ((rightBrick s).2 + k) →
      b x (leftBrick s) = b x (rightBrick s) := fun s e =>
    sub_eq_zero.1 (hb.jump_eq_zero x (sub_eq_zero.2 ((hH _ _).trans ((congrArg f e).trans
      (hH _ _).symm))))
  have h₀ := fun i j => step ((i, j), 0)
  have h₁ := fun i j => step ((i, j), 1)
  have h₂ := fun i j => step ((i, j), 2)
  simp only [leftBrick, rightBrick, circleDepth] at h₀ h₁ h₂ h ⊢
  -- the walk along a circle, first on the right half and then on the left one
  induction n : (if i ≤ m then i.toNat + j.natAbs else (4 * i + m + j + 2 * k).toNat) using
    Nat.strong_induction_on generalizing i j with
  | _ n ih =>
  subst n
  by_cases hij : i ≤ m ∧ j = 0
  · obtain ⟨hi, rfl⟩ := hij
    rw [if_pos hi] at h ⊢
    congr 2
    omega
  obtain ⟨i', j', e, hc, hn⟩ : ∃ i' j' : ℤ, b x (i, j) = b x (i', j') ∧
      (if i' ≤ m then min i' (min (i' + (j' + k)) (m + L - (j' + k))) else
        min (2 * m - i') (min (m + (j' + k)) (2 * m + L - i' - (j' + k)))) =
      (if i ≤ m then min i (min (i + (j + k)) (m + L - (j + k))) else
        min (2 * m - i) (min (m + (j + k)) (2 * m + L - i - (j + k)))) ∧
      (if i' ≤ m then i'.toNat + j'.natAbs else (4 * i' + m + j' + 2 * k).toNat) <
        if i ≤ m then i.toNat + j.natAbs else (4 * i + m + j + 2 * k).toNat := by
    by_cases a₀ : (i ≤ m ∧ 0 < j ∧ i ≤ m + L - (j + k)) ∨ (m < i ∧ m - i < j + k ∧ j + k ≤ L)
    · exact ⟨i, j - 1, h₀ i j (by split_ifs at h ⊢ <;> omega), by split_ifs at h ⊢ <;> omega,
        by split_ifs at h ⊢ <;> omega⟩
    by_cases a₁ : (i ≤ m ∧ 0 < j) ∨ (m < i ∧ j + k ≤ m - i)
    · exact ⟨i - 1, j, (h₁ i j (by split_ifs at h ⊢ <;> omega)).symm,
        by split_ifs at h ⊢ <;> omega, by split_ifs at h ⊢ <;> omega⟩
    by_cases a₂ : i ≤ m ∧ 0 ≤ j + k
    · refine ⟨i, j + 1, ?_, by split_ifs at h ⊢ <;> omega, by split_ifs at h ⊢ <;> omega⟩
      have := h₀ i (j + 1) (by split_ifs at h ⊢ <;> omega)
      rw [add_sub_cancel_right] at this
      exact this.symm
    · exact ⟨i - 1, j + 1, (h₂ i j (by split_ifs at h ⊢ <;> omega)).symm,
        by split_ifs at h ⊢ <;> omega, by split_ifs at h ⊢ <;> omega⟩
  rw [e, ih _ hn (hc ▸ h) rfl, hc]

/-- The web that closes off a ladder with `L` rows without rungs over the labels of a colouring. -/
def nestedCircles (L : ℕ) (c : Colouring m) : ℤ × ℤ →₀ ℤ :=
  ∑ x, closingHeight L (fun _ => c) (fun _ => c) (finTwoEquiv x)

/-- The heights of the nested circles. -/
theorem nestedCircles_apply (c : Colouring m) (i j : ℤ) : nestedCircles L c (i, j) =
    leftCount (c false) (circleDepth m L i j) + leftCount (c true) (circleDepth m L i j) := by
  rw [nestedCircles, Fin.sum_univ_two, Finsupp.add_apply, closingHeight_const, closingHeight_const]
  rfl

/-- The nested circles depend on the labels only. -/
theorem nestedCircles_congr {c c' : Colouring m} (h : Colouring.labels c = Colouring.labels c') :
    nestedCircles L c = nestedCircles L c' := Finsupp.ext fun ⟨i, j⟩ => by
  rw [nestedCircles_apply, nestedCircles_apply]
  unfold leftCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h₁ := labels_eq_iff_toNat.1 h s
  have h₂ := labels_eq_iff_toNat.1 (rfl : Colouring.labels c' = _) s
  omega

/-- Nested circles show a ladder without rungs. -/
theorem shows_nestedCircles (a n : ℕ) (c : Colouring m) : Shows (Colouring.labels c)
    (List.replicate n none) (raise a (nestedCircles (a + n) c)) := by
  have h := shows_closingHeight (w := List.replicate a none ++ List.replicate n none)
    (ℓ := Colouring.labels c) (fun _ => c) (fun _ => c) fun j _ => by simp
  simpa [nestedCircles] using h.raise

/-- **Nested circles are closed uprights.** -/
theorem isClosedUp_nestedCircles (a n : ℕ) (c : Colouring m) :
    IsClosedUp (Colouring.labels c) (raise a (nestedCircles (a + n) c)) where
  exists_mem_iff e := by
    have hk : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    have hk' : (a : ℤ) ≤ (a + n : ℕ) := by omega
    generalize (a : ℤ) = k at *
    generalize a + n = L at *
    have near : ∀ s : Segment, (circleDepth m L (leftBrick s).1 ((leftBrick s).2 + k) -
        circleDepth m L (rightBrick s).1 ((rightBrick s).2 + k)).natAbs ≤ 1 := by
      rintro ⟨⟨i, j⟩, r⟩
      match r with
      | 0 => simp only [leftBrick, rightBrick, circleDepth]; split_ifs <;> omega
      | 1 => simp only [leftBrick, rightBrick, circleDepth]; split_ifs <;> omega
      | 2 => simp only [leftBrick, rightBrick, circleDepth]; split_ifs <;> omega
    have le : ∀ i j, circleDepth m L i j ≤ m := fun i j => by
      unfold circleDepth
      split_ifs <;> omega
    have hne := jump_segmentOf_ne (raise k (nestedCircles L c)) e
    have hnear := near (segmentOf _ e)
    rw [jump, ← Prod.eta (leftBrick _), ← Prod.eta (rightBrick _), raise_apply, raise_apply,
      nestedCircles_apply, nestedCircles_apply, sub_ne_zero] at hne
    have hp := le (leftBrick (segmentOf _ e)).1 ((leftBrick (segmentOf _ e)).2 + k)
    have hq := le (rightBrick (segmentOf _ e)).1 ((rightBrick (segmentOf _ e)).2 + k)
    have key := fun (b : HeightFamily (raise k (nestedCircles L c)) 2) x {q : ℤ × ℤ} h =>
      apply_eq_of_circleDepth (i := q.1) (j := q.2) b.2
        (f := fun t => leftCount (c false) t + leftCount (c true) t) hk hk'
        (fun i j => nestedCircles_apply c i (j + k)) x h
    have h₁ := fun b x => key b x (q := leftBrick (segmentOf _ e))
    have h₂ := fun b x => key b x (q := rightBrick (segmentOf _ e))
    generalize circleDepth m L (leftBrick _).1 ((leftBrick _).2 + k) = t at hne hnear hp h₁
    generalize circleDepth m L (rightBrick _).1 ((rightBrick _).2 + k) = u at hne hnear hq h₂
    have hpos : 0 < max t u := by
      by_contra h
      exact hne (by simp only [leftCount_of_nonpos _ (show t ≤ 0 by omega),
        leftCount_of_nonpos _ (show u ≤ 0 by omega)])
    have htu : t ≠ u := fun h => hne (by rw [h])
    refine ⟨⟨(min t u).toNat, by omega⟩, fun b x => ?_⟩
    have hmem : x ∈ familyColouring (raise k (nestedCircles L c)) b.1 e ↔
        b.1 x (t, 0) ≠ b.1 x (u, 0) := by
      rw [← h₁ b x (by omega), ← h₂ b x (by omega), ← sub_ne_zero]
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    simp only [hmem, levelColouring, Equiv.symm_apply_apply, decide_eq_true_eq]
    rcases lt_or_gt_of_ne htu with h | h
    · rw [min_eq_left h.le, Int.toNat_of_nonneg (by omega), show t + 1 = u by omega, ne_comm]
    · rw [min_eq_right h.le, Int.toNat_of_nonneg (by omega), show u + 1 = t by omega]
  labels_eq b := by
    have hH : Shows (Colouring.labels c) [] (raise a (nestedCircles (a + n) c)) := fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      simpa using shows_nestedCircles a n c 0 (Nat.zero_le _)
    obtain ⟨-, d, hd, hok⟩ := isPath_rowPath hH b
    obtain rfl : levelColouring m b.1 0 = d := by simpa [rowPath] using hd
    exact (Option.some_injective _ hok).symm
  exists_eq c' hc := by
    have h : IsLevels (a + n) fun _ => c' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => .refl c'⟩
    have hb : IsHeightFamily (nestedCircles (a + n) c') _ :=
      isHeightFamily_closingHeight h h rfl rfl
    exact ⟨⟨_, nestedCircles_congr hc ▸ isHeightFamily_raise a hb⟩,
      (levelColouring_raise _ _ _).trans
        (levelColouring_closingHeight (L := a + n) _ _ (by omega) (by omega))⟩

/-- **Closed uprights** with any labels, whose uprights go straight on for `a` rows above a ladder
without rungs.  On the left of all labels other than `0` there is nothing. -/
theorem exists_isClosedUp (ℓ : Labels m) (a n : ℕ) : ∃ O : ℤ × ℤ →₀ ℤ, IsClosedUp ℓ O ∧
    Shows ℓ (List.replicate n none) O ∧
      (∀ i j : ℤ, 0 ≤ i → i ≤ m → -a ≤ j → j ≤ 0 → O (i, j) = O (i, 0)) ∧
        ∀ i j : ℤ, (∀ s : Fin m, (s.1 : ℤ) < i → ℓ s = 0) → O (i, j) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : Colouring m, Colouring.labels c = ℓ :=
    ⟨fun p i => decide (ℓ i = 2) || decide (ℓ i = 1) && p, labels_eq_iff_toNat.2 fun i => by
      generalize ℓ i = k
      revert k
      decide⟩
  refine ⟨_, isClosedUp_nestedCircles a n c, shows_nestedCircles a n c, fun i j hi hi' hj hj' => ?_,
    fun i j h => ?_⟩
  · rw [raise_apply, raise_apply, nestedCircles_apply, nestedCircles_apply,
      show circleDepth m (a + n) i (j + a) = circleDepth m (a + n) i (0 + a) by
        unfold circleDepth
        rw [if_pos hi', if_pos hi']
        omega]
  · have hle : circleDepth m (a + n : ℕ) i (j + a) ≤ i := by
      unfold circleDepth
      split_ifs <;> omega
    rw [raise_apply, nestedCircles_apply, leftCount, leftCount, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    have := labels_eq_iff_toNat.1 (rfl : Colouring.labels c = _) s
    rw [h s ((Finset.mem_filter.1 hs).2.trans_le hle), Fin.val_zero] at this
    rw [← Nat.cast_add, this, Nat.cast_zero]

end FoamCat.Sl2
