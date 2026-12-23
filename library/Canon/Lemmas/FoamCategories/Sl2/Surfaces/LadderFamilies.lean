/-
Families of heights of coloured sl2 ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Closing
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.SurroundingRatio

/-!
# Families of heights of coloured ladders

A family of heights of a web that shows a ladder is a coloured ladder, together with the heights
outside.  Every coloured ladder with the right ends occurs, whatever the heights outside are.

* `FoamCat.Sl2.exists_family_of_isPath`: the family of a coloured ladder.
* `FoamCat.Sl2.isOutside_of_rowPath_eq`: families with the same colours in the lower rows.
-/

open PresentedBicategory GlFoam GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ ℓ' : Labels m} {v w p q : Rows m} {O H G₀ G : ℤ × ℤ →₀ ℤ}

/-- At the sides of a ladder the heights of a family do not change. -/
theorem apply_side {b : Fin 2 → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily O b) (hO : Shows ℓ w O)
    (x : Fin 2) {i : ℕ} (hi : i = 0 ∨ i = m) {j : ℕ} (hj : j ≤ w.length) :
    b x (i, j) = b x (i, 0) := by
  refine hb.apply_eq x (j := 0) (k := w.length) (c := O (i, 0)) (fun r hr hr' => ?_) (by omega)
    (by omega) le_rfl (by omega)
  rcases hi with rfl | rfl
  exacts [(hO.side_eq hr hr').1, (hO.side_eq hr hr').2]

/-- The heights of a family between two rows count the pigments on the left. -/
theorem apply_eq_leftCount {b : Fin 2 → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily O b) (hO : Shows ℓ w O)
    (x : Fin 2) {i : ℕ} (hi : i ≤ m) {j : ℕ} (hj : j ≤ w.length) :
    b x (i, j) = b x (0, 0) + leftCount (levelColouring m b j (finTwoEquiv x)) i := by
  induction i with
  | zero =>
    have := apply_side hb hO x (Or.inl rfl) hj
    rw [Nat.cast_zero] at this ⊢
    rw [this, leftCount_of_nonpos _ le_rfl, add_zero]
  | succ i ih =>
    have h₁ := apply_succ hb hO hj x ⟨i, hi⟩
    have h₂ := leftCount_succ (levelColouring m b j (finTwoEquiv x)) ⟨i, hi⟩
    push_cast at h₁ h₂ ⊢
    rw [h₁, h₂, ih (by omega), add_assoc]
    congr 2
    cases levelColouring m b j (finTwoEquiv x) ⟨i, hi⟩ <;> rfl

/-- **Other colourings of a ladder.**  A path of a ladder that has the ends of a family of a web
that is the same outside is that of a family with the same heights outside. -/
theorem exists_family_of_isPath (hO : Shows ℓ w O) (hH : Shows ℓ' v H) (hl : v.length = w.length)
    (h : AgreeOutside m v.length O H) (o : HeightFamily O 2) {t : List (Colouring m)}
    (ht : IsPath Colouring.fits Colouring.rungMove (some ℓ') v.reduceOption t)
    (h₀ : t.head? = some (levelColouring m o.1 0))
    (h₁ : t.getLast? = some (levelColouring m o.1 v.length)) :
    ∃ b : HeightFamily H 2, IsOutside m v.length o.1 b.1 ∧ rowPath b.1 v 0 = t := by
  classical
  obtain ⟨R, a₁, a₂, a₃, a₄, a₅⟩ := exists_levels v ht 0
  simp only [zero_add] at a₂ a₃ a₅
  have hR : IsLevels v.length R := ⟨fun j hj => Option.some_injective _ <|
    (a₁ j hj).symm.trans (a₁ 0 le_rfl), fun j hj => Option.some_injective _ <|
    (a₂ j hj).symm.trans (a₂ _ le_rfl), a₄⟩
  have e₀ : R 0 = levelColouring m o.1 0 := Option.some_injective _ ((a₁ 0 le_rfl).symm.trans h₀)
  have e₁ : R v.length = levelColouring m o.1 v.length :=
    Option.some_injective _ ((a₂ _ le_rfl).symm.trans h₁)
  let f : Fin 2 → ℤ × ℤ → ℤ := fun x q =>
    if 0 < q.1 ∧ q.1 < m ∧ 0 < q.2 ∧ q.2 < v.length then
      o.1 x (0, 0) + leftCount (R q.2 (finTwoEquiv x)) q.1 else o.1 x q
  let b : Fin 2 → ℤ × ℤ →₀ ℤ := fun x => Finsupp.onFinset
    ((o.1 x).support ∪ Finset.Ioo 0 (m : ℤ) ×ˢ Finset.Ioo 0 (v.length : ℤ)) (f x) fun q hq => by
      simp only [f] at hq
      split_ifs at hq with hq'
      · exact Finset.mem_union_right _ (by simp [hq'])
      · exact Finset.mem_union_left _ (by simpa using hq)
  have hout : IsOutside m v.length o.1 b := fun x i j hij => if_neg hij
  have hin : ∀ x (i j : ℤ), 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ v.length →
      b x (i, j) = o.1 x (0, 0) + leftCount (R j (finTwoEquiv x)) i := by
    intro x i j hi hi' hj hj'
    by_cases hij : 0 < i ∧ i < m ∧ 0 < j ∧ j < v.length
    · exact if_pos hij
    rw [hout x i j hij]
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simp only [Int.natCast_pos, Nat.cast_lt] at hi' hj' hij
    have hj₀ := apply_eq_leftCount o.2 hO x (i := i) (by omega) (j := j) (by omega)
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = m ∨ j = 0 ∨ j = v.length := by omega
    · rw [Nat.cast_zero, leftCount_of_nonpos _ le_rfl, add_zero]
      exact_mod_cast apply_side o.2 hO x (Or.inl rfl) (by omega)
    · have := apply_eq_leftCount o.2 hO x (i := i) le_rfl (Nat.zero_le _)
      rw [Nat.cast_zero] at this
      rw [hR.leftCount_eq, e₀, ← this]
      exact apply_side o.2 hO x (Or.inr rfl) (by omega)
    · rwa [Nat.cast_zero, e₀]
    · rwa [e₁]
  have hH' : ∀ q, ∑ x, b x q = H q := fun ⟨i, j⟩ => by
    by_cases hij : 0 < i ∧ i < m ∧ 0 < j ∧ j < v.length
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hij.1.le
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hij.2.2.1.le
      obtain ⟨ℓ₁, h₁, e⟩ := hH j (by omega)
      obtain rfl := Option.some_injective _ (h₁.symm.trans (a₃ j (by omega)))
      have hO₀ := h 0 0 (by simp)
      rw [← o.2.1, Finsupp.finsetSum_apply] at hO₀
      rw [e i (by omega), hO₀]
      simp only [hin _ _ _ hij.1.le hij.2.1.le hij.2.2.1.le hij.2.2.2.le, Fin.sum_univ_two,
        leftCount]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr (Finset.filter_congr fun s _ => by simp) fun s _ => ?_)
      rw [Colouring.labels_val, Colouring.number, Nat.cast_add]
      rfl
    · rw [h i j hij, ← o.2.1, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun x _ => hout x i j hij
  have hb : IsHeightFamily H b := by
    have hsum : ∑ x, b x = H := Finsupp.ext fun q => by rw [Finsupp.finsetSum_apply, hH']
    refine ⟨hsum, fun x s => ?_⟩
    by_cases hs : (∀ x, b x (leftBrick s) = o.1 x (leftBrick s)) ∧
        ∀ x, b x (rightBrick s) = o.1 x (rightBrick s)
    · have hj : ∀ x, jump (b x) s = jump (o.1 x) s := fun x => by rw [jump, jump, hs.1, hs.2]
      have hJ : jump H s = jump O s := by
        rw [← hsum, jump_sum, Finset.sum_congr rfl fun x _ => hj x]
        exact (jump_sum _ _ s).symm.trans (congrArg (jump · s) o.2.1)
      rw [hj, hJ]
      exact o.2.2 x s
    suffices key : OneSide fun p => jump (b (finTwoEquiv.symm p)) s by
      obtain ⟨ρ, hρ, hx⟩ := key
      exact sign_rule_of_side hρ (fun x => by simpa using hx (finTwoEquiv x))
        ((jump_sum _ _ s).symm.trans (by rw [hsum])) x
    obtain ⟨⟨i, j⟩, k⟩ := s
    have hs' : (0 < (leftBrick ((i, j), k)).1 ∧ (leftBrick ((i, j), k)).1 < m ∧
        0 < (leftBrick ((i, j), k)).2 ∧ (leftBrick ((i, j), k)).2 < v.length) ∨
        (0 < (rightBrick ((i, j), k)).1 ∧ (rightBrick ((i, j), k)).1 < m ∧
        0 < (rightBrick ((i, j), k)).2 ∧ (rightBrick ((i, j), k)).2 < v.length) := by
      by_contra hc
      rw [not_or] at hc
      exact hs ⟨fun x => hout x _ _ hc.1, fun x => hout x _ _ hc.2⟩
    clear hs
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals simp only [leftBrick, rightBrick, jump] at hs' ⊢
    · have := (a₄ (j - 1)).vertical i
      rw [sub_add_cancel] at this
      refine (congrArg OneSide (funext fun p => ?_)).mpr this
      rw [hin _ _ _ (by omega) (by omega) (by omega) (by omega),
        hin _ _ _ (by omega) (by omega) (by omega) (by omega), Equiv.apply_symm_apply]
      ring
    · refine (congrArg OneSide (funext fun p => ?_)).mpr
        (oneSide_count (R j) (t := i - 1) (t' := i) (by omega) (by omega))
      rw [hin _ _ _ (by omega) (by omega) (by omega) (by omega),
        hin _ _ _ (by omega) (by omega) (by omega) (by omega), Equiv.apply_symm_apply]
      ring
    · have := (a₄ j).diagonal (i - 1)
      rw [sub_add_cancel] at this
      refine (congrArg OneSide (funext fun p => ?_)).mpr this
      rw [hin _ _ _ (by omega) (by omega) (by omega) (by omega),
        hin _ _ _ (by omega) (by omega) (by omega) (by omega), Equiv.apply_symm_apply]
      ring
  refine ⟨⟨b, hb⟩, hout, a₅ _ fun j hj hj' => ?_⟩
  funext p s
  have e := leftCount_succ (R j p) s
  simp only [levelColouring]
  rw [hin _ _ _ (by omega) (by omega) hj hj', hin _ _ _ (by omega) (by omega) hj hj',
    Equiv.apply_symm_apply, e]
  cases R j p s <;> simp

/-- Families with the same path below the first rows are the same below them. -/
theorem isOutside_of_rowPath_eq (hG₀ : Shows ℓ' (p ++ w) G₀) (hG : Shows ℓ' (q ++ w) G)
    (hpq : p.length = q.length) {b₀ : HeightFamily G₀ 2} {b : HeightFamily G 2}
    (hb : IsOutside m (p ++ w).length b₀.1 b.1)
    (h : rowPath b.1 w p.length = rowPath b₀.1 w p.length) : IsOutside m p.length b₀.1 b.1 := by
  have hlevel : ∀ j : ℕ, j ≤ w.length →
      levelColouring m b.1 (p.length + j : ℕ) = levelColouring m b₀.1 (p.length + j : ℕ) := by
    intro j hj
    have hw : w.take j ++ w.drop j = w := List.take_append_drop j w
    have hl : (w.take j).length = j := by simp [hj]
    have ha := rowPath_eq_cons (w := q ++ w.take j) (w' := w.drop j)
      (by rwa [List.append_assoc, hw]) b
    have hb := rowPath_eq_cons (w := p ++ w.take j) (w' := w.drop j)
      (by rwa [List.append_assoc, hw]) b₀
    rw [← hw, rowPath_append, rowPath_append] at h
    have h' := (List.append_inj h (by simp [length_rowPath])).2
    simp only [List.length_append, hl, ← hpq, Nat.cast_add] at ha hb h' ⊢
    rw [ha, hb, List.cons.injEq] at h'
    exact h'.1
  have hrow : ∀ x, ∀ j : ℕ, j ≤ w.length → ∀ i : ℕ, i ≤ m →
      b.1 x (i, (p.length + j : ℕ)) = b₀.1 x (i, (p.length + j : ℕ)) := by
    intro x j hj i
    induction i with
    | zero => exact fun _ => hb x 0 _ (by simp)
    | succ i ih =>
      intro hi
      have h₁ := apply_succ b.2 hG (j := p.length + j) (by simp; omega) x ⟨i, hi⟩
      have h₂ := apply_succ b₀.2 hG₀ (j := p.length + j) (by simp; omega) x ⟨i, hi⟩
      push_cast at h₁ h₂ ih ⊢
      rw [h₁, h₂, ih (by omega)]
      have := hlevel j hj
      push_cast at this
      rw [this]
  intro x i j hij
  by_cases hij' : 0 < i ∧ i < m ∧ 0 < j ∧ j < (p ++ w).length
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hij'.1.le
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hij'.2.2.1.le
    have hj : p.length ≤ j := by
      by_contra hj
      exact hij ⟨hij'.1, hij'.2.1, hij'.2.2.1, by omega⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have := hij'.2.2.2
    simp only [List.length_append, Nat.cast_add] at this
    exact hrow x k (by omega) i (by omega)
  · exact hb x i j hij'

/-- The colouring of the first level is outside. -/
theorem IsOutside.levelColouring_zero {L : ℕ} {o b : Fin 2 → ℤ × ℤ →₀ ℤ} (h : IsOutside m L o b) :
    levelColouring m b 0 = levelColouring m o 0 :=
  levelColouring_congr fun x i => h x i 0 (by omega)

/-- The path of a ladder above another one. -/
theorem rowPath_append_tail (hH : Shows ℓ (p ++ w) H) (b : HeightFamily H 2) :
    rowPath b.1 (p ++ w) 0 = rowPath b.1 p 0 ++ (rowPath b.1 w p.length).tail := by
  simpa [rowPath] using rowPath_context (w := []) (p := p) (w' := w) (by simpa using hH) b

/-- The ends of the path of a ladder. -/
theorem ends_rowPath (hH : Shows ℓ p H) (b : HeightFamily H 2) :
    (rowPath b.1 p 0).head? = some (levelColouring m b.1 0) ∧
      (rowPath b.1 p 0).getLast? = some (levelColouring m b.1 p.length) := by
  constructor
  · have := rowPath_eq_cons (w := []) (w' := p) (by simpa using hH) b
    rw [List.length_nil, Nat.cast_zero] at this
    rw [this]
    rfl
  · have := rowPath_append b.1 p [] 0
    rw [List.append_nil, zero_add] at this
    rw [this, rowPath, List.getLast?_concat]

/-- The path of uprights. -/
theorem rowPath_of_reduceOption_eq_nil {r : Rows m} (hr : r.reduceOption = []) (hH : Shows ℓ' r O)
    (o : HeightFamily O 2) : rowPath o.1 r 0 = [levelColouring m o.1 0] := by
  have h := (ends_rowPath hH o).1
  have hl := length_rowPath o.1 r 0
  rw [hr, List.length_nil, zero_add, List.length_eq_one_iff] at hl
  obtain ⟨c, hc⟩ := hl
  rw [hc, List.head?_cons, Option.some_inj] at h
  rw [hc, h]

end FoamCat.Sl2
