/-
Putting closed boxes of a planar wiring diagram in series with others keeps it planar.
-/
import Canon.Lemmas.BarNatan.BandCut

/-!
# Boxes in series

In a wiring diagram some boxes are closed up: each of their top points is joined to the bottom point
below it.  Moving the tops of the boxes along a permutation puts closed boxes in series with each
other and with the boxes that are not closed.

## Main results

* `FurtherNotions.CutCable.moveTops`: the permutation of the marked points that moves the tops.
* `FurtherNotions.CutCable.isDrawable_of_moveTops`: the diagram stays planar when every chain of boxes
  has at most one box that is not closed.
-/

namespace FurtherNotions.CutCable

open BarNatan ArcDiagram

variable {ι κ γ : Type} {ks : ι → ℕ} {k : ℕ} {l : κ → ℕ}

/-- Where the marked points go when the top of every box `j` is moved to the box `s j`. -/
def moveTop (s : κ → κ) (hs : ∀ j, l (s j) = l j) :
    ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k → ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨Sum.inl i, p⟩ => Sum.inr ⟨toLex (Sum.inl i), p⟩
  | Sum.inr ⟨Sum.inr j, q⟩ =>
    if (show Fin (l j + l j) from q : ℕ) < l j then cutBox l ks k j q
    else cutBox l ks k (s j) (Fin.cast (by rw [hs]) (show Fin (l j + l j) from q))

/-- The points outside the boxes stay. -/
theorem moveTop_old {s : κ → κ} (hs : ∀ j, l (s j) = l j) (x : ArcEnd ι ks k) :
    moveTop s hs (cutOld l x) = cutOld l x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- The bottom points of the boxes stay. -/
theorem moveTop_bottom {s : κ → κ} (hs : ∀ j, l (s j) = l j) {j : κ} {q : Fin (l j + l j)}
    (h : (q : ℕ) < l j) : moveTop s hs (cutBox l ks k j q) = cutBox l ks k j q :=
  if_pos h

/-- The top points move. -/
theorem moveTop_top {s : κ → κ} (hs : ∀ j, l (s j) = l j) {j : κ} {q : Fin (l j + l j)}
    (h : l j ≤ q) : moveTop s hs (cutBox l ks k j q) =
      cutBox l ks k (s j) (Fin.cast (by rw [hs]) q) :=
  if_neg (not_lt.2 h)

/-- Boxes with equal names and equal places are equal points. -/
theorem cutBox_congr {j j' : κ} (hj : j = j') {q : Fin (l j + l j)} {q' : Fin (l j' + l j')}
    (hq : (q : ℕ) = q') : cutBox l ks k j q = cutBox l ks k j' q' := by
  subst hj
  rw [Fin.ext hq]

/-- The permutation of the marked points that moves the top of every box `j` to the box `s j`. -/
def moveTops (s : Equiv.Perm κ) (hs : ∀ j, l (s j) = l j) :
    Equiv.Perm (ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k) where
  toFun := moveTop s hs
  invFun := moveTop s.symm fun j => by rw [← hs, s.apply_symm_apply]
  left_inv y := by
    induction y using cut_cases with
    | old x => rw [moveTop_old, moveTop_old]
    | box j q =>
      rcases lt_or_ge (q : ℕ) (l j) with h | h
      · rw [moveTop_bottom hs h, moveTop_bottom _ h]
      · rw [moveTop_top hs h, moveTop_top _ ((hs j).trans_le h)]
        exact cutBox_congr (s.symm_apply_apply j) rfl
  right_inv y := by
    induction y using cut_cases with
    | old x => rw [moveTop_old, moveTop_old]
    | box j q =>
      have hs' : ∀ j, l (s.symm j) = l j := fun j => by rw [← hs, s.apply_symm_apply]
      rcases lt_or_ge (q : ℕ) (l j) with h | h
      · rw [moveTop_bottom _ h, moveTop_bottom hs h]
      · rw [moveTop_top _ h, moveTop_top hs ((hs' j).trans_le h)]
        exact cutBox_congr (s.apply_symm_apply j) rfl

/-- The successor of a place around a circle. -/
theorem val_finRotate {a : ℕ} (q : Fin a) : (finRotate a q : ℕ) =
    if (q : ℕ) + 1 = a then 0 else (q : ℕ) + 1 := by
  rcases a with - | a
  · exact q.elim0
  · rw [coe_finRotate]
    simp [Fin.ext_iff]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Boxes in series.**  A planar diagram stays planar when the tops of its boxes are moved along a
permutation `s`, if among the boxes of a chain, on which the invariant `t` of `s` takes one value,
at most one is not closed up. -/
theorem isDrawable_of_moveTops {D D₁ : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks l) k} (s : Equiv.Perm κ)
    (hs : ∀ j, l (s j) = l j) (t : κ → γ) (ht : ∀ j, t (s j) = t j)
    (hopen : ∀ j j', t j = t j' →
      (∃ q, D₁.pair (cutBox l ks k j q) ≠ cutBox l ks k j q.rev) →
      (∃ q, D₁.pair (cutBox l ks k j' q) ≠ cutBox l ks k j' q.rev) → j = j')
    (hD : ∀ x, D₁.pair (moveTops s hs x) = moveTops s hs (D.pair x)) (h₁ : D₁.IsDrawable) :
    D.IsDrawable := by
  classical
  refine isDrawable_of_forall_exists_potential fun z hz hout hin => ?_
  let τ := moveTops (ι := ι) (ks := ks) (k := k) s hs
  let z₁ : ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k → ℤ := fun x => z (τ.symm x)
  have hz₁ : ∀ x, z₁ (D₁.pair x) = -z₁ x := by
    intro x
    obtain ⟨y, rfl⟩ := τ.surjective x
    simp only [z₁]
    rw [hD, Equiv.symm_apply_apply, hz, Equiv.symm_apply_apply]
  have hbot : ∀ j (q : Fin (l j + l j)), (q : ℕ) < l j →
      z₁ (cutBox l ks k j q) = z (cutBox l ks k j q) := fun j q h =>
    congrArg z ((Equiv.symm_apply_eq τ).2 (moveTop_bottom hs h).symm)
  let B : κ → ℤ := fun j => ∑ p : Fin (l j), z (cutBox l ks k j (Fin.castAdd _ p))
  let T : κ → ℤ := fun j => ∑ p : Fin (l j), z (cutBox l ks k j (Fin.natAdd _ p))
  have hBT : ∀ j, B j + T j = 0 := fun j =>
    (Fin.sum_univ_add _).symm.trans (hin (toLex (Sum.inr j)))
  let S : κ → ℤ := fun j => ∑ q : Fin (l j + l j), z₁ (cutBox l ks k j q)
  have hS : ∀ j, S (s j) = B (s j) + T j := by
    intro j
    refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) (Fintype.sum_congr _ _ fun p => ?_) ?_)
    · exact hbot _ _ p.isLt
    · refine (Equiv.sum_comp (finCongr (hs j).symm) _).symm.trans
        (Fintype.sum_congr _ _ fun p => ?_)
      refine congrArg z ((Equiv.symm_apply_eq τ).2 ?_)
      refine Eq.trans ?_ (moveTop_top hs (Nat.le_add_right _ _)).symm
      exact cutBox_congr rfl (by simp [hs])
  have hS' : ∀ j, S (s j) = T j - T (s j) := fun j => by
    rw [hS, eq_sub_iff_add_eq, add_right_comm, hBT, zero_add]
  have hclosed : ∀ j, (∀ q, D₁.pair (cutBox l ks k j q) = cutBox l ks k j q.rev) → S j = 0 := by
    intro j hj
    have h : S j = -S j := by
      refine (Equiv.sum_comp Fin.revPerm _).symm.trans ((Fintype.sum_congr _ _ fun q => ?_).trans
        (Finset.sum_neg_distrib _))
      rw [Fin.revPerm_apply, ← hj, hz₁]
    omega
  have hS0 : ∀ j, S j = 0 := by
    intro j
    by_cases hj : ∀ q, D₁.pair (cutBox l ks k j q) = cutBox l ks k j q.rev
    · exact hclosed j hj
    push Not at hj
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => t i = t j), S i = S j := by
      refine Finset.sum_eq_single j (fun i hi hij => hclosed i ?_) fun h => absurd (by simp) h
      by_contra hi'
      push Not at hi'
      exact hij (hopen i j (Finset.mem_filter.1 hi).2 hi' hj)
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => t i = t j), S i = 0 := by
      have h3 : ∀ F : κ → ℤ, ∑ i ∈ Finset.univ.filter (fun i => t i = t j), F (s i) =
          ∑ i ∈ Finset.univ.filter (fun i => t i = t j), F i := fun F =>
        Finset.sum_equiv s (by simp [ht]) fun _ _ => rfl
      rw [← h3, Finset.sum_congr rfl fun i _ => hS' i, Finset.sum_sub_distrib, h3, sub_self]
    exact h1.symm.trans h2
  have hT : ∀ j, B (s j) = B j := fun j => by
    have h1 := hS0 (s j)
    have h2 := hBT j
    rw [hS] at h1
    omega
  obtain ⟨g₁, hg₁, hgz⟩ := h₁.exists_potential (fun x => (z₁ x : ℚ))
    (fun x => by rw [hz₁, Int.cast_neg])
    (by exact_mod_cast hout)
    (by
      rintro (i | j)
      · exact_mod_cast hin (toLex (Sum.inl i))
      · exact_mod_cast hS0 j)
  have hrot : ∀ y, g₁ (rotPerm _ _ _ y) = g₁ y - z₁ y := fun y => by
    have h := hg₁ (D₁.pair y)
    rw [D₁.pair_pair] at h
    rw [hgz, sub_sub_cancel, h]
  -- the boxes of a chain get one value at their first point
  let G : κ → ℚ := fun j => if h : 0 < l j + l j then g₁ (cutBox l ks k j ⟨0, h⟩) else 0
  let O : κ → Prop := fun j => ∃ q, D₁.pair (cutBox l ks k j q) ≠ cutBox l ks k j q.rev
  let Λ : γ → ℚ := fun c => if h : ∃ j, t j = c ∧ O j then G h.choose else 0
  have hΛ : ∀ j, O j → Λ (t j) = G j := fun j hj => by
    have h : ∃ i, t i = t j ∧ O i := ⟨j, rfl, hj⟩
    simp only [Λ, dif_pos h]
    rw [hopen _ _ h.choose_spec.1 h.choose_spec.2 hj]
  let C : ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k → ℚ := fun
    | Sum.inl _ => 0
    | Sum.inr ⟨Sum.inl _, _⟩ => 0
    | Sum.inr ⟨Sum.inr j, _⟩ => Λ (t j) - G j
  have hCold : ∀ x : ArcEnd ι ks k, C (cutOld l x) = 0 := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have hCrot : ∀ y, C (rotPerm _ _ _ y) = C y := by
    rintro (q | ⟨i | j, p⟩) <;> rfl
  have hCopen : ∀ y, (∀ j q, y = cutBox l ks k j q → O j) → C y = 0 := by
    intro y hy
    induction y using cut_cases with
    | old x => exact hCold x
    | box j q => exact sub_eq_zero.2 (hΛ j (hy j q rfl))
  have hCpair : ∀ y, C (D₁.pair y) = C y := by
    intro y
    by_cases h : ∃ j q, y = cutBox l ks k j q ∧ ¬ O j
    · obtain ⟨j, q, rfl, hj⟩ := h
      exact congrArg C (not_not.1 fun h => hj ⟨q, h⟩)
    · push Not at h
      refine (hCopen _ fun j q hy => ?_).trans (hCopen y h).symm
      by_contra hj
      have h' : y = cutBox l ks k j q.rev := by
        rw [← D₁.pair_pair y, hy]
        exact not_not.1 fun h => hj ⟨q, h⟩
      exact hj (h j _ h')
  let g : ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k → ℚ := fun x => g₁ x + C x
  have hpart : ∀ j a (ha : a < l j + l j), a ≤ l j → g (cutBox l ks k j ⟨a, ha⟩) =
      Λ (t j) - ∑ i ∈ Finset.range a, if h : i < l j then
        (z (cutBox l ks k j (Fin.castAdd _ ⟨i, h⟩)) : ℚ) else 0 := by
    intro j a
    induction a with
    | zero =>
      intro ha _
      have hG : G j = g₁ (cutBox l ks k j ⟨0, ha⟩) := dif_pos ha
      change _ + (Λ (t j) - G j) = _
      simp [hG]
    | succ a ih =>
      intro ha ha'
      have h := hrot (cutBox l ks k j ⟨a, by omega⟩)
      rw [Finset.sum_range_succ, ← sub_sub, ← ih (by omega) (by omega), dif_pos (by omega)]
      have hr : rotPerm _ _ _ (cutBox l ks k j ⟨a, by omega⟩) = cutBox l ks k j ⟨a + 1, ha⟩ :=
        (rotPerm_cutBox j _).trans
          (cutBox_congr rfl (by rw [val_finRotate, if_neg (by simp; omega)]))
      rw [hr, hbot j _ (by simp; omega)] at h
      simp only [g, h]
      exact sub_add_eq_add_sub _ _ _
  have hlast : ∀ j (h : l j < l j + l j), g (cutBox l ks k j ⟨l j, h⟩) = Λ (t j) - B j := by
    intro j h
    rw [hpart j _ h le_rfl, Finset.sum_range]
    simp [B]
  have hτ : ∀ y, g (τ (rotPerm _ _ _ y)) = g (rotPerm _ _ _ (τ y)) := by
    intro y
    induction y using cut_cases with
    | old x => rw [rotPerm_cutOld, show τ (cutOld l x) = _ from moveTop_old hs x, rotPerm_cutOld,
        show τ (cutOld l _) = _ from moveTop_old hs _]
    | box j q =>
      rw [rotPerm_cutBox]
      rcases lt_or_ge (q : ℕ) (l j) with h | h
      · rw [show τ (cutBox l ks k j q) = _ from moveTop_bottom hs h, rotPerm_cutBox]
        have hq : (finRotate _ q : ℕ) = q + 1 := by rw [val_finRotate, if_neg (by omega)]
        rcases lt_or_ge ((finRotate _ q : Fin _) : ℕ) (l j) with h' | h'
        · rw [show τ (cutBox l ks k j _) = _ from moveTop_bottom hs h']
        · rw [show τ (cutBox l ks k j _) = _ from moveTop_top hs h',
            cutBox_congr rfl (q' := ⟨l (s j), by have := hs j; omega⟩) (show (_ : ℕ) = l (s j) by
              have := hs j
              change (finRotate _ q : ℕ) = _
              omega), hlast,
            cutBox_congr (j := j) rfl (q' := ⟨l j, by omega⟩) (show (_ : ℕ) = l j by omega), hlast,
            ht, hT]
      · rw [show τ (cutBox l ks k j q) = _ from moveTop_top hs h, rotPerm_cutBox]
        rcases lt_or_ge ((finRotate _ q : Fin _) : ℕ) (l j) with h' | h'
        · have hq : (finRotate _ q : ℕ) = 0 := by
            rw [val_finRotate] at h' ⊢
            split_ifs at h' ⊢ with hq
            · rfl
            · omega
          have := hs j
          rw [show τ (cutBox l ks k j _) = _ from moveTop_bottom hs h',
            cutBox_congr rfl (q' := ⟨0, by omega⟩) hq, hpart _ _ _ (Nat.zero_le _),
            cutBox_congr (j := s j) rfl (q' := ⟨0, by omega⟩) (by
              rw [val_finRotate] at hq ⊢
              simp only [Fin.val_cast, hs]
              exact hq), hpart _ _ _ (Nat.zero_le _), ht]
          simp
        · rw [show τ (cutBox l ks k j _) = _ from moveTop_top hs h']
          refine congrArg g (cutBox_congr rfl ?_)
          rw [Fin.val_cast, val_finRotate, val_finRotate]
          simp only [Fin.val_cast, hs]
  refine ⟨fun x => g (τ x), fun x => ?_, fun x => ?_⟩
  · change g (τ _) = g (τ x)
    rw [hτ, ← hD]
    change g₁ _ + C _ = g₁ _ + C _
    rw [hg₁, hCrot, hCpair]
  · change _ = g (τ x) - g (τ _)
    rw [← hD]
    change _ = g₁ _ + C _ - (g₁ _ + C _)
    rw [hCpair, add_sub_add_right_eq_sub, ← hgz]
    simp [z₁]

end FurtherNotions.CutCable
