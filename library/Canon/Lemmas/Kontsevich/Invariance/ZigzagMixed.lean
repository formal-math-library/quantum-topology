/-
The mixed parts of the integral of a word in a picture with a zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordBlock
import Canon.Lemmas.Kontsevich.Invariance.ZigzagSlabBound
import Canon.Lemmas.Kontsevich.Invariance.ZigzagOuter
import Canon.Lemmas.Kontsevich.Invariance.ZigzagKappa
import Canon.Lemmas.Kontsevich.Invariance.ZigzagRegroup
import Canon.Lemmas.Kontsevich.Invariance.WordTip

/-!
# The mixed parts of a word integral

In the picture with a zigzag of size `ε` the integral of a word of chords is cut into the parts
in which a first piece `u` of the word lies above the zigzag, a second piece `z` at the heights
of the zigzag and a third piece `v` below it.  If a chord of `z` has a foot outside the three
edges of the zigzag, the part is `O(ε)`: the integrals of `u` and `v` are bounded and the
integral of `z` is at most a constant times `ε`.  The bounds need guards for the chords at the
critical points, and the guards come from the absence of isolated chords in the diagram of the
whole word; the work of this file is to find each guard in the right piece of the word.

## Main results

* `Kontsevich.Invariance.eq_finRotate_of_zigCollapse_eq`: consecutive edges of the curve lift to
  consecutive edges of the curve with a zigzag.
* `Kontsevich.Invariance.zigUp_finRotate`: the directions of the curve with a zigzag alternate.
* `Kontsevich.Invariance.Picture.IsMorseLike.exists_norm_zigzag_mixed_le`: the bound `C ε`.
-/

open scoped ContDiff Topology

open MeasureTheory Set Filter ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

variable {c : ℕ}

/-- Two edges of the curve with a zigzag that meet the zigzag at most in the end edge number
`κ` and come from the same edge of the curve are equal. -/
theorem eq_of_zigCollapse_eq (e₀ : Fin c) {κ : ℕ} {a b : Fin (c + 2)}
    (ha : InZig e₀ a → (a : ℕ) = κ) (hb : InZig e₀ b → (b : ℕ) = κ)
    (h : zigCollapse e₀ a = zigCollapse e₀ b) : a = b := by
  by_contra hne
  obtain ⟨h1, h2⟩ := inZig_of_zigCollapse_eq e₀ hne h
  exact hne (Fin.ext ((ha h1).trans (hb h2).symm))

/-- Two edges of the curve with a zigzag that meet the zigzag at most in the end edge number
`κ` and come from two consecutive edges of the curve are consecutive, unless the critical point
between the two edges of the curve is the end of the edge `e₀` on the side of the other end
edge of the zigzag. -/
theorem eq_finRotate_of_zigCollapse_eq (e₀ : Fin c) {κ : ℕ} {a b : Fin (c + 2)}
    (ha : InZig e₀ a → (a : ℕ) = κ) (hb : InZig e₀ b → (b : ℕ) = κ)
    (hab : zigCollapse e₀ b = finRotate c (zigCollapse e₀ a))
    (h1 : κ = e₀ + 2 → finRotate c (zigCollapse e₀ a) ≠ e₀)
    (h2 : κ = e₀ → zigCollapse e₀ a ≠ e₀) (hκ : κ = e₀ ∨ κ = e₀ + 2) :
    b = finRotate (c + 2) a := by
  have hA := val_zigCollapse e₀ a
  have hB := val_zigCollapse e₀ b
  have hR := val_finRotate (zigCollapse e₀ a)
  have hab' : ((zigCollapse e₀ b : Fin c) : ℕ) =
      ((finRotate c (zigCollapse e₀ a) : Fin c) : ℕ) := by rw [hab]
  have h1' : κ = e₀ + 2 → ((finRotate c (zigCollapse e₀ a) : Fin c) : ℕ) ≠ e₀ :=
    fun hk h => h1 hk (Fin.ext h)
  have h2' : κ = e₀ → ((zigCollapse e₀ a : Fin c) : ℕ) ≠ e₀ := fun hk h => h2 hk (Fin.ext h)
  have hlt := (zigCollapse e₀ a).2
  have ha2 := a.2
  have hb2 := b.2
  have he := e₀.2
  unfold InZig at ha hb
  apply Fin.ext
  rw [val_finRotate]
  generalize ((finRotate c (zigCollapse e₀ a) : Fin c) : ℕ) = R at hR hab' h1'
  generalize ((zigCollapse e₀ a : Fin c) : ℕ) = A at hA hR h2' hlt
  generalize ((zigCollapse e₀ b : Fin c) : ℕ) = B at hB hab'
  split_ifs at hA hB hR ⊢ <;> omega

/-- Away from the first two edges of the zigzag, the edge after an edge of the curve with a
zigzag comes from the edge after the edge from which it comes. -/
theorem zigCollapse_finRotate (e₀ : Fin c) {k : Fin (c + 2)} (h0 : (k : ℕ) ≠ e₀)
    (h1 : (k : ℕ) ≠ e₀ + 1) :
    zigCollapse e₀ (finRotate (c + 2) k) = finRotate c (zigCollapse e₀ k) := by
  have hA := val_zigCollapse e₀ k
  have hB := val_zigCollapse e₀ (finRotate (c + 2) k)
  have hR := val_finRotate (zigCollapse e₀ k)
  have hR' := val_finRotate k
  have hk := k.2
  have he := e₀.2
  have hlt := (zigCollapse e₀ k).2
  apply Fin.ext
  generalize ((finRotate c (zigCollapse e₀ k) : Fin c) : ℕ) = R at hR ⊢
  generalize ((zigCollapse e₀ k : Fin c) : ℕ) = A at hA hR hlt
  generalize ((zigCollapse e₀ (finRotate (c + 2) k) : Fin c) : ℕ) = B at hB ⊢
  generalize ((finRotate (c + 2) k : Fin (c + 2)) : ℕ) = K at hB hR'
  split_ifs at hA hB hR hR' <;> omega

/-- The directions of the edges of the curve with a zigzag alternate if those of the curve
do. -/
theorem zigUp_finRotate (up : Fin c → Bool) (e₀ : Fin c)
    (hup : ∀ e, up (finRotate c e) = !up e) (k : Fin (c + 2)) :
    zigUp up e₀ (finRotate (c + 2) k) = !zigUp up e₀ k := by
  have hR := val_finRotate k
  have hk := k.2
  have he := e₀.2
  by_cases h0 : (k : ℕ) = e₀
  · rw [(zigUp_of_val_eq up e₀).1 h0,
      (zigUp_of_val_eq up e₀).2 (by rw [hR, if_neg (by omega)]; omega)]
  · by_cases h1 : (k : ℕ) = e₀ + 1
    · have h2 : ((finRotate (c + 2) k : Fin (c + 2)) : ℕ) = e₀ + 2 := by
        rw [hR, if_neg (by omega)]
        omega
      rw [(zigUp_of_val_eq up e₀).2 h1, Bool.not_not, zigUp_of_ne up e₀ (by omega),
        (zigCollapse_eq_self_iff e₀ _).2 ⟨by omega, by omega⟩]
    · have h2 : ((finRotate (c + 2) k : Fin (c + 2)) : ℕ) ≠ e₀ + 1 := by
        rw [hR]
        split_ifs <;> omega
      rw [zigUp_of_ne up e₀ h1, zigUp_of_ne up e₀ h2, zigCollapse_finRotate e₀ h0 h1, hup]

/-- A letter of the first part of a word made of two parts is a letter of the word. -/
theorem exists_get_append_left {α : Type*} (u r : List α) (i : Fin u.length) :
    ∃ I : Fin (u ++ r).length, (I : ℕ) = i ∧ (u ++ r).get I = u.get i := by
  refine ⟨⟨i, by rw [List.length_append]; omega⟩, rfl, ?_⟩
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left i.2

/-- A letter of the second part of a word made of two parts is a letter of the word. -/
theorem exists_get_append_right {α : Type*} (p v : List α) (i : Fin v.length) :
    ∃ I : Fin (p ++ v).length, (I : ℕ) = p.length + i ∧ (p ++ v).get I = v.get i := by
  refine ⟨⟨p.length + i, by rw [List.length_append]; omega⟩, rfl, ?_⟩
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right (by omega)]
  simp

/-- A letter of a word made of two parts is a letter of one of the parts. -/
theorem get_append_cases {α : Type*} (u r : List α) (I : Fin (u ++ r).length) :
    (∃ i : Fin u.length, (I : ℕ) = i ∧ (u ++ r).get I = u.get i) ∨
      ∃ i : Fin r.length, (I : ℕ) = u.length + i ∧ (u ++ r).get I = r.get i := by
  have hI : (I : ℕ) < u.length + r.length := lt_of_lt_of_eq I.2 List.length_append
  by_cases h : (I : ℕ) < u.length
  · refine Or.inl ⟨⟨I, h⟩, rfl, ?_⟩
    simp only [List.get_eq_getElem]
    exact List.getElem_append_left h
  · refine Or.inr ⟨⟨I - u.length, by omega⟩, by simp only; omega, ?_⟩
    simp only [List.get_eq_getElem]
    exact List.getElem_append_right (by omega)

/-- **Lifting a critical point and its guard.**  In a word on the curve with a zigzag whose
diagram has no isolated chord, let a chord meet the zigzag at most in the end edge number `κ`
and join, after the zigzag is removed, the two edges at the critical point number `e` of the
curve, which is not the end of the edge `e₀` on the side of the other end edge of the zigzag.
Then the chord joins two consecutive edges of the curve with a zigzag, and it has a guard in
the word. -/
theorem exists_guard_lift (up : Fin c → Bool) (e₀ : Fin c)
    (hup : ∀ e, up (finRotate c e) = !up e) {m : ℕ} (W : Fin m → Fin (c + 2) × Fin (c + 2))
    (hW : ∀ i, (W i).1 ≠ (W i).2) (hD : ¬ (wordDiagram (zigUp up e₀) W).HasIsolatedChord)
    {κ : ℕ} (hκ : κ = e₀ ∨ κ = e₀ + 2) (J : Fin m)
    (hJ : ∀ g, (g = (W J).1 ∨ g = (W J).2) → InZig e₀ g → (g : ℕ) = κ) (e : Fin c)
    (hj : Prod.map (zigCollapse e₀) (zigCollapse e₀) (W J) = (e, finRotate c e) ∨
      Prod.map (zigCollapse e₀) (zigCollapse e₀) (W J) = (finRotate c e, e))
    (h1 : κ = e₀ + 2 → finRotate c e ≠ e₀) (h2 : κ = e₀ → e ≠ e₀) :
    ∃ (a : Fin (c + 2)) (I : Fin m), zigCollapse e₀ a = e ∧
      zigCollapse e₀ (finRotate (c + 2) a) = finRotate c e ∧
      (InZig e₀ a → (a : ℕ) = κ) ∧
      (InZig e₀ (finRotate (c + 2) a) → ((finRotate (c + 2) a : Fin (c + 2)) : ℕ) = κ) ∧
      (if up e then I < J else J < I) ∧
      ((W I).1 = a ∨ (W I).2 = a ∨ (W I).1 = finRotate (c + 2) a ∨
        (W I).2 = finRotate (c + 2) a) ∧
      ¬ (W I = (a, finRotate (c + 2) a) ∨ W I = (finRotate (c + 2) a, a)) := by
  obtain ⟨a, b, hq, hca, hcb⟩ : ∃ a b, (W J = (a, b) ∨ W J = (b, a)) ∧
      zigCollapse e₀ a = e ∧ zigCollapse e₀ b = finRotate c e := by
    rcases hj with h | h
    · exact ⟨(W J).1, (W J).2, Or.inl rfl, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
    · exact ⟨(W J).2, (W J).1, Or.inr rfl, (Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
  have ha : InZig e₀ a → (a : ℕ) = κ := by
    rcases hq with h | h
    · exact hJ a (Or.inl (by rw [h]))
    · exact hJ a (Or.inr (by rw [h]))
  have hb : InZig e₀ b → (b : ℕ) = κ := by
    rcases hq with h | h
    · exact hJ b (Or.inr (by rw [h]))
    · exact hJ b (Or.inl (by rw [h]))
  have hba : b = finRotate (c + 2) a :=
    eq_finRotate_of_zigCollapse_eq e₀ ha hb (by rw [hcb, hca]) (by rw [hca]; exact h1)
      (by rw [hca]; exact h2) hκ
  subst hba
  have ha1 : (a : ℕ) ≠ e₀ + 1 := by
    intro h
    have := ha ⟨by omega, by omega⟩
    omega
  have hzu : zigUp up e₀ a = up e := by rw [zigUp_of_ne up e₀ ha1, hca]
  obtain ⟨I, hI1, hI2, hI3⟩ := exists_guard_of_not_hasIsolatedChord (zigUp up e₀) W hW hD a J
    (zigUp_finRotate up e₀ hup a) hq
  rw [hzu] at hI1
  exact ⟨a, I, hca, hcb, ha, hb, hI1, hI2, hI3⟩

/-- The letters of the image of a word under a map. -/
theorem get_map_eq {α β : Type*} (f : α → β) (l : List α) (j : Fin (l.map f).length) :
    ∃ j' : Fin l.length, (j' : ℕ) = j ∧ (l.map f).get j = f (l.get j') := by
  refine ⟨⟨j, lt_of_lt_of_eq j.2 (List.length_map f)⟩, rfl, ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]

/-- The letter of the image of a word under a map at the place of a letter of the word. -/
theorem exists_get_map_eq {α β : Type*} (f : α → β) (l : List α) (i : Fin l.length) :
    ∃ i' : Fin (l.map f).length, (i' : ℕ) = i ∧ (l.map f).get i' = f (l.get i) := by
  refine ⟨⟨i, lt_of_lt_of_eq i.2 (List.length_map f).symm⟩, rfl, ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]

section guards

variable {M : Picture}

/-- **Guards above the zigzag.**  Let `u ++ r` be a word on the curve with a zigzag whose
diagram has no isolated chord, `u` a word of chords above the zigzag, and let every edge of a
chord of `r` come from an edge of the curve that begins below the level `h₁` of the zigzag.
Then in the word `u` with the zigzag removed every chord that joins the two edges at a critical
point above `h₁` has a guard. -/
theorem Picture.IsMorseLike.exists_guard_zigCollapse_above (hM : M.IsMorseLike) (e₀ : Fin M.c)
    {h₁ : ℝ} (he₀ : M.Alive e₀ h₁) (u r : List (Fin (M.c + 2) × Fin (M.c + 2)))
    (hl : ∀ q ∈ u ++ r, q.1 ≠ q.2)
    (hD : ¬ (wordDiagram (zigUp M.up e₀) (u ++ r).get).HasIsolatedChord)
    (hu : IsAboveWord M.up e₀ u)
    (hr : ∀ q ∈ r, ∀ g, (g = q.1 ∨ g = q.2) → M.lo (zigCollapse e₀ g) < h₁)
    (e : Fin M.c) (j : Fin (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).length)
    (he : h₁ < M.tipLevel e)
    (hj : (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get j = (e, finRotate M.c e) ∨
      (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get j = (finRotate M.c e, e)) :
    ∃ i, (if M.up e then i < j else j < i) ∧
      (((u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).1 = e ∨
        ((u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).2 = e ∨
        ((u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).1 = finRotate M.c e ∨
        ((u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).2 = finRotate M.c e) ∧
      ¬ ((u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i = (e, finRotate M.c e) ∨
        (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i = (finRotate M.c e, e)) := by
  obtain ⟨j', hj'v, hj'⟩ := get_map_eq (Prod.map (zigCollapse e₀) (zigCollapse e₀)) u j
  obtain ⟨J, hJv, hJ⟩ := exists_get_append_left u r j'
  rw [hj'] at hj
  -- the critical point is not the lower end of the edge `e₀`
  have h1 : (if M.up e₀ then (e₀ : ℕ) + 2 else e₀) = e₀ + 2 → finRotate M.c e ≠ e₀ := by
    intro hk hrot
    have hup : M.up e₀ = true := by
      by_contra hn
      rw [if_neg hn] at hk
      omega
    have hue : M.up e = false := by
      have h := hM.up_succ e
      rw [show M.succ e = e₀ from hrot, hup] at h
      simpa using h.symm
    have hlo := hM.lo_succ e hue
    rw [show M.succ e = e₀ from hrot] at hlo
    have hlev : M.tipLevel e = M.lo e := by
      unfold Picture.tipLevel
      rw [if_neg (by simp [hue])]
    rw [hlev, ← hlo] at he
    exact lt_irrefl _ (he.trans he₀.1)
  have h2 : (if M.up e₀ then (e₀ : ℕ) + 2 else e₀) = e₀ → e ≠ e₀ := by
    intro hk hee
    have hup : ¬ M.up e₀ = true := by
      intro hn
      rw [if_pos hn] at hk
      omega
    have hlev : M.tipLevel e = M.lo e₀ := by
      unfold Picture.tipLevel
      rw [hee, if_neg hup]
    rw [hlev] at he
    exact lt_irrefl _ (he.trans he₀.1)
  have hκ : (if M.up e₀ then (e₀ : ℕ) + 2 else e₀) = e₀ ∨
      (if M.up e₀ then (e₀ : ℕ) + 2 else e₀) = e₀ + 2 := by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨a, I, hca, hcb, ha, hb, hI1, hI2, hI3⟩ := exists_guard_lift M.up e₀ hM.up_succ
    (u ++ r).get (fun i => hl _ (List.get_mem _ i)) hD hκ J
    (by rw [hJ]; exact fun g hg => hu _ (List.get_mem u j') g hg) e (by rw [hJ]; exact hj)
    h1 h2
  rcases get_append_cases u r I with ⟨i, hiv, hi⟩ | ⟨i, hiv, hi⟩
  · -- the guard is a chord of `u`
    obtain ⟨i', hi'v, hi'⟩ := exists_get_map_eq (Prod.map (zigCollapse e₀) (zigCollapse e₀)) u i
    rw [hi] at hI2 hI3
    have hi1 := hu _ (List.get_mem u i) (u.get i).1 (Or.inl rfl)
    have hi2 := hu _ (List.get_mem u i) (u.get i).2 (Or.inr rfl)
    refine ⟨i', ?_, ?_, ?_⟩
    · split_ifs at hI1 ⊢
      · exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
      · exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
    · rw [hi']
      rcases hI2 with h | h | h | h
      · exact Or.inl (by rw [Prod.map_fst, h, hca])
      · exact Or.inr (Or.inl (by rw [Prod.map_snd, h, hca]))
      · exact Or.inr (Or.inr (Or.inl (by rw [Prod.map_fst, h, hcb])))
      · exact Or.inr (Or.inr (Or.inr (by rw [Prod.map_snd, h, hcb])))
    · rw [hi']
      intro hcon
      apply hI3
      rcases hcon with h | h
      · exact Or.inl (Prod.ext
          (eq_of_zigCollapse_eq e₀ hi1 ha ((Prod.mk.inj h).1.trans hca.symm))
          (eq_of_zigCollapse_eq e₀ hi2 hb ((Prod.mk.inj h).2.trans hcb.symm)))
      · exact Or.inr (Prod.ext
          (eq_of_zigCollapse_eq e₀ hi1 hb ((Prod.mk.inj h).1.trans hcb.symm))
          (eq_of_zigCollapse_eq e₀ hi2 ha ((Prod.mk.inj h).2.trans hca.symm)))
  · -- the guard is a chord of `r`: it lies after the chord, at a minimum above `h₁`
    exfalso
    have hue : M.up e = false := by
      by_contra hn
      rw [if_pos (by simpa using hn)] at hI1
      have := Fin.lt_def.1 hI1
      have := j'.2
      omega
    have hlev : M.tipLevel e = M.lo e := by
      unfold Picture.tipLevel
      rw [if_neg (by simp [hue])]
    have hlo : M.lo (finRotate M.c e) = M.lo e := hM.lo_succ e hue
    rw [hlev] at he
    have hmem := List.get_mem r i
    rw [hi] at hI2
    rcases hI2 with h | h | h | h
    · have h3 := hr _ hmem (r.get i).1 (Or.inl rfl)
      rw [h, hca] at h3
      exact lt_irrefl _ (he.trans h3)
    · have h3 := hr _ hmem (r.get i).2 (Or.inr rfl)
      rw [h, hca] at h3
      exact lt_irrefl _ (he.trans h3)
    · have h3 := hr _ hmem (r.get i).1 (Or.inl rfl)
      rw [h, hcb, hlo] at h3
      exact lt_irrefl _ (he.trans h3)
    · have h3 := hr _ hmem (r.get i).2 (Or.inr rfl)
      rw [h, hcb, hlo] at h3
      exact lt_irrefl _ (he.trans h3)

/-- **Guards below the zigzag.**  Let `p ++ v` be a word on the curve with a zigzag whose
diagram has no isolated chord, `v` a word of chords below the zigzag, and let every edge of a
chord of `p` come from an edge of the curve that ends above the level `h₁` of the zigzag.
Then in the word `v` with the zigzag removed every chord that joins the two edges at a critical
point below `h₁` has a guard. -/
theorem Picture.IsMorseLike.exists_guard_zigCollapse_below (hM : M.IsMorseLike) (e₀ : Fin M.c)
    {h₁ : ℝ} (he₀ : M.Alive e₀ h₁) (p v : List (Fin (M.c + 2) × Fin (M.c + 2)))
    (hl : ∀ q ∈ p ++ v, q.1 ≠ q.2)
    (hD : ¬ (wordDiagram (zigUp M.up e₀) (p ++ v).get).HasIsolatedChord)
    (hv : IsBelowWord M.up e₀ v)
    (hp : ∀ q ∈ p, ∀ g, (g = q.1 ∨ g = q.2) → h₁ < M.hi (zigCollapse e₀ g))
    (e : Fin M.c) (j : Fin (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).length)
    (he : M.tipLevel e < h₁)
    (hj : (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get j = (e, finRotate M.c e) ∨
      (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get j = (finRotate M.c e, e)) :
    ∃ i, (if M.up e then i < j else j < i) ∧
      (((v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).1 = e ∨
        ((v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).2 = e ∨
        ((v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).1 = finRotate M.c e ∨
        ((v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i).2 = finRotate M.c e) ∧
      ¬ ((v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i = (e, finRotate M.c e) ∨
        (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get i = (finRotate M.c e, e)) := by
  obtain ⟨j', hj'v, hj'⟩ := get_map_eq (Prod.map (zigCollapse e₀) (zigCollapse e₀)) v j
  obtain ⟨J, hJv, hJ⟩ := exists_get_append_right p v j'
  rw [hj'] at hj
  -- the critical point is not the upper end of the edge `e₀`
  have h1 : (if M.up e₀ then (e₀ : ℕ) else e₀ + 2) = e₀ + 2 → finRotate M.c e ≠ e₀ := by
    intro hk hrot
    have hup : M.up e₀ = false := by
      by_contra hn
      rw [if_pos (by simpa using hn)] at hk
      omega
    have hue : M.up e = true := by
      have h := hM.up_succ e
      rw [show M.succ e = e₀ from hrot, hup] at h
      simpa using h.symm
    have hhi := hM.hi_succ e hue
    rw [show M.succ e = e₀ from hrot] at hhi
    have hlev : M.tipLevel e = M.hi e := by
      unfold Picture.tipLevel
      rw [if_pos hue]
    rw [hlev, ← hhi] at he
    exact lt_irrefl _ (he.trans he₀.2)
  have h2 : (if M.up e₀ then (e₀ : ℕ) else e₀ + 2) = e₀ → e ≠ e₀ := by
    intro hk hee
    have hup : M.up e₀ = true := by
      by_contra hn
      rw [if_neg hn] at hk
      omega
    have hlev : M.tipLevel e = M.hi e₀ := by
      unfold Picture.tipLevel
      rw [hee, if_pos hup]
    rw [hlev] at he
    exact lt_irrefl _ (he.trans he₀.2)
  have hκ : (if M.up e₀ then (e₀ : ℕ) else e₀ + 2) = e₀ ∨
      (if M.up e₀ then (e₀ : ℕ) else e₀ + 2) = e₀ + 2 := by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨a, I, hca, hcb, ha, hb, hI1, hI2, hI3⟩ := exists_guard_lift M.up e₀ hM.up_succ
    (p ++ v).get (fun i => hl _ (List.get_mem _ i)) hD hκ J
    (by rw [hJ]; exact fun g hg => hv _ (List.get_mem v j') g hg) e (by rw [hJ]; exact hj)
    h1 h2
  rcases get_append_cases p v I with ⟨i, hiv, hi⟩ | ⟨i, hiv, hi⟩
  · -- the guard is a chord of `p`: it lies before the chord, at a maximum below `h₁`
    exfalso
    have hue : M.up e = true := by
      by_contra hn
      rw [if_neg hn] at hI1
      have := Fin.lt_def.1 hI1
      have := i.2
      omega
    have hlev : M.tipLevel e = M.hi e := by
      unfold Picture.tipLevel
      rw [if_pos hue]
    have hhi : M.hi (finRotate M.c e) = M.hi e := hM.hi_succ e hue
    rw [hlev] at he
    have hmem := List.get_mem p i
    rw [hi] at hI2
    rcases hI2 with h | h | h | h
    · have h3 := hp _ hmem (p.get i).1 (Or.inl rfl)
      rw [h, hca] at h3
      exact lt_irrefl _ (he.trans h3)
    · have h3 := hp _ hmem (p.get i).2 (Or.inr rfl)
      rw [h, hca] at h3
      exact lt_irrefl _ (he.trans h3)
    · have h3 := hp _ hmem (p.get i).1 (Or.inl rfl)
      rw [h, hcb, hhi] at h3
      exact lt_irrefl _ (he.trans h3)
    · have h3 := hp _ hmem (p.get i).2 (Or.inr rfl)
      rw [h, hcb, hhi] at h3
      exact lt_irrefl _ (he.trans h3)
  · -- the guard is a chord of `v`
    obtain ⟨i', hi'v, hi'⟩ := exists_get_map_eq (Prod.map (zigCollapse e₀) (zigCollapse e₀)) v i
    rw [hi] at hI2 hI3
    have hi1 := hv _ (List.get_mem v i) (v.get i).1 (Or.inl rfl)
    have hi2 := hv _ (List.get_mem v i) (v.get i).2 (Or.inr rfl)
    refine ⟨i', ?_, ?_, ?_⟩
    · split_ifs at hI1 ⊢
      · exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
      · exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
    · rw [hi']
      rcases hI2 with h | h | h | h
      · exact Or.inl (by rw [Prod.map_fst, h, hca])
      · exact Or.inr (Or.inl (by rw [Prod.map_snd, h, hca]))
      · exact Or.inr (Or.inr (Or.inl (by rw [Prod.map_fst, h, hcb])))
      · exact Or.inr (Or.inr (Or.inr (by rw [Prod.map_snd, h, hcb])))
    · rw [hi']
      intro hcon
      apply hI3
      rcases hcon with h | h
      · exact Or.inl (Prod.ext
          (eq_of_zigCollapse_eq e₀ hi1 ha ((Prod.mk.inj h).1.trans hca.symm))
          (eq_of_zigCollapse_eq e₀ hi2 hb ((Prod.mk.inj h).2.trans hcb.symm)))
      · exact Or.inr (Prod.ext
          (eq_of_zigCollapse_eq e₀ hi1 hb ((Prod.mk.inj h).1.trans hcb.symm))
          (eq_of_zigCollapse_eq e₀ hi2 ha ((Prod.mk.inj h).2.trans hca.symm)))

end guards

/-- **Guards in the zigzag.**  In a word `u ++ z ++ v` on the curve with a zigzag whose diagram
has no isolated chord, with `u` a word of chords above the zigzag and `v` a word of chords below
it, every chord of `z` that joins the two edges at one of the two critical points of the zigzag
has a guard in `z`: a guard in `u` or in `v` would have a foot on an edge of the zigzag that the
chords of `u`, respectively of `v`, do not meet. -/
theorem exists_guard_zigzag_slab (up : Fin c → Bool) (e₀ : Fin c)
    (hup : ∀ e, up (finRotate c e) = !up e) (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hl : ∀ q ∈ u ++ z ++ v, q.1 ≠ q.2)
    (hD : ¬ (wordDiagram (zigUp up e₀) (u ++ z ++ v).get).HasIsolatedChord)
    (hu : IsAboveWord up e₀ u) (hv : IsBelowWord up e₀ v) (k : Fin (c + 2)) (j : Fin z.length)
    (hk : (k : ℕ) = e₀ ∨ (k : ℕ) = e₀ + 1)
    (hj : z.get j = (k, finRotate (c + 2) k) ∨ z.get j = (finRotate (c + 2) k, k)) :
    ∃ i, (if zigUp up e₀ k then i < j else j < i) ∧
      ((z.get i).1 = k ∨ (z.get i).2 = k ∨ (z.get i).1 = finRotate (c + 2) k ∨
        (z.get i).2 = finRotate (c + 2) k) ∧
      ¬ (z.get i = (k, finRotate (c + 2) k) ∨ z.get i = (finRotate (c + 2) k, k)) := by
  obtain ⟨J₀, hJ₀v, hJ₀⟩ := exists_get_append_right u z j
  obtain ⟨J, hJv, hJ⟩ := exists_get_append_left (u ++ z) v J₀
  obtain ⟨I, hI1, hI2, hI3⟩ := exists_guard_of_not_hasIsolatedChord (zigUp up e₀)
    (u ++ z ++ v).get (fun i => hl _ (List.get_mem _ i)) hD k J (zigUp_finRotate up e₀ hup k)
    (by rw [hJ, hJ₀]; exact hj)
  have he := e₀.2
  have hR : ((finRotate (c + 2) k : Fin (c + 2)) : ℕ) = k + 1 := by
    rw [val_finRotate, if_neg (by omega)]
  have hzu := zigUp_of_val_eq up e₀ (k := k)
  have hin : ∀ g : Fin (c + 2), (g = k ∨ g = finRotate (c + 2) k) → InZig e₀ g := by
    rintro g (rfl | rfl)
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  rcases get_append_cases (u ++ z) v I with ⟨i₀, hi₀v, hi₀⟩ | ⟨i, hiv, hi⟩
  · rcases get_append_cases u z i₀ with ⟨i, hiv, hi⟩ | ⟨i, hiv, hi⟩
    · -- a guard in `u` lies before the chord and has a foot on a wrong edge of the zigzag
      exfalso
      have hzk : zigUp up e₀ k = true := by
        by_contra hn
        rw [if_neg hn] at hI1
        have := Fin.lt_def.1 hI1
        have := i.2
        omega
      have key : ∀ g, (g = (u.get i).1 ∨ g = (u.get i).2) →
          (g = k ∨ g = finRotate (c + 2) k) → False := by
        intro g hg hgk
        have hval := hu _ (List.get_mem u i) g hg (hin g hgk)
        rcases hk with hk | hk
        · rw [if_pos (by rw [← hzu.1 hk]; exact hzk)] at hval
          rcases hgk with rfl | rfl <;> omega
        · have hup' : ¬ up e₀ = true := by
            intro hn
            have h := hzu.2 hk
            rw [hzk, hn] at h
            exact absurd h (by decide)
          rw [if_neg hup'] at hval
          rcases hgk with rfl | rfl <;> omega
      rw [hi₀, hi] at hI2
      rcases hI2 with h | h | h | h
      · exact key _ (Or.inl rfl) (Or.inl h)
      · exact key _ (Or.inr rfl) (Or.inl h)
      · exact key _ (Or.inl rfl) (Or.inr h)
      · exact key _ (Or.inr rfl) (Or.inr h)
    · -- the guard is a chord of `z`
      refine ⟨i, ?_, by rw [← hi, ← hi₀]; exact hI2, by rw [← hi, ← hi₀]; exact hI3⟩
      split_ifs at hI1 ⊢
      · exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
      · exact Fin.lt_def.2 (by have := Fin.lt_def.1 hI1; omega)
  · -- a guard in `v` lies after the chord and has a foot on a wrong edge of the zigzag
    exfalso
    have hzk : ¬ zigUp up e₀ k = true := by
      intro hn
      rw [if_pos hn] at hI1
      have := Fin.lt_def.1 hI1
      have := j.2
      have := List.length_append (as := u) (bs := z)
      omega
    have key : ∀ g, (g = (v.get i).1 ∨ g = (v.get i).2) →
        (g = k ∨ g = finRotate (c + 2) k) → False := by
      intro g hg hgk
      have hval := hv _ (List.get_mem v i) g hg (hin g hgk)
      rcases hk with hk | hk
      · rw [if_neg (by rw [← hzu.1 hk]; exact hzk)] at hval
        rcases hgk with rfl | rfl <;> omega
      · have hup' : up e₀ = true := by
          by_contra hn
          apply hzk
          rw [hzu.2 hk]
          simpa using hn
        rw [if_pos hup'] at hval
        rcases hgk with rfl | rfl <;> omega
    rw [hi] at hI2
    rcases hI2 with h | h | h | h
    · exact key _ (Or.inl rfl) (Or.inl h)
    · exact key _ (Or.inr rfl) (Or.inl h)
    · exact key _ (Or.inl rfl) (Or.inr h)
    · exact key _ (Or.inr rfl) (Or.inr h)

section mixed

variable (M : Picture) (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ)

/-- A word with a chord on an edge outside the zigzag that ends at or below the level of the
zigzag has no integral above the zigzag. -/
theorem Picture.zigzag_clipBelow_wordIntegral_eq_zero_of_hi_le {ε : ℝ} (hε : 0 < ε)
    (u : List (Fin (M.c + 2) × Fin (M.c + 2))) {q : Fin (M.c + 2) × Fin (M.c + 2)} (hq : q ∈ u)
    {g : Fin (M.c + 2)} (hg : g = q.1 ∨ g = q.2) (hgz : ¬ InZig e₀ g)
    (hhi : M.hi (zigCollapse e₀ g) ≤ h₁) :
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral u.get = 0 := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hq
  refine Picture.wordIntegral_eq_zero_of_forall_not_alive
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)) u.get j fun t ht => ?_
  have hal : ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).Alive g t := by
    rcases hg with rfl | rfl
    · exact ht.1
    · exact ht.2
  have h1 : max ((M.zigzag Z e₀ h₁ z₀ w ε).lo g) (h₁ + ε) < t := hal.1
  have h2 : t < (M.zigzag Z e₀ h₁ z₀ w ε).hi g := hal.2
  rw [Picture.zigzag_hi_of_not_inZig M Z e₀ h₁ z₀ w ε hgz] at h2
  have h3 := lt_of_le_of_lt (le_max_right _ _) h1
  linarith

/-- A word with a chord on an edge outside the zigzag that begins at or above the level of the
zigzag has no integral below the zigzag. -/
theorem Picture.zigzag_clipAbove_wordIntegral_eq_zero_of_le_lo {ε : ℝ} (hε : 0 < ε)
    (v : List (Fin (M.c + 2) × Fin (M.c + 2))) {q : Fin (M.c + 2) × Fin (M.c + 2)} (hq : q ∈ v)
    {g : Fin (M.c + 2)} (hg : g = q.1 ∨ g = q.2) (hgz : ¬ InZig e₀ g)
    (hlo : h₁ ≤ M.lo (zigCollapse e₀ g)) :
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral v.get = 0 := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hq
  refine Picture.wordIntegral_eq_zero_of_forall_not_alive
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)) v.get j fun t ht => ?_
  have hal : ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).Alive g t := by
    rcases hg with rfl | rfl
    · exact ht.1
    · exact ht.2
  have h1 : (M.zigzag Z e₀ h₁ z₀ w ε).lo g < t := hal.1
  have h2 : t < min ((M.zigzag Z e₀ h₁ z₀ w ε).hi g) (h₁ - ε) := hal.2
  rw [Picture.zigzag_lo_of_not_inZig M Z e₀ h₁ z₀ w ε hgz] at h1
  have h3 := lt_of_lt_of_le h2 (min_le_right _ _)
  linarith

/-- A word with a chord on an edge outside the zigzag that does not live at the level of the
zigzag has no integral over the heights of the zigzag, if the zigzag lies in a window without
critical levels. -/
theorem Picture.zigzag_slab_wordIntegral_eq_zero_of_not_alive {ε d : ℝ} (hd : 0 < d)
    (hεd : ε < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (z : List (Fin (M.c + 2) × Fin (M.c + 2))) {q : Fin (M.c + 2) × Fin (M.c + 2)} (hq : q ∈ z)
    {g : Fin (M.c + 2)} (hg : g = q.1 ∨ g = q.2) (hgz : ¬ InZig e₀ g)
    (hal : ¬ M.Alive (zigCollapse e₀ g) h₁) :
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral z.get =
      0 := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hq
  refine Picture.wordIntegral_eq_zero_of_forall_not_alive
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)) z.get j
    fun t ht => hal ?_
  have hal' : (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive g t := by
    rcases hg with rfl | rfl
    · exact ht.1
    · exact ht.2
  obtain ⟨h1, h2⟩ := M.lt_of_alive_zigzag_slab Z e₀ h₁ z₀ w hεd hwin hgz hal'
  exact ⟨by linarith, by linarith⟩

end mixed

/-- **The mixed parts of a word integral are `O(ε)`.**  In the picture of a Morse knot with a
zigzag of size `ε` on an edge that is straight near a regular level, let a word of chords
without isolated chord be cut into three pieces, the second of which has a chord that does not
join two edges of the zigzag.  Then the product of the integral of the first piece above the
zigzag, of the second piece over the heights of the zigzag and of the third piece below the
zigzag is at most `C ε` for all small `ε`. -/
theorem Picture.IsMorseLike.exists_norm_zigzag_mixed_le {M : Picture} (hM : M.IsMorseLike)
    (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ d : ℝ} (z₀ w : ℂ) (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    (u z v : List (Fin (M.c + 2) × Fin (M.c + 2))) (hl : ∀ q ∈ u ++ z ++ v, q.1 < q.2)
    (hD : ¬ (wordDiagram (zigUp M.up e₀) (u ++ z ++ v).get).HasIsolatedChord)
    (hmix : ∃ q ∈ z, ¬ (InZig e₀ q.1 ∧ InZig e₀ q.2)) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      ‖((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral u.get *
        (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral z.get *
        ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral v.get‖ ≤ C * ε := by
  have hne : ∀ q ∈ u ++ z ++ v, q.1 ≠ q.2 := fun q hq => (hl q hq).ne
  -- the cases in which one of the three integrals vanishes
  by_cases hu : IsAboveWord M.up e₀ u
  swap
  · refine ⟨0, 1, one_pos, fun ε _ => ?_⟩
    rw [M.zigzag_clipBelow_wordIntegral_eq_zero Z e₀ h₁ z₀ w u hu]
    simp
  by_cases hv : IsBelowWord M.up e₀ v
  swap
  · refine ⟨0, 1, one_pos, fun ε _ => ?_⟩
    rw [M.zigzag_clipAbove_wordIntegral_eq_zero Z e₀ h₁ z₀ w v hv]
    simp
  by_cases hual : ∀ q ∈ u, ∀ g, (g = q.1 ∨ g = q.2) → ¬ InZig e₀ g →
      h₁ < M.hi (zigCollapse e₀ g)
  swap
  · simp only [not_forall] at hual
    obtain ⟨q, hq, g, hg, hgz, hhi⟩ := hual
    refine ⟨0, 1, one_pos, fun ε hε => ?_⟩
    rw [M.zigzag_clipBelow_wordIntegral_eq_zero_of_hi_le Z e₀ h₁ z₀ w hε.1 u hq hg hgz
      (not_lt.1 hhi)]
    simp
  by_cases hvl : ∀ q ∈ v, ∀ g, (g = q.1 ∨ g = q.2) → ¬ InZig e₀ g →
      M.lo (zigCollapse e₀ g) < h₁
  swap
  · simp only [not_forall] at hvl
    obtain ⟨q, hq, g, hg, hgz, hlo⟩ := hvl
    refine ⟨0, 1, one_pos, fun ε hε => ?_⟩
    rw [M.zigzag_clipAbove_wordIntegral_eq_zero_of_le_lo Z e₀ h₁ z₀ w hε.1 v hq hg hgz
      (not_lt.1 hlo)]
    simp
  by_cases hzal : ∀ q ∈ z, ∀ g, (g = q.1 ∨ g = q.2) → ¬ InZig e₀ g →
      M.Alive (zigCollapse e₀ g) h₁
  swap
  · simp only [not_forall] at hzal
    obtain ⟨q, hq, g, hg, hgz, hal⟩ := hzal
    refine ⟨0, d, hd, fun ε hε => ?_⟩
    rw [M.zigzag_slab_wordIntegral_eq_zero_of_not_alive Z e₀ h₁ z₀ w hd hε.2 hwin z hq hg hgz
      hal]
    simp
  -- the main case: the three integrals are bounded, the second one by a multiple of `ε`
  have hr : ∀ q ∈ z ++ v, ∀ g, (g = q.1 ∨ g = q.2) → M.lo (zigCollapse e₀ g) < h₁ := by
    intro q hq g hg
    by_cases hgz : InZig e₀ g
    · rw [(zigCollapse_eq_self_iff e₀ g).2 hgz]
      exact he₀.1
    · rcases List.mem_append.1 hq with hq | hq
      · exact (hzal q hq g hg hgz).1
      · exact hvl q hq g hg hgz
  have hp : ∀ q ∈ u ++ z, ∀ g, (g = q.1 ∨ g = q.2) → h₁ < M.hi (zigCollapse e₀ g) := by
    intro q hq g hg
    by_cases hgz : InZig e₀ g
    · rw [(zigCollapse_eq_self_iff e₀ g).2 hgz]
      exact he₀.2
    · rcases List.mem_append.1 hq with hq | hq
      · exact hual q hq g hg hgz
      · exact (hzal q hq g hg hgz).2
  have hD' : ¬ (wordDiagram (zigUp M.up e₀) (u ++ (z ++ v)).get).HasIsolatedChord := by
    rw [← List.append_assoc]
    exact hD
  have hne' : ∀ q ∈ u ++ (z ++ v), q.1 ≠ q.2 := by
    rw [← List.append_assoc]
    exact hne
  have hxu : ∀ q ∈ u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)), q.1 ≠ q.2 := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact fun h => hne q' (List.mem_append_left _ (List.mem_append_left _ hq'))
      (eq_of_zigCollapse_eq e₀ (hu q' hq' _ (Or.inl rfl)) (hu q' hq' _ (Or.inr rfl)) h)
  have hxv : ∀ q ∈ v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)), q.1 ≠ q.2 := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact fun h => hne q' (List.mem_append_right _ hq')
      (eq_of_zigCollapse_eq e₀ (hv q' hq' _ (Or.inl rfl)) (hv q' hq' _ (Or.inr rfl)) h)
  obtain ⟨Ku, hKu⟩ := hM.exists_norm_clipBelow_wordIntegral_le hd hwin
    (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) hxu fun e j he hj =>
      hM.exists_guard_zigCollapse_above e₀ he₀ u (z ++ v) hne' hD' hu hr e j he hj
  obtain ⟨Kv, hKv⟩ := hM.exists_norm_clipAbove_wordIntegral_le hd hwin
    (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) hxv fun e j he hj =>
      hM.exists_guard_zigCollapse_below e₀ he₀ (u ++ z) v hne hD hv hp e j he hj
  obtain ⟨Kz, ε₀, hε₀, hKz⟩ := hM.exists_norm_zigzag_slab_wordIntegral_le Z e₀ z₀ w hd hwin he₀
    hstr z (fun q hq => hne q (List.mem_append_left _ (List.mem_append_right _ hq))) hmix
    fun k j hk hj => exists_guard_zigzag_slab M.up e₀ hM.up_succ u z v hne hD hu hv k j hk hj
  refine ⟨Ku * Kz * Kv, min ε₀ d, lt_min hε₀ hd, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hεε : ε < ε₀ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεd : ε < d := lt_of_lt_of_le hε.2 (min_le_right _ _)
  rw [M.zigzag_clipBelow_wordIntegral Z e₀ h₁ z₀ w hε0 (by linarith [he₀.1]) u hu,
    M.zigzag_clipAbove_wordIntegral Z e₀ h₁ z₀ w hε0 (by linarith [he₀.2]) v hv, norm_mul,
    norm_mul]
  have h1 := hKu (h₁ + ε) ⟨by linarith, by linarith⟩
  have h2 := hKz ε ⟨hε0, hεε⟩
  have h3 := hKv (h₁ - ε) ⟨by linarith, by linarith⟩
  calc _ ≤ Ku * (Kz * ε) * Kv :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) h3
          (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2))
    _ = Ku * Kz * Kv * ε := by ring

end Invariance

end Kontsevich

end
