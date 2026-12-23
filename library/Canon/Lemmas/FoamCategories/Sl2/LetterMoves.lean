/-
Moves between rungs that permute labels.
-/
import Canon.Lemmas.FoamCategories.Sl2.InvertibleLadders
import Canon.Lemmas.FoamCategories.Sl2.LadderSplitting
import Canon.Lemmas.FoamCategories.Sl2.ThickMoves

/-!
# Rungs that permute labels

A rung whose label is the difference of the two labels it joins exchanges them and is inverse to
the opposite rung. Rungs on disjoint pairs of uprights exchange. Three uprights carry the braid
move of these rungs and the moves that slide past them a thin rung between labels `1`.

## Main results

* `FoamCat.Sl2.swapRung`, `FoamCat.Sl2.inversePair_swapRung`: the rungs and their inverses.
* `FoamCat.Sl2.ladderIso_apart`: rungs apart exchange.
* `FoamCat.Sl2.ladderIso_braid`, `FoamCat.Sl2.ladderIso_slideLeft`,
  `FoamCat.Sl2.ladderIso_slideRight`, `FoamCat.Sl2.ladderIso_slideLeft'`,
  `FoamCat.Sl2.ladderIso_slideRight'`: the moves on three uprights.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ ℓ' : Labels m}

/-- The rung with the same label in the opposite direction. -/
def Rung.rev : Rung m → Rung m
  | .single a => .single a.reverse
  | .double a => .double a.reverse

/-- The opposite rung keeps the label and reverses the step. -/
theorem Rung.rev_data (l : Rung m) : l.rev.label = l.label ∧ l.rev.step = l.step.reverse := by
  cases l <;> exact ⟨rfl, rfl⟩

/-- A ladder read from the top with every rung reversed. -/
def revWord (w : List (Rung m)) : List (Rung m) :=
  (w.map Rung.rev).reverse

/-- Reversing exchanges composites. -/
@[simp]
theorem revWord_append (v w : List (Rung m)) : revWord (v ++ w) = revWord w ++ revWord v := by
  simp [revWord]

/-- Reversing one rung. -/
@[simp]
theorem revWord_singleton (l : Rung m) : revWord [l] = [l.rev] := rfl

/-- Labels which change as the rung says are those above it. -/
theorem act_eq_some {l : Rung m} (hs : l.label ≤ (ℓ l.step.source : ℕ))
    (ht : (ℓ l.step.target : ℕ) + l.label ≤ 2)
    (h : ∀ j, ((ℓ' j : ℕ) : ℤ) = (ℓ j : ℕ) + (l.label : ℤ) *
      ((if j = l.step.target then 1 else 0) - if j = l.step.source then 1 else 0)) :
    l.act (some ℓ) = some ℓ' := by
  obtain ⟨ν, hν⟩ : ∃ ν, l.act (some ℓ) = some ν := by
    refine Option.isSome_iff_exists.1 ?_
    rw [Rung.act, dif_pos ⟨hs, ht⟩]
    rfl
  rw [hν]
  congr 1
  funext j
  have := act_apply hν j
  have := h j
  exact Fin.ext (by omega)

/-- The bounds that let a rung act. -/
theorem act_bounds {l : Rung m} (h : l.act (some ℓ) = some ℓ') :
    l.label ≤ (ℓ l.step.source : ℕ) ∧ (ℓ l.step.target : ℕ) + l.label ≤ 2 := by
  simp only [Rung.act] at h
  split_ifs at h with hc
  exact hc

/-- The labels at the ends of a rung that acts. -/
theorem act_data {l : Rung m} (h : l.act (some ℓ) = some ℓ') :
    ((ℓ' l.step.source : ℕ) : ℤ) = (ℓ l.step.source : ℕ) - (l.label : ℤ) ∧
      ((ℓ' l.step.target : ℕ) : ℤ) = (ℓ l.step.target : ℕ) + (l.label : ℤ) := by
  have hne := l.step.source_ne_target
  have h1 := act_apply h l.step.source
  have h2 := act_apply h l.step.target
  rw [if_neg hne, if_pos rfl] at h1
  rw [if_neg (Ne.symm hne), if_pos rfl] at h2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- The opposite rung goes back. -/
theorem act_rev {l : Rung m} (h : l.act (some ℓ) = some ℓ') : l.rev.act (some ℓ') = some ℓ := by
  obtain ⟨hb, hb'⟩ := act_bounds h
  obtain ⟨h1, h2⟩ := act_data h
  obtain ⟨e1, e2⟩ := l.rev_data
  refine act_eq_some ?_ ?_ fun j => ?_ <;> rw [e1, e2]
  · rw [Step.source_reverse]
    omega
  · rw [Step.target_reverse]
    omega
  · rw [Step.source_reverse, Step.target_reverse, act_apply h j]
    ring

/-- One rung as a ladder. -/
theorem wordAct_singleton {x y : Option (Labels m)} {l : Rung m} (h : l.act x = y) :
    wordAct Rung.act [l] x = y :=
  h

/-- A reversed ladder goes back. -/
theorem wordAct_revWord : ∀ {w : List (Rung m)} {ℓ ℓ' : Labels m},
    wordAct Rung.act w (some ℓ) = some ℓ' → wordAct Rung.act (revWord w) (some ℓ') = some ℓ
  | [], ℓ, ℓ', h => by obtain rfl := Option.some.inj h; rfl
  | l :: w, ℓ, ℓ', h => by
    rcases hw : wordAct Rung.act w (some ℓ) with _ | ν
    · rw [wordAct_cons, hw] at h
      simp at h
    · rw [wordAct_cons, hw] at h
      rw [← List.singleton_append (l := w), revWord_append, revWord_singleton]
      exact wordAct_append_of_eq (act_rev h) (wordAct_revWord hw)

variable [FoamRelations m] in
/-- A rung labelled by the difference of its two labels is inverse to the opposite one. -/
theorem inversePair_rung {l : Rung m} (h : l.act (some ℓ) = some ℓ')
    (hd : (ℓ l.step.source : ℕ) = ℓ l.step.target + l.label) :
    InversePair (some ℓ) (some ℓ') [l] [l.rev] := by
  obtain ⟨h1, h2⟩ := act_data h
  cases l with
  | single a =>
    simp only [Rung.step, Rung.label] at h1 h2 hd
    refine ⟨h, act_rev h, ?_, ?_⟩ <;> simp only [Rung.rev, List.cons_append, List.nil_append]
    · have := ladderIso_tube (a := a.reverse) (ℓ := ℓ)
        (by rw [Step.target_reverse, Step.source_reverse]; omega)
      rwa [Step.reverse_reverse] at this
    · exact ladderIso_tube (a := a) (ℓ := ℓ') (by omega)
  | double a =>
    have := act_bounds h
    simp only [Rung.step, Rung.label] at h1 h2 hd this
    refine ⟨h, act_rev h, ?_, ?_⟩ <;> simp only [Rung.rev, List.cons_append, List.nil_append]
    · have := ladderIso_cancelThick (a := a.reverse) (ℓ := ℓ)
        (by rw [Step.source_reverse]; exact Fin.ext (by simp; omega))
        (by rw [Step.target_reverse]; exact Fin.ext (by simp; omega))
      rwa [Step.reverse_reverse] at this
    · exact ladderIso_cancelThick (a := a) (ℓ := ℓ') (Fin.ext (by simp; omega))
        (Fin.ext (by simp; omega))

/-- The rung along a step labelled by the difference of the two labels. -/
def swapRung (ℓ : Labels m) (a : Step m) : Rung m :=
  if (ℓ a.source : ℕ) = ℓ a.target + 2 then .double a else .single a

/-- The labels exchanged along a step. -/
def swapLabels (ℓ : Labels m) (a : Step m) : Labels m :=
  ℓ ∘ Equiv.swap a.source a.target

/-- The rung labelled by the difference has that step and that label. -/
theorem swapRung_data {a : Step m} (h : (ℓ a.target : ℕ) < ℓ a.source) :
    (swapRung ℓ a).step = a ∧ (ℓ a.source : ℕ) = ℓ a.target + (swapRung ℓ a).label := by
  have := (ℓ a.source).isLt
  rw [swapRung]
  split_ifs with e <;> exact ⟨rfl, by simp only [Rung.label]; omega⟩

/-- The rung labelled by the difference exchanges the labels. -/
theorem act_swapRung {a : Step m} (h : (ℓ a.target : ℕ) < ℓ a.source) :
    (swapRung ℓ a).act (some ℓ) = some (swapLabels ℓ a) := by
  obtain ⟨e, hd⟩ := swapRung_data h
  have := (ℓ a.source).isLt
  refine act_eq_some ?_ ?_ fun j => ?_ <;> rw [e]
  · omega
  · omega
  · have hne := a.source_ne_target
    by_cases hs : j = a.source
    · subst hs
      simp [swapLabels, hne]
      omega
    by_cases ht : j = a.target
    · subst ht
      simp [swapLabels, hs]
      omega
    simp [swapLabels, Equiv.swap_apply_of_ne_of_ne hs ht, hs, ht]

variable [FoamRelations m] in
/-- The rung labelled by the difference is invertible. -/
theorem inversePair_swapRung {a : Step m} (h : (ℓ a.target : ℕ) < ℓ a.source) :
    InversePair (some ℓ) (some (swapLabels ℓ a)) [swapRung ℓ a] [(swapRung ℓ a).rev] :=
  inversePair_rung (act_swapRung h) (by
    obtain ⟨e, hd⟩ := swapRung_data h
    rw [e]
    exact hd)

/-- The labels after a thin rung between two labels `1`. -/
def meltLabels (ℓ : Labels m) (a : Step m) : Labels m :=
  Function.update (Function.update ℓ a.source 0) a.target 2

/-- A thin rung between two labels `1`. -/
theorem act_single_melt {a : Step m} (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    (Rung.single a).act (some ℓ) = some (meltLabels ℓ a) := by
  refine act_eq_some (by simp [Rung.step, Rung.label, hs]) (by simp [Rung.step, Rung.label, ht])
    fun j => ?_
  have hne := a.source_ne_target
  simp only [Rung.step, Rung.label, meltLabels]
  by_cases h2 : j = a.target
  · subst h2
    simp [ht, Ne.symm hne]
  by_cases h1 : j = a.source
  · subst h1
    simp [hs, hne]
  simp [h1, h2]

/-- Two steps with no upright in common. -/
def Apart (a b : Step m) : Prop :=
  (a.2 : ℕ) + 1 < b.2 ∨ (b.2 : ℕ) + 1 < a.2

/-- Being apart is symmetric. -/
theorem Apart.symm {a b : Step m} (h : Apart a b) : Apart b a := Or.symm h

/-- Steps apart join four different uprights. -/
theorem Apart.ne {a b : Step m} (h : Apart a b) :
    a.source ≠ b.source ∧ a.source ≠ b.target ∧ a.target ≠ b.source ∧ a.target ≠ b.target := by
  unfold Apart at h
  rcases Int.units_eq_one_or a.1 with ha | ha <;> rcases Int.units_eq_one_or b.1 with hb | hb <;>
    simp [Step.source, Step.target, Step.left, Step.right, ha, hb, Fin.ext_iff] <;> omega

/-- Rungs apart act in either order. -/
theorem act_comm {l k : Rung m} (h : Apart l.step k.step) {ν : Labels m}
    (hk : k.act (some ℓ) = some ν) (hl : l.act (some ν) = some ℓ') :
    ∃ μ, l.act (some ℓ) = some μ ∧ k.act (some μ) = some ℓ' := by
  obtain ⟨n1, n2, n3, n4⟩ := h.ne
  obtain ⟨b1, b2⟩ := act_bounds hl
  obtain ⟨c1, c2⟩ := act_bounds hk
  have e1 := act_apply hk l.step.source
  have e2 := act_apply hk l.step.target
  simp only [if_neg n1, if_neg n2, sub_zero, mul_zero, add_zero] at e1
  simp only [if_neg n3, if_neg n4, sub_zero, mul_zero, add_zero] at e2
  obtain ⟨μ, hμ⟩ : ∃ μ, l.act (some ℓ) = some μ := by
    refine Option.isSome_iff_exists.1 ?_
    rw [Rung.act, dif_pos ⟨by omega, by omega⟩]
    rfl
  refine ⟨μ, hμ, ?_⟩
  have f1 := act_apply hμ k.step.source
  have f2 := act_apply hμ k.step.target
  simp only [if_neg n1.symm, if_neg n3.symm, sub_zero, mul_zero, add_zero] at f1
  simp only [if_neg n2.symm, if_neg n4.symm, sub_zero, mul_zero, add_zero] at f2
  refine act_eq_some (by omega) (by omega) fun j => ?_
  rw [act_apply hl j, act_apply hk j, act_apply hμ j]
  ring

variable [FoamRelations m]

/-- A thin rung exchanges with a rung labelled `2` apart from it. -/
theorem ladderIso_apart_double {a b : Step m} (h : Apart a b) {ν : Labels m}
    (hν : (Rung.double a).act (some ℓ) = some ν) (hb : (Rung.single b).act (some ν) = some ℓ') :
    LadderIso (some ℓ) [.single b, .double a] [.double a, .single b] := by
  obtain ⟨c1, c2⟩ := act_bounds hν
  simp only [Rung.step, Rung.label] at c1 c2
  have hab : a.2 ≠ b.2 := fun e => by rcases h with h | h <;> rw [e] at h <;> omega
  have hna : ¬Adjacent a b := fun e => by rcases h with h | h <;> rcases e.2 with e | e <;> omega
  have hr : Rigid (some ℓ) [.single b, .double a] :=
    (inversePair_rung hν (by simp only [Rung.step, Rung.label]; omega)).rigid_append_right
      (u := [.single b]) (rigid_single hb)
  obtain ⟨μ, hμ, hμ'⟩ :=
    act_comm (l := .single b) (k := .double a) h.symm hν hb
  have s1 := ((splitsTwo_double (some ℓ) a).whisk_left [.single b])
  have s2 := ((splitsTwo_double (some μ) a).whisk_right (x := some ℓ) [.single b] (wordAct_singleton hμ))
  have t1 : LadderIso (some ℓ) [.single a, .single a, .single b] [.single a, .single b, .single a] :=
    (ladderIso_exchange a b hab hna).whisk_left [.single a]
  have t2 : LadderIso (wordAct Rung.act [.single a] (some ℓ)) [.single a, .single b]
      [.single b, .single a] := ladderIso_exchange a b hab hna
  have t3 := t2.whisk_right (x := some ℓ) [.single a] rfl
  exact (hr.ladderIso_of_splitsTwo (s2.of_iso (t1.trans t3).symm (LadderIso.refl _ _)) s1).symm

/-- **Rungs apart exchange.** -/
theorem ladderIso_apart {l k : Rung m} (h : Apart l.step k.step) {ν : Labels m}
    (hk : k.act (some ℓ) = some ν) (hl : l.act (some ν) = some ℓ') :
    LadderIso (some ℓ) [l, k] [k, l] := by
  obtain ⟨μ, hμ, hμ'⟩ := act_comm h hk hl
  have hne : ∀ {a b : Step m}, Apart a b → a.2 ≠ b.2 ∧ ¬Adjacent a b := fun {a b} e =>
    ⟨fun e' => by rcases e with e | e <;> rw [e'] at e <;> omega,
      fun e' => by rcases e with e | e <;> rcases e'.2 with e' | e' <;> omega⟩
  rcases l with a | a <;> rcases k with b | b <;> simp only [Rung.step] at h
  · exact ladderIso_exchange a b (hne h).1 (hne h).2
  · exact ladderIso_apart_double h.symm hk hl
  · exact (ladderIso_apart_double h hμ hμ').symm
  obtain ⟨c1, c2⟩ := act_bounds hk
  obtain ⟨c3, c4⟩ := act_bounds hl
  simp only [Rung.step, Rung.label] at c1 c2 c3 c4
  have hr : Rigid (some ℓ) [.double a, .double b] :=
    ((inversePair_rung hk (by simp only [Rung.step, Rung.label]; omega)).comp
      (inversePair_rung hl (by simp only [Rung.step, Rung.label]; omega))).rigid_append_right
      (u := []) (rigid_nil _)
  have s1 := ((splitsTwo_double (some ν) a).whisk_right (x := some ℓ) [.double b] (wordAct_singleton hk))
  have s2 := ((splitsTwo_double (some ℓ) a).whisk_left [.double b])
  -- the two thin rungs pass the rung labelled `2` one by one
  obtain ⟨ρ, hρ⟩ := exists_act_single (a := a) (ℓ := ν) (by omega) (by omega)
  obtain ⟨ρ', hρ'⟩ := exists_act_single (a := a) (ℓ := ρ)
    (by have := act_single_data hρ; omega) (by have := act_single_data hρ; omega)
  obtain ⟨σ, hσ, hσ'⟩ := act_comm (l := .single a) (k := .double b) h hk hρ
  obtain ⟨τ, hτ, hτ'⟩ := act_comm (l := .single a) (k := .double b) h hσ' hρ'
  have e1 : LadderIso (some ℓ) [.single a, .single a, .double b]
      [.single a, .double b, .single a] :=
    (ladderIso_apart_double h.symm hk hρ).whisk_left [.single a]
  have e2 := (ladderIso_apart_double h.symm hσ' hρ').whisk_right (x := some ℓ) [.single a] hσ
  exact (hr.ladderIso_of_splitsTwo (s2.of_iso (e1.trans e2) (LadderIso.refl _ _)) s1).symm

section Three

variable {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)

include hij

omit [FoamRelations m] in
/-- The uprights shared by two neighbouring steps. -/
theorem source_eq_target : (upStep i).source = (upStep j).target := by
  simp [Step.source, Step.target, Step.left, Step.right, hij]

/-- Opposite neighbouring rungs exchange. -/
theorem exchange_neighbours (x : Option (Labels m)) :
    LadderIso x [.single (upStep j), .single (upStep i).reverse]
        [.single (upStep i).reverse, .single (upStep j)] ∧
      LadderIso x [.single (upStep i), .single (upStep j).reverse]
        [.single (upStep j).reverse, .single (upStep i)] :=
  have hne : ∀ k : Fin (m - 1), ¬Adjacent (upStep j) (upStep k).reverse := fun k e =>
    absurd e.1 (by simp [Step.reverse])
  have hne' : ∀ k : Fin (m - 1), ¬Adjacent (upStep i) (upStep k).reverse := fun k e =>
    absurd e.1 (by simp [Step.reverse])
  ⟨ladderIso_exchange _ _ (fun e => by simp [Step.reverse] at e; omega) (hne i),
    ladderIso_exchange _ _ (fun e => by simp [Step.reverse] at e; omega) (hne' j)⟩

/-- Over the labels `0, 1, 1`. -/
theorem ladderIso_slideLeft (h0 : ℓ (upStep i).target = 0) (h1 : ℓ (upStep i).source = 1)
    (h2 : ℓ (upStep j).source = 1) :
    LadderIso (some ℓ) [.single (upStep i), .single (upStep j), .single (upStep i)]
      [.double (upStep i), .single (upStep j)] := by
  obtain ⟨ν, hν⟩ := exists_act_single (a := upStep i) (ℓ := ℓ) (by simp [h1]) (by simp [h0])
  have hab := source_eq_target hij
  have hne : (upStep j).source ≠ (upStep i).source ∧ (upStep j).source ≠ (upStep i).target ∧
      (upStep i).target ≠ (upStep j).target := by
    simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]
    omega
  have n1 := act_apply hν (upStep j).source
  have n2 := act_single_data hν
  rw [hab] at n2 h1
  obtain ⟨μ, hμ⟩ := exists_act_single (a := upStep j) (ℓ := ν)
    (by simp [Rung.step, hne.1, hne.2.1] at n1; omega) (by omega)
  have m1 := act_apply hμ (upStep i).target
  have m2 := act_single_data hμ
  simp [Rung.step, hne.1, hne.2.1, hne.2.2, hne.2.1.symm, h2] at m1 n1
  have t : LadderIso (some ℓ) [.single (upStep i).reverse, .single (upStep i)] [] :=
    (inversePair_rung hν (by simp only [Rung.step, Rung.label]; rw [hab]; omega)).iso
  have e1 := t.whisk_left [.double (upStep i), .single (upStep j)]
  have e2 := ((exchange_neighbours hij (some ν)).1.whisk_left [.double (upStep i)]).whisk_right
    [.single (upStep i)] (x := some ℓ) hν
  have e3 := (ladderIso_raiseThin (a := upStep i) (ℓ := μ)
    (Fin.ext (by rw [hab]; simp; omega)) (Fin.ext (by simp; omega))).whisk_right
    [.single (upStep j), .single (upStep i)] (x := some ℓ) (wordAct_append_of_eq (u := [_]) (v := [_]) (wordAct_singleton hν)
        (wordAct_singleton hμ))
  simp only [List.cons_append, List.nil_append, List.append_nil] at e1 e2 e3
  exact (e1.symm.trans (e2.trans e3)).symm

/-- Over the labels `1, 1, 2`. -/
theorem ladderIso_slideRight (h0 : ℓ (upStep i).target = 1) (h1 : ℓ (upStep i).source = 1)
    (h2 : ℓ (upStep j).source = 2) :
    LadderIso (some ℓ) [.single (upStep j), .single (upStep i), .single (upStep j)]
      [.double (upStep j), .single (upStep i)] := by
  have hab := source_eq_target hij
  rw [hab] at h1
  obtain ⟨ν, hν⟩ := exists_act_single (a := upStep j) (ℓ := ℓ) (by simp [h2]) (by simp [h1])
  have hne : (upStep i).target ≠ (upStep j).source ∧ (upStep i).target ≠ (upStep j).target := by
    simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]
    omega
  have n1 := act_apply hν (upStep i).target
  have n2 := act_single_data hν
  simp [Rung.step, hne.1, hne.2, h0] at n1
  obtain ⟨μ, hμ⟩ := exists_act_single (a := upStep i) (ℓ := ν)
    (by rw [hab]; omega) (by omega)
  have m1 := act_apply hμ (upStep j).source
  have m2 := act_single_data hμ
  rw [hab] at m2
  simp [Rung.step, hne.1.symm, hab, (upStep j).source_ne_target] at m1
  have t : LadderIso (some ℓ) [.single (upStep j).reverse, .single (upStep j)] [] :=
    (inversePair_rung hν (by simp only [Rung.step, Rung.label]; omega)).iso
  have e1 := t.whisk_left [.double (upStep j), .single (upStep i)]
  have e2 := ((exchange_neighbours hij (some ν)).2.whisk_left [.double (upStep j)]).whisk_right
    [.single (upStep j)] (x := some ℓ) hν
  have e3 := (ladderIso_raiseThin (a := upStep j) (ℓ := μ)
    (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))).whisk_right
    [.single (upStep i), .single (upStep j)] (x := some ℓ) (wordAct_append_of_eq (u := [_]) (v := [_]) (wordAct_singleton hν)
        (wordAct_singleton hμ))
  simp only [List.cons_append, List.nil_append, List.append_nil] at e1 e2 e3
  exact (e1.symm.trans (e2.trans e3)).symm

/-- Over the labels `0, 2, 0`. -/
theorem ladderIso_slideLeft' (h0 : ℓ (upStep i).target = 0) (h1 : ℓ (upStep i).source = 2)
    (h2 : ℓ (upStep j).source = 0) :
    LadderIso (some ℓ) [.single (upStep j), .single (upStep i), .single (upStep j).reverse]
      [.single (upStep i).reverse, .double (upStep i)] := by
  obtain ⟨ν, hν⟩ := exists_act_single (a := upStep i) (ℓ := ℓ) (by simp [h1]) (by simp [h0])
  have hne : (upStep j).source ≠ (upStep i).source ∧ (upStep j).source ≠ (upStep i).target := by
    simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]
    omega
  have hab := source_eq_target hij
  have n1 := act_apply hν (upStep j).source
  have n2 := act_single_data hν
  rw [hab] at n2 h1
  simp [Rung.step, hne.1, hne.2, h2] at n1
  have e1 := (exchange_neighbours hij (some ℓ)).2.whisk_left [.single (upStep j)]
  have e2 := (ladderIso_tube (a := upStep j) (ℓ := ν) (by simp [n1]; omega)).whisk_right
    [.single (upStep i)] (x := some ℓ) hν
  have e3 := ladderIso_lowerThin (a := (upStep i).reverse) (ℓ := ℓ)
    (by rw [Step.source_reverse]; exact h0) (by rw [Step.target_reverse, hab]; exact h1)
  rw [Step.reverse_reverse] at e3
  simp only [List.cons_append, List.nil_append] at e1 e2
  exact (e1.trans e2).trans e3.symm

/-- Over the labels `2, 0, 2`. -/
theorem ladderIso_slideRight' (h0 : ℓ (upStep i).target = 2) (h1 : ℓ (upStep i).source = 0)
    (h2 : ℓ (upStep j).source = 2) :
    LadderIso (some ℓ) [.single (upStep i), .single (upStep j), .single (upStep i).reverse]
      [.single (upStep j).reverse, .double (upStep j)] := by
  have hab := source_eq_target hij
  rw [hab] at h1
  obtain ⟨ν, hν⟩ := exists_act_single (a := upStep j) (ℓ := ℓ) (by simp [h2]) (by simp [h1])
  have hne : (upStep i).target ≠ (upStep j).source ∧ (upStep i).target ≠ (upStep j).target := by
    simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]
    omega
  have n1 := act_apply hν (upStep i).target
  have n2 := act_single_data hν
  simp [Rung.step, hne.1, hne.2, h0] at n1
  have e1 := (exchange_neighbours hij (some ℓ)).1.whisk_left [.single (upStep i)]
  have e2 := (ladderIso_tube (a := upStep i) (ℓ := ν) (by rw [hab]; omega)).whisk_right
    [.single (upStep j)] (x := some ℓ) hν
  have e3 := ladderIso_lowerThin (a := (upStep j).reverse) (ℓ := ℓ)
    (by rw [Step.source_reverse]; exact h1) (by rw [Step.target_reverse]; exact h2)
  rw [Step.reverse_reverse] at e3
  simp only [List.cons_append, List.nil_append] at e1 e2
  exact (e1.trans e2).trans e3.symm

/-- **The braid move**, over the labels `0, 1, 2`. -/
theorem ladderIso_braid (h0 : ℓ (upStep i).target = 0) (h1 : ℓ (upStep i).source = 1)
    (h2 : ℓ (upStep j).source = 2) :
    LadderIso (some ℓ) [.single (upStep i), .double (upStep j), .single (upStep i)]
      [.single (upStep j), .double (upStep i), .single (upStep j)] := by
  have hab := source_eq_target hij
  have hne : (upStep i).target ≠ (upStep j).target ∧ (upStep i).target ≠ (upStep j).source ∧
      (upStep j).source ≠ (upStep i).source := by
    simp [Step.source, Step.target, Step.left, Step.right, Fin.ext_iff]
    omega
  set A := upStep i
  set B := upStep j
  rw [hab] at h1
  -- the three rungs of the left side and of the right side
  obtain ⟨ν, hν⟩ := exists_act_single (a := A) (ℓ := ℓ) (by simp [hab, h1]) (by simp [h0])
  have n1 := act_apply hν B.source
  have n2 := act_single_data hν
  rw [hab] at n2
  simp [Rung.step, hne.2.2, hne.2.1.symm, h2] at n1
  obtain ⟨μ, hμ⟩ : ∃ μ, (Rung.single B).act (some ν) = some μ :=
    exists_act_single (by omega) (by omega)
  have m1 := act_apply hμ A.target
  have m2 := act_single_data hμ
  simp [Rung.step, hne.1, hne.2.1] at m1
  obtain ⟨η, hη⟩ := exists_act_single (a := B) (ℓ := ℓ) (by simp [h2]) (by simp [h1])
  have k1 := act_apply hη A.target
  have k2 := act_single_data hη
  simp [Rung.step, hne.1, hne.2.1, h0] at k1
  have hsη : (η A.target : ℕ) < η A.source := by
    rw [hab]
    omega
  have hd : swapRung η A = .double A := by
    rw [swapRung, if_pos (by rw [hab]; omega)]
  have hθ := act_swapRung hsη
  rw [hd] at hθ
  set θ := swapLabels η A
  obtain ⟨h3, h4⟩ := act_data hθ
  have h5 := act_apply hθ B.source
  simp [Rung.step, Rung.label, hne.2.1.symm, hab] at h3 h4 h5
  obtain ⟨ω, hω⟩ := exists_act_single (a := B) (ℓ := θ) (by omega) (by omega)
  have hR : InversePair (some ℓ) (some ω) [.single B, .double A, .single B]
      [.single B.reverse, .double A.reverse, .single B.reverse] :=
    ((inversePair_rung hη (by simp only [Rung.step, Rung.label]; omega)).comp
      (inversePair_rung hθ (by simp only [Rung.step, Rung.label]; rw [hab]; omega))).comp
      (inversePair_rung hω (by simp only [Rung.step, Rung.label]; omega))
  -- the left side followed by the inverse of the right side
  obtain ⟨hx1, hx2⟩ := exchange_neighbours hij (some ν)
  have hx2' := fun x => (exchange_neighbours hij x).2
  have e1 : LadderIso (some ℓ)
      [.single B.reverse, .double A.reverse, .single B.reverse, .single A, .double B, .single A]
      [.single B.reverse, .double A.reverse, .single A, .single B.reverse, .double B, .single A] :=
    ((hx2' (wordAct Rung.act [.double B, .single A] (some ℓ))).symm.whisk_right
      [.double B, .single A] rfl).whisk_left [.single B.reverse, .double A.reverse]
  have e2 := ((ladderIso_lowerThin (a := B.reverse) (ℓ := ν)
    (by rw [Step.source_reverse]; exact Fin.ext (by simp; omega))
    (by rw [Step.target_reverse]; exact Fin.ext (by simp; omega))).whisk_right
      [.single A] (x := some ℓ) hν).whisk_left
      [.single B.reverse, .double A.reverse, .single A]
  have e3 : LadderIso (some ℓ) [.double A.reverse, .single A, .single B, .single A]
      [.single A.reverse, .single B, .single A] := by
    have := (ladderIso_raiseThin (a := A.reverse) (ℓ := μ)
      (by rw [Step.source_reverse]; exact Fin.ext (by simp; omega))
      (by rw [Step.target_reverse, hab]; exact Fin.ext (by simp; omega))).whisk_right
        [.single B, .single A] (x := some ℓ) (wordAct_append_of_eq (u := [_]) (v := [_]) (wordAct_singleton hν)
        (wordAct_singleton hμ))
    rw [Step.reverse_reverse] at this
    exact this
  have e4 := (hx1.symm.whisk_right [.single A] (x := some ℓ) hν).whisk_left [.single B.reverse]
  have e5 := (inversePair_rung hν (by simp only [Rung.step, Rung.label]; rw [hab]; omega)).iso
  have e6 := e5.whisk_left [.single B.reverse, .single B]
  have e7 := (inversePair_rung hη (by simp only [Rung.step, Rung.label]; omega)).iso
  have e3' := e3.whisk_left [.single B.reverse]
  rw [Step.reverse_reverse] at e2
  simp only [Rung.rev, List.cons_append, List.nil_append, List.append_nil] at e2 e3' e4 e6 e7
  have total := e1.trans (e2.trans (e3'.trans (e4.trans (e6.trans e7))))
  have f1 := (hR.iso'.whisk_right [.single A, .double B, .single A] (x := some ℓ) ?_).symm
  · have f2 := total.whisk_left [.single B, .double A, .single B]
    simp only [List.cons_append, List.nil_append, List.append_nil] at f1 f2
    exact f1.trans f2
  -- the end of the left side
  obtain ⟨ξ, hξ⟩ : ∃ ξ, (Rung.double B).act (some ν) = some ξ := by
    refine Option.isSome_iff_exists.1 ?_
    rw [Rung.act, dif_pos ⟨by simp only [Rung.step, Rung.label]; omega,
      by simp only [Rung.step, Rung.label]; omega⟩]
    rfl
  obtain ⟨g1, g2⟩ := act_data hξ
  have g3 := act_apply hξ A.target
  simp [Rung.step, Rung.label, hne.1, hne.2.1] at g1 g2 g3
  refine (wordAct_cons _ _ _).trans ((congrArg _ ((wordAct_cons _ _ _).trans
    ((congrArg _ hν).trans hξ))).trans (act_eq_some (by simp [Rung.step, Rung.label, hab]; omega)
      (by simp [Rung.step, Rung.label]; omega) fun k => ?_))
  have := act_apply hξ k
  have := act_apply hν k
  have := act_apply hω k
  have := act_apply hθ k
  have := act_apply hη k
  simp only [Rung.step, Rung.label, hab] at *
  split_ifs at * <;> simp_all <;> omega

end Three

end FoamCat.Sl2
