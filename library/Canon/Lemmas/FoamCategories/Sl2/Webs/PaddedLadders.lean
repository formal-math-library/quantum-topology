/-
Ladders beside uprights with even labels.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderDecomposition

/-!
# Ladders beside further uprights

Beside the uprights of a ladder stand further ones, on the left and on the right, and a ladder on
all of them begins and ends with the same even labels on the further ones. Such a ladder is a sum of
shifts of one in which nothing is attached to the further uprights: sorted, it is a sum of shifts of
cups above caps, and each cap comes from a rung between two labels `1` in the middle.

* `FoamCat.Sl2.padLabels`, `FoamCat.Sl2.padRung`: labels and rungs with further uprights beside
  them.
* `FoamCat.Sl2.IsMultiple`: a ladder is a sum of shifts of another one.
* `FoamCat.Sl2.exists_isMultiple_pad`: ladders beside further uprights.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m k e : ℕ}

section Sorted

variable {ℓ s t t' : Labels m}

/-- Sorting keeps the number of labels of a kind. -/
theorem Sorting.card_filter {Q : List (Rung m)} (h : Sorting ℓ s Q) (q : Fin 3 → Prop)
    [DecidablePred q] : (Finset.univ.filter fun j => q (s j)).card =
      (Finset.univ.filter fun j => q (ℓ j)).card := by
  induction h with
  | nil _ => rfl
  | step i _ _ ih =>
    rw [ih]
    refine Finset.card_equiv (Equiv.swap (upStep i).source (upStep i).target) fun j => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [swapLabels]

/-- Sorted labels decrease. -/
theorem IsSorted.antitone (h : IsSorted s) : Antitone s := by
  have key : Antitone fun i : ℕ => if hi : i < m then ((s ⟨i, hi⟩ : ℕ) : ℤ) else -1 := by
    refine antitone_nat_of_succ_le fun i => ?_
    split_ifs with h₁ h₂ h₂
    · exact_mod_cast not_lt.1 (h ⟨i, by omega⟩)
    · omega
    · omega
    · rfl
  intro i j hij
  have := key hij
  simp only [Fin.is_lt, dif_pos, Fin.eta] at this
  exact_mod_cast this

/-- Sorted labels are known from the numbers of labels that are at least `v`. -/
theorem IsSorted.le_iff (h : IsSorted s) (v : Fin 3) (i : Fin m) :
    v ≤ s i ↔ (i : ℕ) < (Finset.univ.filter (v ≤ s ·)).card := by
  constructor
  · intro hi
    have : Finset.Iic i ⊆ Finset.univ.filter (v ≤ s ·) := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.trans (h.antitone (Finset.mem_Iic.1 hj))⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hv
    have : Finset.univ.filter (v ≤ s ·) ⊆ Finset.Iio i := fun j hj => Finset.mem_Iio.2
      (lt_of_not_ge fun hij => hv ((Finset.mem_filter.1 hj).2.trans (h.antitone hij)))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- At most all labels `1` are before an upright. -/
theorem onesBefore_le (ℓ : Labels m) (i : ℕ) : onesBefore ℓ i ≤ ones ℓ :=
  Finset.card_le_card fun _ h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.2⟩

/-- More labels `1` are before later uprights. -/
theorem onesBefore_mono (ℓ : Labels m) : Monotone (onesBefore ℓ) := fun _ _ hij =>
  Finset.card_le_card fun _ h => Finset.mem_filter.2
    ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1.trans_le hij, (Finset.mem_filter.1 h).2.2⟩

/-- Two neighbouring labels `1` follow the ones before them. -/
theorem onesBefore_add_two {i : Fin (m - 1)} (ht : s (upStep i).target = 1)
    (hs : s (upStep i).source = 1) : onesBefore s (i + 2) = onesBefore s i + 2 := by
  have h₁ := onesBefore_succ s (upStep i).target
  have h₂ := onesBefore_succ s (upStep i).source
  rw [if_pos ht] at h₁
  rw [if_pos hs] at h₂
  exact h₂.trans (congrArg (· + 1) h₁)

/-- Sorted labels have neighbouring labels `1` with any number of ones before them. -/
theorem IsSorted.exists_node (h : IsSorted s) {r : ℕ} (hr : r + 2 ≤ ones s) :
    ∃ i : Fin (m - 1), s (upStep i).target = 1 ∧ s (upStep i).source = 1 ∧ onesBefore s i = r := by
  set c := fun v : Fin 3 => (Finset.univ.filter fun j => v ≤ s j).card with hc
  have hone : ∀ i : Fin m, s i = 1 ↔ c 2 ≤ i ∧ (i : ℕ) < c 1 := fun i => by
    rw [← h.le_iff 1 i, ← not_lt, ← h.le_iff 2 i]
    generalize s i = v
    revert v
    decide
  have hcard : c 1 = c 2 + ones s := by
    simp only [hc, ones, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize s i = v
    revert v
    decide
  have hm : c 1 ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hr' : ∀ r, r ≤ ones s → onesBefore s (c 2 + r) = r := by
    intro r
    induction r with
    | zero =>
      refine fun _ => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => ?_)
      have := ((hone i).1 hi.2).1
      omega
    | succ r ih =>
      intro hr
      have := onesBefore_succ s ⟨c 2 + r, by omega⟩
      rw [if_pos ((hone _).2 ⟨by simp, by simp; omega⟩)] at this
      exact this.trans (congrArg (· + 1) (ih (by omega)))
  exact ⟨⟨c 2 + r, by omega⟩, (hone _).2 ⟨by simp [Step.target, Step.left], by
    simp [Step.target, Step.left]; omega⟩, (hone _).2 ⟨by simp [Step.source, Step.right]; omega, by
    simp [Step.source, Step.right]; omega⟩, hr' r (by omega)⟩

variable [FoamRelations m]

/-- Caps at the same place are isomorphic. -/
theorem IsCapAt.unique {r : ℕ} {C C' : List (Rung m)} (h : IsCapAt r s t C)
    (h' : IsCapAt r s t' C') : t = t' ∧ LadderIso (some s) C C' ∧
      LadderIso (some t) (revWord C) (revWord C') := by
  obtain ⟨-, i, Q, h₁, h₂, hQ, rfl, hr⟩ := h
  obtain ⟨-, j, Q', h₁', h₂', hQ', rfl, hr'⟩ := h'
  obtain rfl : i = j := by
    have key : ∀ {i j : Fin (m - 1)}, s (upStep i).target = 1 → onesBefore s i = onesBefore s j →
        ¬ i < j := fun {i j} hi e hij => by
      have h₃ := onesBefore_succ s (upStep i).target
      rw [if_pos hi] at h₃
      have h₄ : onesBefore s ((upStep i).target + 1) ≤ onesBefore s j := onesBefore_mono s hij
      have h₅ : onesBefore s (upStep i).target = onesBefore s i := rfl
      omega
    exact le_antisymm (not_lt.1 (key h₁' (hr'.trans hr.symm)))
      (not_lt.1 (key h₁ (hr.trans hr'.symm)))
  obtain ⟨rfl, hi⟩ := hQ.unique hQ'
  refine ⟨rfl, hi.whisk_right _ (wordAct_singleton (act_single_melt h₂ h₁)), ?_⟩
  rw [revWord_append, revWord_append]
  exact (hQ.inversePair.inverse_iso hQ'.inversePair hi).whisk_left _

/-- A ladder is isomorphic to a sum of `2 ^ n` shifts of the ladder `v`. -/
inductive IsMultiple (x : Option (Labels m)) (v : List (Rung m)) : List (Rung m) → Prop
  /-- An isomorphic ladder. -/
  | iso {w : List (Rung m)} (h : LadderIso x w v) : IsMultiple x v w
  /-- Twice such a ladder. -/
  | split {w w' : List (Rung m)} (h : SplitsTwo x w w') (h' : IsMultiple x v w') :
      IsMultiple x v w

variable {x y : Option (Labels m)} {u v v' w : List (Rung m)}

/-- Isomorphic ladders are sums of shifts of isomorphic ladders. -/
theorem IsMultiple.of_iso (h : IsMultiple x v w) (hw : LadderIso x u w) (hv : LadderIso x v v') :
    IsMultiple x v' u := by
  induction h generalizing u with
  | iso h => exact .iso (hw.trans (h.trans hv))
  | split h _ ih => exact .split (h.of_iso hw (LadderIso.refl _ _)) (ih (LadderIso.refl _ _))

/-- Sums of shifts survive writing rungs around. -/
theorem IsMultiple.whisk (p : List (Rung m)) {q : List (Rung m)} (hq : wordAct Rung.act q x = y)
    (h : IsMultiple y v w) : IsMultiple x (p ++ v ++ q) (p ++ w ++ q) := by
  subst hq
  induction h with
  | iso h => exact .iso (h.whisk p q)
  | split h _ ih => exact .split (h.whisk p q) ih

/-- A ladder that reduces is a sum of shifts of a ladder of cups above caps. -/
theorem Reduces.exists_isMultiple (h : Reduces s t w) :
    ∃ N, NormalLadder s t N ∧ IsMultiple (some s) N w := by
  induction h with
  | normal hN h => exact ⟨_, hN, .iso h⟩
  | split h _ ih =>
    obtain ⟨N, hN, h'⟩ := ih
    exact ⟨N, hN, .split h h'⟩

end Sorted

/-- The labels `ℓ` with `a` on the left and `b` on the right. -/
def padLabels (a : Labels k) (ℓ : Labels m) (b : Labels e) : Labels (k + m + e) :=
  Fin.append (Fin.append a ℓ) b

variable (k e) in
/-- The place of an upright with `k` further uprights on the left and `e` on the right. -/
def padUpright (j : Fin m) : Fin (k + m + e) := Fin.castAdd e (Fin.natAdd k j)

variable (k e) in
/-- A step with `k` further uprights on the left and `e` on the right. -/
def padStep (x : Step m) : Step (k + m + e) := (x.1, ⟨k + x.2, by have := x.2.isLt; omega⟩)

variable (k e) in
/-- A rung with `k` further uprights on the left and `e` on the right. -/
def padRung : Rung m → Rung (k + m + e)
  | .single x => .single (padStep k e x)
  | .double x => .double (padStep k e x)

variable {a : Labels k} {b : Labels e} {ℓ ℓ' s s' : Labels m}

/-- The label of an upright in the middle. -/
@[simp]
theorem padLabels_padUpright (a : Labels k) (ℓ : Labels m) (b : Labels e) (j : Fin m) :
    padLabels a ℓ b (padUpright k e j) = ℓ j := by
  rw [padLabels, padUpright, Fin.append_left, Fin.append_right]

/-- The place of an upright determines it. -/
theorem padUpright_injective : Function.Injective (padUpright k e : Fin m → _) := fun i j h =>
  Fin.ext (by simpa [padUpright, Fin.ext_iff] using h)

/-- An upright stands in the middle, or its label does not depend on the labels there. -/
theorem padUpright_cases (a : Labels k) (b : Labels e) (j : Fin (k + m + e)) :
    (∃ i, j = padUpright k e i) ∨ (∀ i, j ≠ padUpright k e i) ∧
      ∀ ℓ ℓ' : Labels m, padLabels a ℓ b j = padLabels a ℓ' b j := by
  refine Fin.addCases (fun j => ?_) (fun i => Or.inr ⟨fun i' h => ?_, fun ℓ ℓ' => ?_⟩) j
  · refine Fin.addCases (fun i => Or.inr ⟨fun i' h => ?_, fun ℓ ℓ' => ?_⟩)
      (fun i => Or.inl ⟨i, rfl⟩) j
    · simp only [padUpright, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · simp [padLabels]
  · simp only [padUpright, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
    omega
  · simp [padLabels]

/-- Labels that change only in the middle. -/
theorem eq_padLabels {ν : Labels (k + m + e)} (h : ∀ j, ν (padUpright k e j) = ℓ' j)
    (h' : ∀ j, (∀ i, j ≠ padUpright k e i) → ν j = padLabels a ℓ b j) : ν = padLabels a ℓ' b := by
  funext j
  rcases padUpright_cases a b j with ⟨i, rfl⟩ | ⟨h₁, h₂⟩
  · rw [h, padLabels_padUpright]
  · rw [h' j h₁, h₂]

/-- The upright at which a step starts. -/
theorem padStep_source (x : Step m) : (padStep k e x).source = padUpright k e x.source := by
  unfold Step.source padStep
  split_ifs <;> exact Fin.ext (by simp [Step.left, Step.right, padUpright]; try omega)

/-- The upright at which a step ends. -/
theorem padStep_target (x : Step m) : (padStep k e x).target = padUpright k e x.target := by
  unfold Step.target padStep
  split_ifs <;> exact Fin.ext (by simp [Step.left, Step.right, padUpright]; try omega)

/-- Exchanging labels in the middle. -/
theorem swapLabels_padLabels (x : Step m) :
    swapLabels (padLabels a ℓ b) (padStep k e x) = padLabels a (swapLabels ℓ x) b := by
  simp only [swapLabels, padStep_source, padStep_target]
  refine eq_padLabels (ℓ := ℓ) (fun j => ?_) fun j hj => ?_
  · rw [Function.comp_apply, padUpright_injective.swap_apply, padLabels_padUpright,
      Function.comp_apply]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (hj _) (hj _)]

/-- The labels above a rung between two labels `1` in the middle. -/
theorem meltLabels_padLabels (x : Step m) :
    meltLabels (padLabels a ℓ b) (padStep k e x) = padLabels a (meltLabels ℓ x) b := by
  simp only [meltLabels, padStep_source, padStep_target]
  refine eq_padLabels (ℓ := ℓ) (fun j => ?_) fun j hj => ?_
  · simp [Function.update_apply, padUpright_injective.eq_iff]
  · rw [Function.update_of_ne (hj _), Function.update_of_ne (hj _)]

/-- The rung that exchanges labels in the middle. -/
theorem swapRung_padLabels (x : Step m) :
    swapRung (padLabels a ℓ b) (padStep k e x) = padRung k e (swapRung ℓ x) := by
  simp only [swapRung, padStep_source, padStep_target, padLabels_padUpright]
  split_ifs <;> rfl

/-- Reversed ladders beside further uprights. -/
theorem revWord_map_padRung (w : List (Rung m)) :
    revWord (w.map (padRung k e)) = (revWord w).map (padRung k e) := by
  rw [revWord, revWord, List.map_reverse, List.map_map, List.map_map]
  congr 2
  funext l
  cases l <;> rfl

/-- The labels above a rung in the middle. -/
theorem act_padRung {l : Rung m} (h : l.act (some ℓ) = some ℓ') :
    (padRung k e l).act (some (padLabels a ℓ b)) = some (padLabels a ℓ' b) := by
  obtain ⟨h₁, h₂⟩ := act_bounds h
  have hl : (padRung k e l).step = padStep k e l.step ∧ (padRung k e l).label = l.label := by
    cases l <;> exact ⟨rfl, rfl⟩
  refine act_eq_some (by rwa [hl.1, hl.2, padStep_source, padLabels_padUpright])
    (by rwa [hl.1, hl.2, padStep_target, padLabels_padUpright]) fun j => ?_
  rw [hl.1, hl.2, padStep_source, padStep_target]
  rcases padUpright_cases a b j with ⟨i, rfl⟩ | ⟨h₃, h₄⟩
  · simpa [padUpright_injective.eq_iff] using act_apply h i
  · simp [h₃, h₄ ℓ' ℓ]

/-- The labels above a ladder in the middle. -/
theorem wordAct_map_padRung : ∀ {u : List (Rung m)} {ℓ' : Labels m},
    wordAct Rung.act u (some ℓ) = some ℓ' →
      wordAct Rung.act (u.map (padRung k e)) (some (padLabels a ℓ b)) = some (padLabels a ℓ' b)
  | [], _, h => by obtain rfl := Option.some.inj h; rfl
  | l :: u, ℓ', h => by
    rcases hu : wordAct Rung.act u (some ℓ) with _ | ν
    · rw [wordAct_cons, hu] at h
      simp at h
    · rw [wordAct_cons, hu] at h
      exact wordAct_append_of_eq (u := [_]) (wordAct_map_padRung hu) (act_padRung h)

/-- Labels in the middle in the wrong order. -/
theorem IsDescent.pad {i : Fin (m - 1)} (h : IsDescent ℓ i) :
    IsDescent (padLabels a ℓ b) (padStep k e (upStep i)).2 := by
  change (_ : ℕ) < _
  rwa [show upStep (padStep k e (upStep i)).2 = padStep k e (upStep i) from rfl, padStep_source,
    padStep_target, padLabels_padUpright, padLabels_padUpright]

/-- The labels in the middle may be sorted first. -/
theorem Sorting.pad {Q : List (Rung m)} (h : Sorting ℓ s Q) {S : Labels (k + m + e)}
    {P : List (Rung (k + m + e))} (hP : Sorting (padLabels a s b) S P) :
    Sorting (padLabels a ℓ b) S (P ++ Q.map (padRung k e)) := by
  induction h with
  | nil _ => simpa using hP
  | step i hi _ ih =>
    have := Sorting.step _ (hi.pad (a := a) (b := b))
      ((swapLabels_padLabels (upStep i)).symm ▸ ih hP)
    rw [List.map_append, ← List.append_assoc]
    convert this
    exact congrArg ([·]) (swapRung_padLabels (upStep i)).symm

/-- The numbers of labels of a kind. -/
theorem card_filter_padLabels (q : Fin 3 → Prop) [DecidablePred q] :
    (Finset.univ.filter fun j => q (padLabels a ℓ b j)).card =
      (Finset.univ.filter fun j => q (a j)).card + (Finset.univ.filter fun j => q (ℓ j)).card +
        (Finset.univ.filter fun j => q (b j)).card := by
  rw [Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_add, Finset.card_filter,
    Finset.card_filter, Finset.card_filter]
  simp only [padLabels, Fin.append_left, Fin.append_right]

/-- Sorted labels in the middle are known from all labels after sorting. -/
theorem eq_of_sorting {S : Labels (k + m + e)} {P P' : List (Rung (k + m + e))} (hs : IsSorted s)
    (hs' : IsSorted s') (h : Sorting (padLabels a s b) S P) (h' : Sorting (padLabels a s' b) S P') :
    s = s' := by
  funext i
  refine eq_of_forall_le_iff fun v => ?_
  have := (h.card_filter (v ≤ ·)).symm.trans (h'.card_filter (v ≤ ·))
  rw [card_filter_padLabels, card_filter_padLabels] at this
  rw [hs.le_iff, hs'.le_iff]
  omega

/-- Further uprights with even labels are not counted among the labels `1`. -/
theorem onesBefore_padLabels (ha : ∀ j, a j ≠ 1) {i : ℕ} (hi : i ≤ m) :
    onesBefore (padLabels a ℓ b) (k + i) = onesBefore ℓ i := by
  rw [onesBefore, onesBefore, Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_add,
    Finset.card_filter]
  simp only [padLabels, Fin.append_left, Fin.append_right, ha, and_false, if_false,
    Finset.sum_const_zero, zero_add, Fin.val_castAdd, Fin.val_natAdd, add_lt_add_iff_left]
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun j _ => if_neg fun h => by omega

variable [FoamRelations (k + m + e)]

/-- Sorting in the middle is invertible. -/
theorem Sorting.inversePair_pad {Q : List (Rung m)} (h : Sorting ℓ s Q) :
    InversePair (some (padLabels a ℓ b)) (some (padLabels a s b)) (Q.map (padRung k e))
      ((revWord Q).map (padRung k e)) := by
  induction h with
  | nil _ => exact InversePair.nil _
  | step i hi _ ih =>
    have := inversePair_swapRung (hi.pad (a := a) (b := b))
    rw [show upStep (padStep k e (upStep i)).2 = padStep k e (upStep i) from rfl,
      swapLabels_padLabels, swapRung_padLabels] at this
    rw [revWord_append, List.map_append, List.map_append, ← revWord_map_padRung]
    exact this.comp ih

/-- **A cap comes from a ladder in the middle.** -/
theorem IsCap.exists_lift (ha : ∀ j, a j ≠ 1) (hb : ∀ j, b j ≠ 1) {S T : Labels (k + m + e)}
    {C P : List (Rung (k + m + e))} (hC : IsCap S T C) (hP : Sorting (padLabels a ℓ b) S P) :
    ∃ (ℓ' : Labels m) (u : List (Rung m)) (P' : List (Rung (k + m + e))),
      wordAct Rung.act u (some ℓ) = some ℓ' ∧ Sorting (padLabels a ℓ' b) T P' ∧
        LadderIso (some (padLabels a ℓ b)) (P' ++ u.map (padRung k e)) (C ++ P) ∧
        LadderIso (some (padLabels a ℓ' b)) (P ++ (revWord u).map (padRung k e))
          (revWord C ++ P') := by
  obtain ⟨r, hC⟩ := hC
  obtain ⟨s, Q, hQ⟩ := exists_sorting ℓ
  obtain ⟨_, R, hR⟩ := exists_sorting (padLabels a s b)
  obtain ⟨rfl, hPR⟩ := hP.unique (hQ.pad hR)
  have hr : r + 2 ≤ ones s := by
    obtain ⟨-, j, -, h₁, h₂, -, -, rfl⟩ := hC
    rw [← onesBefore_add_two h₁ h₂]
    exact (onesBefore_le S _).trans_eq ((hR.card_filter (· = 1)).trans
      ((card_filter_padLabels (· = 1)).trans (by simp [ha, hb, ones])))
  obtain ⟨i, h₁, h₂, hi⟩ := hQ.isSorted.exists_node hr
  obtain ⟨T', P', hP'⟩ := exists_sorting (padLabels a (meltLabels s (upStep i)) b)
  have hup : upStep (padStep k e (upStep i)).2 = padStep k e (upStep i) := rfl
  obtain ⟨C', hC', i₁, i₂⟩ := exists_slide (ℓ := padLabels a s b) (i := (padStep k e (upStep i)).2)
    (by rw [hup, padStep_target, padLabels_padUpright, h₁])
    (by rw [hup, padStep_source, padLabels_padUpright, h₂]) hR
    (by rw [hup, meltLabels_padLabels]; exact hP')
  rw [show onesBefore (padLabels a s b) (padStep k e (upStep i)).2 = r from
    (onesBefore_padLabels ha (by have := i.isLt; omega)).trans hi] at hC'
  rw [hup, meltLabels_padLabels] at i₂
  rw [hup] at i₁
  obtain ⟨rfl, j₁, j₂⟩ := hC.unique hC'
  have hu : wordAct Rung.act (.single (upStep i) :: Q) (some ℓ) = some (meltLabels s (upStep i)) :=
    wordAct_append_of_eq (u := [_]) hQ.inversePair.act (act_single_melt h₂ h₁)
  refine ⟨_, .single (upStep i) :: Q, P', hu, hP', ?_, ?_⟩
  · have a₁ := i₁.whisk_right _ (hQ.inversePair_pad (a := a) (b := b)).act
    have a₂ := hPR.symm.whisk_left C'
    have a₃ := j₁.symm.whisk_right P hP.inversePair.act
    simp only [List.append_assoc, List.map_cons, List.cons_append, List.nil_append] at a₁ a₂ ⊢
    exact a₁.trans (a₂.trans a₃)
  · have hv : wordAct Rung.act [.single (padStep k e (upStep i)).reverse]
        (some (padLabels a (meltLabels s (upStep i)) b)) = some (padLabels a s b) := by
      rw [← meltLabels_padLabels]
      exact act_rev (l := .single _) (act_single_melt
        (by rw [padStep_source, padLabels_padUpright, h₂])
        (by rw [padStep_target, padLabels_padUpright, h₁]))
    have hQ' := hQ.inversePair_pad (a := a) (b := b)
    have a₁ := hPR.whisk_right _ (wordAct_append_of_eq hv hQ'.act')
    have a₂ := (hQ'.iso'.whisk_right _ hv).whisk_left R
    have a₃ := j₂.symm.whisk_right P' hP'.inversePair.act
    have e : revWord (.single (upStep i) :: Q) = revWord Q ++ [.single (upStep i).reverse] :=
      revWord_append [_] Q
    rw [e, List.map_append]
    simp only [List.append_assoc, List.nil_append] at a₁ a₂ ⊢
    exact a₁.trans (a₂.trans (i₂.trans a₃))

/-- Ladders of caps come from ladders in the middle. -/
theorem CapLadder.exists_lift (ha : ∀ j, a j ≠ 1) (hb : ∀ j, b j ≠ 1) {S T : Labels (k + m + e)}
    {N P : List (Rung (k + m + e))} (hN : CapLadder S T N) (hP : Sorting (padLabels a ℓ b) S P) :
    ∃ (ℓ' : Labels m) (u : List (Rung m)) (P' : List (Rung (k + m + e))),
      wordAct Rung.act u (some ℓ) = some ℓ' ∧ Sorting (padLabels a ℓ' b) T P' ∧
        LadderIso (some (padLabels a ℓ b)) (P' ++ u.map (padRung k e)) (N ++ P) := by
  induction hN generalizing ℓ P with
  | nil _ => exact ⟨ℓ, [], P, rfl, hP, by simpa using LadderIso.refl _ _⟩
  | @cons _ _ _ _ w hC _ ih =>
    obtain ⟨ℓ₁, u, P₁, hu, hP₁, i₁, -⟩ := hC.exists_lift ha hb hP
    obtain ⟨ℓ', v, P', hv, hP', i₂⟩ := ih hP₁
    refine ⟨ℓ', v ++ u, P', wordAct_append_of_eq hu hv, hP', ?_⟩
    have a₁ := i₂.whisk_right _ (wordAct_map_padRung hu)
    have a₂ := i₁.whisk_left w
    simp only [List.append_assoc, List.map_append] at a₁ ⊢
    exact a₁.trans a₂

/-- Labels that are sorted alike are joined by an invertible ladder in the middle. -/
theorem Sorting.exists_middle {S : Labels (k + m + e)} {P P' : List (Rung (k + m + e))}
    (h : Sorting (padLabels a ℓ b) S P) (h' : Sorting (padLabels a ℓ' b) S P') :
    ∃ u : List (Rung m), wordAct Rung.act u (some ℓ) = some ℓ' ∧
      LadderIso (some (padLabels a ℓ b)) (P' ++ u.map (padRung k e)) P := by
  obtain ⟨s, Q, hQ⟩ := exists_sorting ℓ
  obtain ⟨s', Q', hQ'⟩ := exists_sorting ℓ'
  obtain ⟨_, R, hR⟩ := exists_sorting (padLabels a s b)
  obtain ⟨_, R', hR'⟩ := exists_sorting (padLabels a s' b)
  obtain ⟨rfl, i₁⟩ := h.unique (hQ.pad hR)
  obtain ⟨rfl, i₂⟩ := h'.unique (hQ'.pad hR')
  obtain rfl := eq_of_sorting hQ.isSorted hQ'.isSorted hR hR'
  refine ⟨revWord Q' ++ Q, wordAct_append_of_eq hQ.inversePair.act hQ'.inversePair.act', ?_⟩
  have hq := (hQ.inversePair_pad (a := a) (b := b)).act
  have hq' := hQ'.inversePair_pad (a := a) (b := b)
  have a₁ := i₂.whisk_right _ (wordAct_append_of_eq hq hq'.act')
  have a₂ := (hq'.iso'.whisk_right _ hq).whisk_left R'
  have a₃ := ((hR'.unique hR).2.whisk_right _ hq).trans i₁.symm
  simp only [List.append_assoc, List.map_append, List.nil_append] at a₁ a₂ ⊢
  exact a₁.trans (a₂.trans a₃)

/-- **Ladders of cups above caps come from ladders in the middle.** -/
theorem NormalLadder.exists_lift (ha : ∀ j, a j ≠ 1) (hb : ∀ j, b j ≠ 1) {S T : Labels (k + m + e)}
    {N P P' : List (Rung (k + m + e))} (hN : NormalLadder S T N)
    (hP : Sorting (padLabels a ℓ b) S P) (hP' : Sorting (padLabels a ℓ' b) T P') :
    ∃ u : List (Rung m), wordAct Rung.act u (some ℓ) = some ℓ' ∧
      LadderIso (some (padLabels a ℓ b)) (P' ++ u.map (padRung k e)) (N ++ P) := by
  induction hN generalizing ℓ' P' with
  | caps hN =>
    obtain ⟨ℓ₁, u, P₁, hu, hP₁, i₁⟩ := hN.exists_lift ha hb hP
    obtain ⟨v, hv, i₂⟩ := hP₁.exists_middle hP'
    refine ⟨v ++ u, wordAct_append_of_eq hu hv, ?_⟩
    have a₁ := i₂.whisk_right _ (wordAct_map_padRung hu)
    simp only [List.append_assoc, List.map_append] at a₁ ⊢
    exact a₁.trans i₁
  | @cup _ _ C _ hC _ ih =>
    obtain ⟨ℓ₁, u, P₁, hu, hP₁, -, i₁⟩ := hC.exists_lift ha hb hP'
    obtain ⟨v, hv, i₂⟩ := ih hP₁
    refine ⟨revWord u ++ v, wordAct_append_of_eq hv (wordAct_revWord hu), ?_⟩
    have a₁ := i₁.whisk_right _ (wordAct_map_padRung hv)
    have a₂ := i₂.whisk_left (revWord C)
    simp only [List.append_assoc, List.map_append] at a₁ ⊢
    exact a₁.trans a₂

/-- **A ladder that begins and ends with the same even labels on further uprights** is a sum of
shifts of a ladder in which nothing is attached to them. -/
theorem exists_isMultiple_pad (ha : ∀ j, a j ≠ 1) (hb : ∀ j, b j ≠ 1) {w : List (Rung (k + m + e))}
    (hw : wordAct Rung.act w (some (padLabels a ℓ b)) = some (padLabels a ℓ' b)) :
    ∃ v : List (Rung m), wordAct Rung.act v (some ℓ) = some ℓ' ∧
      IsMultiple (some (padLabels a ℓ b)) (v.map (padRung k e)) w := by
  obtain ⟨_, P, hP⟩ := exists_sorting (padLabels a ℓ b)
  obtain ⟨_, P', hP'⟩ := exists_sorting (padLabels a ℓ' b)
  obtain ⟨N, hN, h⟩ := (exists_reduces hw hP hP').exists_isMultiple
  obtain ⟨v, hv, hi⟩ := hN.exists_lift ha hb hP hP'
  have h₁ := hP.inversePair
  have h₂ := hP'.inversePair
  refine ⟨v, hv, (h.whisk (revWord P') h₁.act).of_iso ?_ ?_⟩
  · have a₁ := h₂.iso.whisk_right w hw
    have a₂ := h₁.iso.whisk_left (revWord P' ++ P' ++ w)
    simp only [List.append_assoc, List.nil_append, List.append_nil] at a₁ a₂ ⊢
    exact (a₂.trans a₁).symm
  · have a₁ := h₂.iso.whisk_right _ (wordAct_map_padRung hv)
    have a₂ := hi.symm.whisk_left (revWord P')
    simp only [List.append_assoc, List.nil_append] at a₁ a₂ ⊢
    exact a₂.trans a₁

end FoamCat.Sl2
