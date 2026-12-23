/-
Ladders among all enhanced sl2 webs, and their colourings.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Paths
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Closing
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.UprightTrace

/-!
# Ladders among all webs

A ladder is a web in which the heights change at one brick from level to level, by the label of a
rung.  The colourings of its levels are those of the uprights.

* `FoamCat.Sl2.AllWebs.rungRow`: the row of a rung.
* `FoamCat.Sl2.AllWebs.wordAct_map_rungRow`: ladders act on levels like on labels.
* `FoamCat.Sl2.AllWebs.pairOf`: the heights of the two pigments of a colouring of the uprights.
* `FoamCat.Sl2.AllWebs.isPath_map_rungRow`: **the colourings of a ladder** as a web are its
  colourings.
-/

open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {ℓ ℓ' : Labels m} {r : Rung m}

/-! ### Levels -/

/-- The row of a rung: the height changes between its two uprights. -/
def rungRow (r : Rung m) : Row := single (((r.step.2 : ℕ) : ℤ) + 1) ((r.step.1 : ℤ) * r.label)

/-- The changes at the row of a rung. -/
theorem rungRow_apply (r : Rung m) (i : ℤ) :
    rungRow r i = if i = (r.step.2 : ℕ) + 1 then (r.step.1 : ℤ) * r.label else 0 := by
  rw [rungRow, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The heights rise by the label of an upright. -/
theorem labelLevel_succ (ℓ : Labels m) (s : Fin m) :
    labelLevel ℓ (((s : ℕ) : ℤ) + 1) = labelLevel ℓ ((s : ℕ) : ℤ) + ((ℓ s : ℕ) : ℤ) :=
  labelSum_succ ℓ s

/-- Away from the uprights the heights do not change. -/
theorem labelLevel_succ_of_notMem (ℓ : Labels m) {i : ℤ} (hi : i < 0 ∨ m ≤ i) :
    labelLevel ℓ (i + 1) = labelLevel ℓ i := by
  simp only [labelLevel, labelSum]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- A place is that of an upright, or the heights do not change there. -/
theorem upright_cases (m : ℕ) (i : ℤ) : (∃ s : Fin m, i = ((s : ℕ) : ℤ)) ∨ i < 0 ∨ m ≤ i := by
  by_cases h : 0 ≤ i ∧ i < m
  · exact .inl ⟨⟨i.toNat, by omega⟩, by simp only; omega⟩
  · exact .inr (by omega)

/-- The heights rise by at most `2`. -/
theorem labelLevel_succ_le (ℓ : Labels m) (i : ℤ) : labelLevel ℓ i ≤ labelLevel ℓ (i + 1) ∧
    labelLevel ℓ (i + 1) ≤ labelLevel ℓ i + 2 := by
  rcases upright_cases m i with ⟨s, rfl⟩ | h
  · rw [labelLevel_succ]
    omega
  · rw [labelLevel_succ_of_notMem ℓ h]
    omega

/-- The level above a rung. -/
theorem labelLevel_act (h : r.act (some ℓ) = some ℓ') (i : ℤ) :
    labelLevel ℓ' i = labelLevel ℓ i + rungRow r i := by
  rw [labelLevel, labelLevel, labelSum_act h, rungRow_apply]
  congr 1
  exact if_congr (by omega) rfl rfl

/-- The row of a rung is one between the levels of its labels. -/
theorem isRow_rungRow (h : r.act (some ℓ) = some ℓ') : IsRow (rungRow r) (labelLevel ℓ) := by
  intro i
  have h₁ := labelLevel_act h
  have h₂ := labelLevel_succ_le ℓ' (i - 1)
  have h₃ := labelLevel_succ_le ℓ' i
  have h₄ := labelLevel_succ_le ℓ i
  rw [sub_add_cancel] at h₂
  refine ⟨by rw [← h₁, ← h₁]; omega, ?_, ?_⟩
  · rw [rungRow_apply]
    split_ifs
    · rw [Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_natCast]
      cases r <;> simp [Rung.label]
    · simp
  · by_cases hi : i + 1 = (r.step.2 : ℕ) + 1
    · rw [← h₁, show labelLevel ℓ i = labelLevel ℓ' i by
        rw [h₁, rungRow_apply, if_neg (by omega), add_zero]]
      omega
    · rw [rungRow_apply, if_neg hi]
      omega

/-- The row of a rung acts on levels like the rung on labels. -/
theorem act_rungRow (h : r.act (some ℓ) = some ℓ') :
    (rungRow r).act (some (labelLevel ℓ)) = some (labelLevel ℓ') :=
  (if_pos (isRow_rungRow h)).trans (congrArg some (funext fun i => (labelLevel_act h i).symm))

/-- **Ladders act on levels** like on labels. -/
theorem wordAct_map_rungRow : ∀ {u : List (Rung m)} {ℓ' : Labels m},
    wordAct Rung.act u (some ℓ) = some ℓ' →
      wordAct Row.act (u.map rungRow) (some (labelLevel ℓ)) = some (labelLevel ℓ')
  | [], _, h => by obtain rfl := Option.some.inj h; rfl
  | l :: u, ℓ', h => by
    rcases hu : wordAct Rung.act u (some ℓ) with _ | ν
    · rw [wordAct_cons, hu] at h
      simp [Rung.act] at h
    · rw [wordAct_cons, hu] at h
      rw [List.map_cons, wordAct_cons, wordAct_map_rungRow hu, act_rungRow h]

/-! ### Colourings -/

/-- The heights of the two pigments of a colouring of the uprights: they rise at the uprights with
the pigment. -/
def pairOf (R : Colouring m) : Pair := fun p => leftCount (R (finTwoEquiv p))

variable {R L : Colouring m}

/-- The heights rise by one at an upright with the pigment. -/
theorem pairOf_succ (R : Colouring m) (p : Fin 2) (s : Fin m) :
    pairOf R p (((s : ℕ) : ℤ) + 1) = pairOf R p ((s : ℕ) : ℤ) + (R (finTwoEquiv p) s).toNat :=
  leftCount_succ _ s

/-- Away from the uprights the heights do not change. -/
theorem pairOf_succ_of_notMem (R : Colouring m) (p : Fin 2) {i : ℤ} (hi : i < 0 ∨ m ≤ i) :
    pairOf R p (i + 1) = pairOf R p i := by
  rw [pairOf, leftCount, leftCount]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun _ _ => rfl
  omega

/-- On the left of the uprights the heights are zero. -/
theorem pairOf_of_nonpos (R : Colouring m) (p : Fin 2) {i : ℤ} (hi : i ≤ 0) : pairOf R p i = 0 :=
  leftCount_of_nonpos _ hi

/-- Two functions that are zero far on the left and change equally are equal. -/
theorem eq_of_forall_succ {f g : ℤ → ℤ} {n : ℤ} (h₀ : ∀ i < n, f i = g i)
    (h : ∀ i, f (i + 1) - f i = g (i + 1) - g i) : f = g := by
  funext i
  rcases lt_or_ge i n with hi | hi
  · exact h₀ i hi
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = n - 1 + k := ⟨(i - (n - 1)).toNat, by omega⟩
    clear hi
    induction k with
    | zero => simpa using h₀ (n - 1) (by omega)
    | succ k ih =>
      have := h (n - 1 + k)
      push_cast
      rw [← add_assoc]
      omega

/-- The heights of a colouring add up to those of its labels. -/
theorem sum_pairOf (R : Colouring m) (i : ℤ) :
    ∑ p, pairOf R p i = labelLevel (Colouring.labels R) i := by
  refine congrFun (eq_of_forall_succ (f := fun i => ∑ p, pairOf R p i) (n := 0) (fun i hi => ?_)
    fun i => ?_) i
  · simp [pairOf_of_nonpos R _ hi.le, labelLevel, Int.toNat_of_nonpos hi.le, labelSum]
  · rcases upright_cases m i with ⟨s, rfl⟩ | h
    · simp only [labelLevel_succ, pairOf_succ, Fin.sum_univ_two]
      have : ((Colouring.labels R s : ℕ) : ℤ) = (R false s).toNat + (R true s).toNat := by
        rw [← labels_eq_iff_toNat.1 (rfl : Colouring.labels R = _) s]
        push_cast
        rfl
      rw [this]
      simp only [show finTwoEquiv 0 = false from rfl, show finTwoEquiv 1 = true from rfl]
      ring
    · simp [labelLevel_succ_of_notMem _ h, pairOf_succ_of_notMem _ _ h]

/-- The heights determine the colouring. -/
theorem pairOf_injective : Function.Injective (pairOf : Colouring m → Pair) := fun R R' h => by
  funext p s
  have h₁ := pairOf_succ R (finTwoEquiv.symm p) s
  have h₂ := pairOf_succ R' (finTwoEquiv.symm p) s
  rw [h, h₂, Equiv.apply_symm_apply] at h₁
  have h₃ : (R' p s).toNat = (R p s).toNat := by omega
  revert h₃
  cases R p s <;> cases R' p s <;> simp

/-- The heights of a colouring of the uprights colour a level. -/
theorem isColouring_pairOf (R : Colouring m) : IsColouring (pairOf R) := fun p i => by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  rw [add_sub_cancel_right, sum_pairOf, sum_pairOf]
  rcases upright_cases m i with ⟨s, rfl⟩ | h
  · rw [pairOf_succ, labelLevel_succ, add_sub_cancel_left, add_sub_cancel_left,
      ← labels_eq_iff_toNat.1 (rfl : Colouring.labels R = _) s]
    generalize finTwoEquiv p = q
    unfold Follows
    cases q <;> cases R false s <;> cases R true s <;> decide
  · simp [labelLevel_succ_of_notMem _ h, pairOf_succ_of_notMem _ _ h, Follows]

/-- **The colourings of a level** of a ladder are those of its uprights. -/
theorem fits_labelLevel_iff {b : Pair} :
    fits (some (labelLevel ℓ)) b ↔ ∃ R, Colouring.labels R = ℓ ∧ b = pairOf R := by
  constructor
  · rintro ⟨hb, hc, n, hn⟩
    have hb : ∀ i, ∑ p, b p i = labelLevel ℓ i := fun i => (congrFun (Option.some.inj hb) i).symm
    have hs : ∀ p i, b p (i + 1) - b p i = 0 ∨
        b p (i + 1) - b p i = (labelLevel ℓ (i + 1) - labelLevel ℓ i).sign := fun p i => by
      simpa [Follows, ← hb] using hc p (i + 1)
    obtain ⟨R, hR⟩ : ∃ R : Colouring m, ∀ p s, R p s =
        decide (b (finTwoEquiv.symm p) (s.1 + 1) ≠ b (finTwoEquiv.symm p) s.1) :=
      ⟨fun p s => _, fun _ _ => rfl⟩
    have e : b = pairOf R := funext fun p => eq_of_forall_succ (n := min n 0) (fun i hi => by
        rw [hn i (by omega), pairOf_of_nonpos R p (by omega)]) fun i => by
      rcases upright_cases m i with ⟨s, rfl⟩ | h
      · have h₁ := hs p s.1
        rw [pairOf_succ, hR, Equiv.symm_apply_apply, add_sub_cancel_left]
        rw [labelLevel_succ, add_sub_cancel_left] at h₁
        by_cases h₂ : b p (s.1 + 1) = b p s.1
        · simp [h₂]
        · have h₃ := h₁.resolve_left (sub_ne_zero.2 h₂)
          have h₄ : (0 : ℤ) < (ℓ s : ℕ) := by
            by_contra h
            rw [show ((ℓ s : ℕ) : ℤ) = 0 by omega, Int.sign_zero, sub_eq_zero] at h₃
            exact h₂ h₃
          simp [h₂, h₃, Int.sign_eq_one_of_pos h₄]
      · have h₁ := hs p i
        rw [labelLevel_succ_of_notMem _ h, sub_self, Int.sign_zero, or_self] at h₁
        rw [h₁, pairOf_succ_of_notMem _ _ h, sub_self]
    refine ⟨R, funext fun s => Fin.ext ?_, e⟩
    have h₁ := hb (s.1 + 1)
    have h₂ := hb s.1
    rw [e, sum_pairOf, labelLevel_succ] at h₁
    rw [e, sum_pairOf] at h₂
    rw [labelLevel_succ] at h₁
    omega
  · rintro ⟨R, rfl, rfl⟩
    exact ⟨congrArg some (funext fun i => (sum_pairOf R i).symm), isColouring_pairOf R, 0,
      fun i hi p => pairOf_of_nonpos R p hi.le⟩

/-! ### Rungs -/

/-- A pigment that moves along a rung changes its height between the two uprights. -/
theorem pairOf_move {a : Step m} {p : Bool} (h : Colouring.CanMove a p R) :
    pairOf (Colouring.move a p R) =
      raise (pairOf R) ((a.2 : ℕ) + 1) a.1 {finTwoEquiv.symm p} := by
  funext x i
  rw [pairOf, leftCount_move h, raise]
  simp only [Finset.mem_singleton, Equiv.eq_symm_apply]
  rfl

/-- A level is followed by the one after a change of heights at one brick, if both are coloured. -/
theorem isNext_raise {b : Pair} {i : ℤ} {ε : ℤˣ} {S : Finset (Fin 2)} (hb : IsColouring b)
    (ha : IsColouring (raise b i ε S)) : IsNext (raise b i ε S) b := by
  refine ⟨ha, fun p j => ⟨?_, ?_⟩⟩
  · rw [sum_raise, raise, add_sub_cancel_left, add_sub_cancel_left]
    by_cases hj : j = i
    · by_cases hp : p ∈ S
      · right
        have : (0 : ℤ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨p, hp⟩
        rw [if_pos ⟨hp, hj⟩, if_pos hj, Int.sign_mul, Int.sign_eq_one_of_pos this, one_mul]
        rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl
      · exact .inl (if_neg fun h => hp h.1)
    · exact .inl (if_neg fun h => hj h.2)
  · by_cases hj : j + 1 = i
    · have := ha p (j + 1)
      simp only [add_sub_cancel_right] at this
      rw [sum_raise b i ε S j, if_neg (by omega), add_zero] at this
      rwa [show raise b i ε S p j = b p j by rw [raise, if_neg fun h => by omega, add_zero]] at this
    · have := hb p (j + 1)
      rw [add_sub_cancel_right] at this
      rwa [sum_raise b i ε S, if_neg hj, add_zero, raise, if_neg fun h => hj h.2, add_zero]

/-- A pigment whose height changes between two uprights can move between them. -/
theorem canMove_of_pairOf_eq {a : Step m} {S : Finset (Fin 2)} {p : Fin 2} (hp : p ∈ S)
    (h : pairOf L = raise (pairOf R) ((a.2 : ℕ) + 1) a.1 S) :
    Colouring.CanMove a (finTwoEquiv p) R := by
  have h₁ := pairOf_succ L p (Step.left (1, a.2))
  have h₂ := pairOf_succ L p (Step.right (1, a.2))
  have h₃ := pairOf_succ R p (Step.left (1, a.2))
  have h₄ := pairOf_succ R p (Step.right (1, a.2))
  rw [h] at h₁ h₂
  simp only [raise, hp, true_and, Step.left, Step.right, Nat.cast_add, Nat.cast_one] at h₁ h₂ h₃ h₄
  rw [if_pos trivial, if_neg (by omega)] at h₁
  rw [if_pos trivial, if_neg (by omega)] at h₂
  have hle := fun (R : Colouring m) s => Bool.toNat_le (R (finTwoEquiv p) s)
  have h₅ := hle L ⟨a.2, by omega⟩
  have h₆ := hle L ⟨a.2 + 1, by omega⟩
  have h₇ := hle R ⟨a.2, by omega⟩
  have h₈ := hle R ⟨a.2 + 1, by omega⟩
  rcases Int.units_eq_one_or a.1 with e | e <;>
    simp only [e, Units.val_one, Units.val_neg, Colouring.CanMove, Step.source, Step.target,
      Step.left, Step.right, if_true, show (-1 : ℤˣ) ≠ 1 by decide, if_false] at h₁ h₂ ⊢ <;>
    exact ⟨Bool.toNat_eq_one.1 (by omega), Bool.toNat_eq_zero.1 (by omega)⟩

/-- The colourings above and below a rung differ between its uprights. -/
theorem rungMove_iff : Colouring.rungMove r L R ↔ ∃ S : Finset (Fin 2), S.card = r.label ∧
    pairOf L = raise (pairOf R) ((r.step.2 : ℕ) + 1) r.step.1 S := by
  have h₂ : ∀ {a : Step m} {p : Bool}, Colouring.CanMove a p R → Colouring.CanMove a (!p) R →
      pairOf (Colouring.move a (!p) (Colouring.move a p R)) =
        raise (pairOf R) ((a.2 : ℕ) + 1) a.1 Finset.univ := fun {a p} h h' => by
    rw [pairOf_move ((Colouring.canMove_move_of_ne (by simp)).2 h'), pairOf_move h]
    funext x i
    simp only [raise, Finset.mem_singleton, Equiv.eq_symm_apply, Finset.mem_univ, true_and]
    generalize finTwoEquiv x = q
    cases p <;> cases q <;> simp
  constructor
  · intro h
    cases r with
    | single a =>
      obtain ⟨p, hp, rfl⟩ := h
      exact ⟨_, Finset.card_singleton _, pairOf_move hp⟩
    | double a =>
      obtain ⟨p, hp, hp', rfl⟩ := h
      exact ⟨Finset.univ, rfl, h₂ hp hp'⟩
  · rintro ⟨S, hS, h⟩
    cases r with
    | single a =>
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hS
      have hp : Colouring.CanMove a _ R := canMove_of_pairOf_eq (Finset.mem_singleton_self p) h
      exact ⟨_, hp, pairOf_injective (h.trans (by
        rw [pairOf_move hp, Equiv.symm_apply_apply]
        rfl))⟩
    | double a =>
      obtain rfl : S = Finset.univ := Finset.eq_univ_of_card S hS
      have hp := fun p => canMove_of_pairOf_eq (Finset.mem_univ p) h
      exact ⟨false, hp 0, hp 1, pairOf_injective (h.trans (h₂ (hp 0) (hp 1)).symm)⟩

/-- The heights change in the direction of the rung. -/
theorem sign_step_mul_label (r : Rung m) : ((r.step.1 : ℤ) * r.label).sign = r.step.1 := by
  rcases Int.units_eq_one_or r.step.1 with e | e <;> cases r <;> simp [Rung.label, e]

/-- **The colourings above a rung** are those of its row. -/
theorem rowStep_rungRow_iff (h : r.act (some (Colouring.labels R)) = some ℓ') {a : Pair} :
    rowStep (rungRow r) a (pairOf R) ↔ ∃ L, Colouring.rungMove r L R ∧ a = pairOf L := by
  constructor
  · intro ha
    have hf := fits_act ha (fits_labelLevel_iff.2 ⟨R, rfl, rfl⟩)
    rw [act_rungRow h] at hf
    obtain ⟨L, -, rfl⟩ := fits_labelLevel_iff.1 hf
    let S : Finset (Fin 2) :=
      {p | pairOf L p ((r.step.2 : ℕ) + 1) ≠ pairOf R p ((r.step.2 : ℕ) + 1)}
    have e : pairOf L = raise (pairOf R) ((r.step.2 : ℕ) + 1) r.step.1 S := by
      funext p i
      have h₁ := (ha.2.2 p i).1
      rw [ha.1, add_sub_cancel_left, rungRow_apply] at h₁
      rw [raise]
      by_cases hi : i = (r.step.2 : ℕ) + 1
      · subst hi
        rw [if_pos rfl, Follows, sign_step_mul_label] at h₁
        by_cases hp : p ∈ S
        · rw [if_pos ⟨hp, rfl⟩, ← h₁.resolve_left (sub_ne_zero.2 (Finset.mem_filter.1 hp).2),
            add_sub_cancel]
        · rw [if_neg fun h => hp h.1, add_zero]
          exact not_not.1 fun h => hp (Finset.mem_filter.2 ⟨Finset.mem_univ p, h⟩)
      · rw [if_neg hi, Follows, Int.sign_zero, or_self, sub_eq_zero] at h₁
        rw [h₁, if_neg fun h => hi h.2, add_zero]
    refine ⟨L, rungMove_iff.2 ⟨S, ?_, e⟩, rfl⟩
    have h₁ := ha.1 ((r.step.2 : ℕ) + 1)
    rw [e, sum_raise, if_pos rfl, rungRow_apply, if_pos rfl, add_right_inj, mul_comm] at h₁
    exact_mod_cast mul_left_cancel₀ (Units.ne_zero _) h₁
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨S, hS, e⟩ := rungMove_iff.1 hL
    have hc := isColouring_pairOf L
    rw [e] at hc ⊢
    refine ⟨fun i => ?_, isNext_raise (isColouring_pairOf R) hc⟩
    rw [sum_raise, rungRow_apply, hS, mul_comm]

/-- The colourings above and below a rung are above and below its row. -/
theorem rowStep_rungRow (h : Colouring.rungMove r L R) :
    rowStep (rungRow r) (pairOf L) (pairOf R) :=
  (rowStep_rungRow_iff (Colouring.fits_step r _ L R h rfl)).2 ⟨L, h, rfl⟩

/-- **The colourings of a ladder** as a web are its colourings. -/
theorem isPath_map_rungRow {u : List (Rung m)} (h : wordAct Rung.act u (some ℓ) = some ℓ')
    {s : List Pair} : IsPath fits rowStep (some (labelLevel ℓ)) (u.map rungRow) s ↔
      ∃ t, IsPath Colouring.fits Colouring.rungMove (some ℓ) u t ∧ s = t.map pairOf := by
  induction u generalizing s ℓ' with
  | nil =>
    constructor
    · rintro ⟨⟨b, rfl⟩, b', hb, hf⟩
      obtain rfl : b = b' := by simpa using hb
      obtain ⟨R, rfl, rfl⟩ := fits_labelLevel_iff.1 hf
      exact ⟨[R], ⟨⟨R, rfl⟩, R, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨R, rfl⟩, R', hR, hf⟩, rfl⟩
      obtain rfl : R = R' := by simpa using hR
      exact ⟨⟨pairOf R, rfl⟩, _, rfl, fits_labelLevel_iff.2 ⟨R, (Option.some.inj hf).symm, rfl⟩⟩
  | cons r u ih =>
    rcases hu : wordAct Rung.act u (some ℓ) with _ | ν
    · rw [wordAct_cons, hu] at h
      simp [Rung.act] at h
    · rw [wordAct_cons, hu] at h
      have hν : ∀ {R : Colouring m} {t : List (Colouring m)},
          IsPath Colouring.fits Colouring.rungMove (some ℓ) u (R :: t) →
            r.act (some (Colouring.labels R)) = some ℓ' := fun {R t} ht => by
        obtain ⟨hc, e, he, hf⟩ := ht
        rw [← hc.ok_head Colouring.fits_step he hf, hu, h]
      constructor
      · rintro ⟨⟨a, b, s, rfl, hab, hc⟩, e, he, hf⟩
        obtain ⟨t, ht, e'⟩ := (ih hu).1 ⟨hc, e, by simpa using he, hf⟩
        obtain ⟨R, t, rfl⟩ := ht.1.exists_cons
        obtain ⟨rfl, rfl⟩ := List.cons.inj e'
        obtain ⟨L, hL, rfl⟩ := (rowStep_rungRow_iff (hν ht)).1 hab
        exact ⟨L :: R :: t, ⟨⟨L, R, t, rfl, hL, ht.1⟩, by simpa using ht.2⟩, rfl⟩
      · rintro ⟨_, ⟨⟨L, R, t, rfl, hL, hc⟩, ht⟩, rfl⟩
        have ht : IsPath Colouring.fits Colouring.rungMove (some ℓ) u (R :: t) :=
          ⟨hc, by simpa using ht⟩
        obtain ⟨hc', e⟩ := (ih hu).2 ⟨R :: t, ht, rfl⟩
        exact ⟨⟨pairOf L, pairOf R, t.map pairOf, rfl,
          (rowStep_rungRow_iff (hν ht)).2 ⟨L, hL, rfl⟩, hc'⟩, by simpa using e⟩

end FoamCat.Sl2.AllWebs
