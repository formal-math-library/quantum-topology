/-
Rungs of sl2 ladders that move to an empty row.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Membranes
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Pictures
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovieGauge

/-!
# Rungs that move to an empty row

A rung of a drawn ladder can move to an empty row above or below it. Every colouring of the ladder
has one colouring after the move, and the weight of the membrane is one.

* `FoamCat.Sl2.slideRows`: a rung and an empty row.
* `FoamCat.Sl2.exists_localStep_slide`: the move acts as the identity on coloured ladders.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {w w' : Rows m} {H H' : ℤ × ℤ →₀ ℤ}

/-- Two rows with one rung, below (`false`) or above (`true`) an empty row. -/
def slideRows (r : Rung m) : Bool → Rows m
  | false => [none, some r]
  | true => [some r, none]

/-- The exponents of a step at which a rung moves to an empty row. -/
theorem stepExp_slide {r : Rung m} {L R : Colouring m} (h : Colouring.rungMove r L R) (c : ℤ) :
    SameExp (PairState.stepExp (c % 2) (pairAt r.step.2 L) (pairAt r.step.2 L)
        (pairAt r.step.2 R) (pairAt r.step.2 R)) 0 ∧
      SameExp (PairState.stepExp (c % 2) (pairAt r.step.2 L) (pairAt r.step.2 R)
        (pairAt r.step.2 L) (pairAt r.step.2 R)) 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, c % 2 = ((k : ℕ) : ℤ) :=
    ⟨⟨(c % 2).toNat, by omega⟩, by simp only; omega⟩
  rw [hk]
  cases r with
  | single a =>
    obtain ⟨p, hp, rfl⟩ := h
    rw [Rung.step, pairAt_move]
    have hp := canMove_iff.1 hp
    exact ⟨(PairState.stepExp_up k a.dir p p _ hp).2, (PairState.stepExp_down k a.dir p p _ hp).2⟩
  | double a =>
    obtain ⟨p, hp, hp', rfl⟩ := h
    rw [Rung.step, pairAt_move, pairAt_move]
    have hR : pairAt a.2 R = (PairState.only (!a.dir), PairState.only (!a.dir)) := by
      have h₁ := canMove_iff.1 hp
      have h₂ := canMove_iff.1 hp'
      cases p <;> exact Prod.ext (by assumption) (by assumption)
    have hL : ((pairAt a.2 R).put p a.dir).put (!p) a.dir =
        (PairState.only a.dir, PairState.only a.dir) := by
      cases p <;> rfl
    rw [hL, hR]
    exact PairState.stepExp_double k a.dir

section Families

variable {r : Rung m} {t : Bool} {b : Fin 2 → ℤ × ℤ →₀ ℤ}

/-- Between the two rows the heights are those on the other side of the empty row. -/
theorem apply_slideRows (hb : IsHeightFamily H b) (hH : Shows ℓ (w ++ slideRows r t ++ w') H)
    (x : Fin 2) {i : ℕ} (hi : i ≤ m) : b x (i, (w.length : ℤ) + 1) =
      b x (i, if t then (w.length : ℤ) + 2 else w.length) := by
  cases t with
  | false => exact (apply_row_none hb (by simpa [slideRows] using hH) x hi).symm
  | true =>
    have hH' : Shows ℓ ((w ++ [some r]) ++ none :: w') H := by simpa [slideRows] using hH
    simpa [add_assoc] using apply_row_none hb hH' x hi

/-- Between the two rows the colouring is the one on the other side of the empty row. -/
theorem levelColouring_slideRows (hb : IsHeightFamily H b)
    (hH : Shows ℓ (w ++ slideRows r t ++ w') H) : levelColouring m b ((w.length : ℤ) + 1) =
      levelColouring m b (if t then (w.length : ℤ) + 2 else w.length) := by
  funext p s
  have h₁ := apply_slideRows hb hH (finTwoEquiv.symm p) s.2.le
  have h₂ := apply_slideRows hb hH (finTwoEquiv.symm p) (i := s + 1) s.2
  push_cast at h₂
  simp only [levelColouring, h₁, h₂]

/-- Across the two rows pigments move along the rung. -/
theorem rungMove_slideRows (hb : IsHeightFamily H b)
    (hH : Shows ℓ (w ++ slideRows r t ++ w') H) : Colouring.rungMove r
      (levelColouring m b w.length) (levelColouring m b ((w.length : ℤ) + 2)) := by
  have h := levelColouring_slideRows hb hH
  cases t with
  | false =>
    have hH' : Shows ℓ ((w ++ [none]) ++ some r :: w') H := by simpa [slideRows] using hH
    have := rungMove_levelColouring hb hH'
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, h,
      add_assoc] at this
    simpa using this
  | true =>
    have := rungMove_levelColouring hb (by simpa [slideRows] using hH)
    simpa [h] using this

/-- The picture of the two rows. -/
theorem isPicture_slideRows (hb : IsHeightFamily H b) (hH : Shows ℓ (w ++ slideRows r t ++ w') H) :
    IsPicture b (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
      (fun x => b x ((r.step.2 : ℕ), (w.length : ℤ) + 1))
      (pairAt r.step.2 (levelColouring m b w.length))
      (pairAt r.step.2 (levelColouring m b (if t then (w.length : ℤ) + 2 else w.length)))
      (pairAt r.step.2 (levelColouring m b ((w.length : ℤ) + 2))) := by
  rw [← levelColouring_slideRows hb hH]
  cases t with
  | false => exact hH.isPicture hb (r₁ := none) (r₂ := some r) (by simp) (by simp)
  | true => exact hH.isPicture hb (r₁ := some r) (r₂ := none) (by simp) (by simp)

/-- The path of the two rows. -/
theorem rowPath_slideRows (hb : IsHeightFamily H b) (hH : Shows ℓ (w ++ slideRows r t ++ w') H) :
    rowPath b (slideRows r t) w.length =
      [levelColouring m b w.length, levelColouring m b ((w.length : ℤ) + 2)] := by
  cases t with
  | false => simpa [slideRows, rowPath, add_assoc] using levelColouring_slideRows hb hH
  | true => simp [slideRows, rowPath, add_assoc]

/-- The factor of the two rows. -/
theorem rowGauge_slideRows (δ : K) (hb : IsHeightFamily H b)
    (hH : Shows ℓ (w ++ slideRows r t ++ w') H) :
    rowGauge δ b (slideRows r t) w.length = rungGauge δ b ((w.length : ℤ) + 2) r := by
  cases t with
  | false => simp [slideRows, rowGauge, add_assoc]
  | true =>
    have h := apply_slideRows hb hH 1 (i := (r.step.2 : ℕ) + 1) (by omega)
    have hl := levelColouring_slideRows hb hH
    cases r with
    | single a =>
      simp only [Nat.cast_add, Nat.cast_one, if_true, Rung.step] at h hl
      simp [slideRows, rowGauge, rungGauge, hl, h]
    | double a => simp [slideRows, rowGauge, rungGauge]

/-- A rung above an empty row can slide down. -/
theorem Shows.canSlide (hH : Shows ℓ (w ++ slideRows r true ++ w') H) :
    CanSlide H (((r.step.2 : ℕ) : ℤ) + 1) w.length := by
  have h₁ := fun (i : ℕ) hi => Shows.sub_row (w := w) (o := some r) (w' := none :: w') (i := i)
    (by simpa [slideRows] using hH) hi
  have h₂ := fun (i : ℕ) hi => Shows.sub_row (w := w ++ [some r]) (o := none) (w' := w') (i := i)
    (by simpa [slideRows] using hH) hi
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two, Option.elim_none] at h₂
  have hm := r.step.2.2
  refine ⟨?_, Or.inl ?_, Or.inl ?_⟩
  · have := h₂ (r.step.2 + 1) (by omega)
    push_cast at this
    linarith
  · have := h₂ r.step.2 (by omega)
    rw [add_sub_cancel_right]
    linarith
  · have := h₁ (r.step.2 + 1 + 1) (by omega)
    simp only [Option.elim_some, Nat.add_eq_left, one_ne_zero, if_false] at this
    push_cast at this
    linarith

/-- The web after the slide. -/
theorem Shows.eq_slid (hH' : Shows ℓ (w ++ slideRows r false ++ w') H') {d : ℤ}
    (hd : H' = H + single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) d) :
    H' = slid H (((r.step.2 : ℕ) : ℤ) + 1) w.length := by
  have h := Shows.sub_row (w := w) (o := none) (w' := some r :: w') (i := r.step.2 + 1)
    (by simpa [slideRows] using hH') (by omega)
  rw [Option.elim_none, hd] at h
  simp only [Nat.cast_add, Nat.cast_one, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_apply, Prod.mk.injEq, add_eq_left, one_ne_zero, and_false, if_false,
    add_zero] at h
  rw [hd, slid, copyValue]
  congr 2
  linarith

/-- The heights of a family after the rung has moved to the empty row. -/
theorem isHeightFamily_slideRows (hb : IsHeightFamily H b)
    (hH : Shows ℓ (w ++ slideRows r t ++ w') H)
    (hH' : Shows ℓ (w ++ slideRows r (!t) ++ w') H') {d : ℤ}
    (hd : H' = H + single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) d) :
    IsHeightFamily H' fun x => copyValue (b x) (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
      (((r.step.2 : ℕ) : ℤ) + 1, if t then w.length else (w.length : ℤ) + 2) := by
  cases t with
  | false =>
    have h := hH.eq_slid (H := H') (d := -d) (by rw [hd, Finsupp.single_neg]; abel)
    exact (h ▸ hb).slideBack hH'.canSlide
  | true => exact hH'.eq_slid hd ▸ hb.slide hH.canSlide

/-- At the slide a pigment moves by the direction of the rung, or not at all. -/
theorem sub_slideRows (hb : IsHeightFamily H b) (hH : Shows ℓ (w ++ slideRows r t ++ w') H)
    (x : Fin 2) : b x (((r.step.2 : ℕ) : ℤ) + 1, if t then (w.length : ℤ) else (w.length : ℤ) + 2) -
        b x (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) = 0 ∨
      b x (((r.step.2 : ℕ) : ℤ) + 1, if t then (w.length : ℤ) else (w.length : ℤ) + 2) -
        b x (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) =
          (if t then 1 else -1) * (r.step.1 : ℤ) := by
  cases t with
  | false =>
    obtain ⟨c, hc, -, h⟩ := exists_apply_row_some (w := w ++ [none]) (r := r) (w' := w') hb
      (by simpa [slideRows] using hH)
    have := h x (r.step.2 + 1) (by omega)
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two, if_true] at this
    rcases hc x with e | e <;> rw [e] at this
    · exact Or.inl (by simp only [Bool.false_eq_true, if_false]; linarith)
    · exact Or.inr (by simp only [Bool.false_eq_true, if_false]; linarith)
  | true =>
    obtain ⟨c, hc, -, h⟩ := exists_apply_row_some (w := w) (r := r) (w' := none :: w') hb
      (by simpa [slideRows] using hH)
    have := h x (r.step.2 + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one, if_true] at this
    rcases hc x with e | e <;> rw [e] at this
    · exact Or.inl (by simp only [if_true]; linarith)
    · exact Or.inr (by simp only [if_true]; linarith)

end Families

/-- The weight of a step has a value. -/
theorem stepWeight_mem_specialisable (hφ : φ (X 0) ≠ φ (X 1)) (q : ℤ × ℤ)
    (b a : Fin 2 → ℤ × ℤ →₀ ℤ) : stepWeight q b a ∈ specialisable φ := by
  refine (isSpecialUnit_signedPower (fun i j h => ?_) _ _).1
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hφ | exact absurd h.symm hφ

/-- **A rung that moves to an empty row changes nothing.** -/
theorem exists_localStep_slide (hφ : φ (X 0) ≠ φ (X 1)) (r : Rung m) (t : Bool)
    {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ slideRows r t ++ w') H) (hH' : Shows ℓ (w ++ slideRows r (!t) ++ w') H') :
    ∃ W, HasWeights S W ∧
      IsLocalStep φ w (slideRows r t) (slideRows r (!t)) (fun s => single s 1) W := by
  obtain ⟨hd, W, hW, hW'⟩ : H' = H + single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
        ((if t then 1 else -1) * (r.step.1 : ℤ) * r.label) ∧
      ∃ W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2), HasWeights S W ∧
        ∀ b a, W b a = open Classical in if ∀ x, a.1 x = b.1 x +
            single (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
              (if a.1 x (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) ≠
                b.1 x (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) then
                  (if t then 1 else -1) * (r.step.1 : ℤ) else 0) then
          stepWeight (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) b.1 a.1 else 0 := by
    cases t with
    | false => exact hS.exists_weights hH hH' (Or.inr ⟨by simp [wordAct_cons], by simp⟩)
    | true => exact hS.exists_weights hH hH' (Or.inl ⟨by simp [wordAct_cons], by simp⟩)
  set q : ℤ × ℤ := (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) with hq
  set σ : ℤ := (if t then 1 else -1) * (r.step.1 : ℤ) with hσ
  have hm := r.step.2.2
  refine ⟨W, hW, ⟨fun b a => ?_, fun b a h x i j hij => ?_, fun b => ?_⟩⟩
  · rw [hW']
    split_ifs
    exacts [stepWeight_mem_specialisable hφ q _ _, zero_mem _]
  · rw [hW'] at h
    rw [(ite_ne_right_iff.1 h).1 x, Finsupp.add_apply, Finsupp.single_eq_of_ne, add_zero]
    rintro e
    rw [hq, Prod.mk.injEq] at e
    omega
  let a₀ : HeightFamily H' 2 := ⟨_, isHeightFamily_slideRows b.2 hH hH' hd⟩
  have h₀ : ∀ x, a₀.1 x q = b.1 x (((r.step.2 : ℕ) : ℤ) + 1,
      if t then (w.length : ℤ) else (w.length : ℤ) + 2) := fun x => by
    simp [a₀, copyValue_apply, hq]
  have hne : ∀ x p, p ≠ q → a₀.1 x p = b.1 x p := fun x p hp => by
    rw [show a₀.1 x = copyValue (b.1 x) q _ from rfl, copyValue_apply, if_neg hp]
  have hiff : ∀ a : HeightFamily H' 2,
      (∀ x, a.1 x = b.1 x + single q (if a.1 x q ≠ b.1 x q then σ else 0)) ↔ a = a₀ := by
    refine fun a => ⟨fun h => Subtype.ext (funext fun x => Finsupp.ext fun p => ?_), ?_⟩
    · have hp : ∀ p, p ≠ q → a.1 x p = b.1 x p := fun p hp => by
        rw [h x, Finsupp.add_apply, Finsupp.single_eq_of_ne hp, add_zero]
      by_cases hpq : p = q
      · have := apply_slideRows a.2 hH' x (i := r.step.2 + 1) (by omega)
        push_cast at this
        rw [hpq, h₀, this, hp]
        · cases t <;> rfl
        · cases t <;> simp [hq]
      · rw [hp p hpq, hne x p hpq]
    · rintro rfl x
      refine Finsupp.ext fun p => ?_
      by_cases hpq : p = q
      · subst hpq
        have : a₀.1 x q - b.1 x q = 0 ∨ a₀.1 x q - b.1 x q = σ := by
          rw [h₀]
          exact sub_slideRows b.2 hH x
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
        split_ifs with h
        · rcases this with e | e
          · exact absurd (sub_eq_zero.1 e) h
          · linarith
        · rw [not_not.1 h, add_zero]
      · rw [hne x p hpq, Finsupp.add_apply, Finsupp.single_eq_of_ne hpq, add_zero]
  rw [Finset.sum_eq_single a₀ (fun a _ ha => by
    rw [hW', if_neg (mt (hiff a).1 ha), ← map_zero (algebraMap (MvPolynomial (Fin 2) ℤ) _),
      specialValue_algebraMap, map_zero, zero_mul, Finsupp.single_zero]) (by simp), hW',
    if_pos ((hiff a₀).2 rfl), rowPath_slideRows a₀.2 hH', rowPath_slideRows b.2 hH,
    rowGauge_slideRows _ a₀.2 hH', rowGauge_slideRows _ b.2 hH]
  have hlev : ∀ j, j ≠ (w.length : ℤ) + 1 → levelColouring m a₀.1 j = levelColouring m b.1 j :=
    fun j hj => levelColouring_raise_of_ne (b := b.1) (p := q) hj
  have hgauge : rungGauge (φ (X 0) - φ (X 1)) a₀.1 ((w.length : ℤ) + 2) r =
      rungGauge (φ (X 0) - φ (X 1)) b.1 ((w.length : ℤ) + 2) r := by
    have h₁ := hlev ((w.length : ℤ) + 2) (by omega)
    have h₂ : ∀ x i, a₀.1 x (i, (w.length : ℤ) + 2) = b.1 x (i, (w.length : ℤ) + 2) :=
      fun x i => hne x _ (by simp [hq])
    cases r with
    | single a => simp only [rungGauge, h₁, h₂]
    | double a => rfl
  have hweight : specialValue φ (stepWeight q b.1 a₀.1) = 1 := by
    have hpic := isPicture_slideRows b.2 hH
    rw [hpic.specialValue_eq hφ hne (M' := pairAt r.step.2 (levelColouring m b.1
      (if t then (w.length : ℤ) else (w.length : ℤ) + 2))) fun x => ?_]
    · have h := stepExp_slide (rungMove_slideRows b.2 hH)
        (b.1 1 ((r.step.2 : ℕ), (w.length : ℤ) + 1))
      cases t with
      | false => exact (h.1.expValue_eq _).trans (by simp [expValue])
      | true => exact (h.2.expValue_eq _).trans (by simp [expValue])
    · rw [h₀]
      cases t with
      | false =>
        have := hpic.ring_eq x 3
        simpa [hexNeighbour, PairState.ring, add_assoc] using this
      | true =>
        have := hpic.ring_eq x 0
        simpa [hexNeighbour, PairState.ring, add_assoc] using this
  rw [hlev _ (by omega), hlev _ (by omega), hgauge, hweight, one_mul, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- A rung that moves up changes nothing. -/
theorem exists_localStep_up (hφ : φ (X 0) ≠ φ (X 1)) (r : Rung m)
    {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ [none, some r] ++ w') H) (hH' : Shows ℓ (w ++ [some r, none] ++ w') H') :
    ∃ W, HasWeights S W ∧ IsLocalStep φ w [none, some r] [some r, none] (fun s => single s 1) W :=
  exists_localStep_slide hφ r false hS hH hH'

/-- A rung that moves down changes nothing. -/
theorem exists_localStep_down (hφ : φ (X 0) ≠ φ (X 1)) (r : Rung m)
    {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ [some r, none] ++ w') H) (hH' : Shows ℓ (w ++ [none, some r] ++ w') H') :
    ∃ W, HasWeights S W ∧ IsLocalStep φ w [some r, none] [none, some r] (fun s => single s 1) W :=
  exists_localStep_slide hφ r true hS hH hH'

end FoamCat.Sl2
