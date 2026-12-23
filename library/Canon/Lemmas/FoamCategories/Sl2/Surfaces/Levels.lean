/-
Coloured ladders from families of heights.
-/
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Existence
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepValues

/-!
# Coloured ladders from families of heights

A coloured web that shows a ladder is a family of two heights. Between two rows it gives a colouring
of the uprights: a pigment is on an upright where its height changes. The colourings of a ladder
without its empty rows are a path of colourings. The surfaces of elementary foams and the evaluation
of foams agree up to a factor for each coloured rung.

* `FoamCat.Sl2.levelColouring`: the colouring of the uprights between two rows.
* `FoamCat.Sl2.rowPath`: the path of colourings of a ladder.
* `FoamCat.Sl2.rowGauge`: the product of the factors of the coloured rungs.
* `FoamCat.Sl2.IsLocalStep`: a matrix on families that acts on two rows like an operator on
  colourings.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K]

/-- The colouring of the uprights at the level `j` by a family of heights: a pigment is on the
uprights where its height changes. -/
def levelColouring (m : ℕ) (b : Fin 2 → ℤ × ℤ →₀ ℤ) (j : ℤ) : Colouring m := fun p s =>
  decide (b (finTwoEquiv.symm p) (((s : ℕ) : ℤ) + 1, j) ≠ b (finTwoEquiv.symm p) ((s : ℕ), j))

/-- The colourings of the levels of a ladder whose first row is below the level `j`, one for each
region between its rungs. -/
def rowPath (b : Fin 2 → ℤ × ℤ →₀ ℤ) : Rows m → ℤ → List (Colouring m)
  | [], j => [levelColouring m b j]
  | none :: w, j => rowPath b w (j + 1)
  | some _ :: w, j => levelColouring m b j :: rowPath b w (j + 1)

/-- The factor of a coloured rung above the level `j`. It is `1` unless the other pigment is on the
upright at which the rung ends. -/
def rungGauge (δ : K) (b : Fin 2 → ℤ × ℤ →₀ ℤ) (j : ℤ) : Rung m → K
  | .single a =>
    if levelColouring m b j false a.target = levelColouring m b j true a.target then 1
    else if levelColouring m b j true a.target = true ↔ a.1 = 1 then
      (-1) ^ b 1 (((a.2 : ℕ) : ℤ) + 1, j)
    else δ
  | .double _ => 1

/-- The product of the factors of the coloured rungs of a ladder whose first row is below the level
`j`. -/
def rowGauge (δ : K) (b : Fin 2 → ℤ × ℤ →₀ ℤ) : Rows m → ℤ → K
  | [], _ => 1
  | none :: w, j => rowGauge δ b w (j + 1)
  | some r :: w, j => rungGauge δ b (j + 1) r * rowGauge δ b w (j + 1)

/-- The variables of the two pigments: a dot is the variable of a pigment with the sign changed. -/
def dotVar (φ : MvPolynomial (Fin 2) ℤ →+* K) (p : Bool) : K := -φ (X (finTwoEquiv.symm p))

/-- The matrix `W` on families of two heights acts on the two rows `p` below the rows `w` like the
operator `f` on colourings, and makes them the rows `q`. -/
structure IsLocalStep (φ : MvPolynomial (Fin 2) ℤ →+* K) (w p q : Rows m)
    (f : List (Colouring m) → (List (Colouring m) →₀ K)) {H H' : ℤ × ℤ →₀ ℤ}
    (W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)) : Prop where
  /-- The entries have values. -/
  special : ∀ b a, W b a ∈ specialisable φ
  /-- The heights change only at bricks between the two rows. -/
  eq_off : ∀ b a, W b a ≠ 0 → ∀ x (i j : ℤ), ¬ (0 < i ∧ i < m ∧ j = w.length + 1) →
    a.1 x (i, j) = b.1 x (i, j)
  /-- The matrix is the operator up to the factors of the rungs. -/
  sum_eq : ∀ b : HeightFamily H 2, ∑ a : HeightFamily H' 2, single (rowPath a.1 q w.length)
      (specialValue φ (W b a) * rowGauge (φ (X 0) - φ (X 1)) a.1 q w.length) =
    rowGauge (φ (X 0) - φ (X 1)) b.1 p w.length • f (rowPath b.1 p w.length)

section Families

variable {ℓ : Labels m} {w w' : Rows m} {H : ℤ × ℤ →₀ ℤ} {b : Fin 2 → ℤ × ℤ →₀ ℤ}

/-- The height of a web that shows a ladder rises by the label at every upright. -/
theorem Shows.succ (hH : Shows ℓ w H) {j : ℕ} (hj : j ≤ w.length) :
    ∃ ℓ' : Labels m, wordAct Rung.act (w.drop j).reduceOption (some ℓ) = some ℓ' ∧
      ∀ s : Fin m, H (((s : ℕ) : ℤ) + 1, j) = H ((s : ℕ), j) + (ℓ' s : ℕ) := by
  obtain ⟨ℓ', h, e⟩ := hH j hj
  refine ⟨ℓ', h, fun s => ?_⟩
  have e₁ := e s s.2.le
  have e₂ := e (s + 1) s.2
  have hset : (Finset.univ.filter fun t : Fin m => t.1 < s + 1) =
      insert s (Finset.univ.filter fun t : Fin m => t.1 < s) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)] at e₂
  push_cast at e₂
  rw [e₂, e₁]
  ring

/-- The heights of a family rise by one at the uprights with the pigment, and nowhere else. -/
theorem apply_succ (hb : IsHeightFamily H b) (hH : Shows ℓ w H) {j : ℕ} (hj : j ≤ w.length)
    (x : Fin 2) (s : Fin m) : b x (((s : ℕ) : ℤ) + 1, j) = b x ((s : ℕ), j) +
      if levelColouring m b j (finTwoEquiv x) s then 1 else 0 := by
  obtain ⟨ℓ', -, e⟩ := hH.succ hj
  have h := hb.2 x ((((s : ℕ) : ℤ) + 1, j), 1)
  simp only [jump, leftBrick, rightBrick, add_sub_cancel_right, e s] at h
  have h' : b x ((s : ℕ), j) - b x (((s : ℕ) : ℤ) + 1, j) ≤ 0 ∧
      -1 ≤ b x ((s : ℕ), j) - b x (((s : ℕ) : ℤ) + 1, j) := by
    rcases h with h | h
    · omega
    · rcases Nat.eq_zero_or_pos (ℓ' s : ℕ) with h0 | h0
      · simp [h0] at h
        omega
      · rw [Int.sign_eq_neg_one_of_neg (by omega)] at h
        omega
  simp only [levelColouring, Equiv.symm_apply_apply, decide_eq_true_eq]
  split_ifs <;> omega

/-- The change of the height across a row. -/
theorem Shows.sub_row {o : Option (Rung m)} (hH : Shows ℓ (w ++ o :: w') H) {i : ℕ} (hi : i ≤ m) :
    H (i, w.length) - H (i, (w.length : ℤ) + 1) =
      o.elim 0 fun r => if i = (r.step.2 : ℕ) + 1 then (r.step.1 : ℤ) * r.label else 0 := by
  obtain ⟨ℓ₁, h₁, e₁⟩ := hH w.length (by simp)
  obtain ⟨ℓ₂, h₂, e₂⟩ := hH (w.length + 1) (by simp)
  rw [List.drop_left] at h₁
  rw [show w ++ o :: w' = (w ++ [o]) ++ w' by simp, List.drop_left' (by simp)] at h₂
  have e₂ := e₂ i hi
  push_cast at e₂
  rw [e₁ i hi, e₂]
  cases o with
  | none =>
    rw [List.reduceOption_cons_of_none, h₂] at h₁
    obtain rfl := Option.some_injective _ h₁
    simp
  | some r =>
    rw [List.reduceOption_cons_of_some, wordAct_cons, h₂] at h₁
    have := labelSum_act h₁ i
    unfold labelSum at this
    rw [this]
    simp

/-- Across an empty row the heights of a family do not change. -/
theorem apply_row_none (hb : IsHeightFamily H b) (hH : Shows ℓ (w ++ none :: w') H) (x : Fin 2)
    {i : ℕ} (hi : i ≤ m) : b x (i, w.length) = b x (i, (w.length : ℤ) + 1) := by
  have h := hb.2 x ((i, (w.length : ℤ) + 1), 0)
  have e := hH.sub_row hi
  simp only [jump, leftBrick, rightBrick, add_sub_cancel_right] at h
  rw [Option.elim_none] at e
  rw [show H (i, (w.length : ℤ) + 1) - H (i, w.length) = 0 by omega, Int.sign_zero, or_self] at h
  omega

/-- Across an empty row the colouring does not change. -/
theorem levelColouring_row_none (hb : IsHeightFamily H b) (hH : Shows ℓ (w ++ none :: w') H) :
    levelColouring m b w.length = levelColouring m b ((w.length : ℤ) + 1) := by
  funext p s
  have h₁ := apply_row_none hb hH (finTwoEquiv.symm p) s.2.le
  have h₂ := apply_row_none hb hH (finTwoEquiv.symm p) (i := s + 1) s.2
  push_cast at h₂
  simp only [levelColouring, h₁, h₂]

/-- Across a rung the heights of a family change between its uprights, for as many pigments as its
label says. -/
theorem exists_apply_row_some (hb : IsHeightFamily H b) {r : Rung m}
    (hH : Shows ℓ (w ++ some r :: w') H) : ∃ c : Fin 2 → ℤ, (∀ x, c x = 0 ∨ c x = 1) ∧
      c 0 + c 1 = r.label ∧ ∀ x, ∀ i : ℕ, i ≤ m → b x (i, w.length) =
        b x (i, (w.length : ℤ) + 1) + if i = (r.step.2 : ℕ) + 1 then r.step.1 * c x else 0 := by
  have h := fun x (i : ℕ) => hb.2 x ((i, (w.length : ℤ) + 1), 0)
  have e := fun (i : ℕ) hi => hH.sub_row (i := i) hi
  simp only [jump, leftBrick, rightBrick, add_sub_cancel_right, Option.elim_some] at h e
  have hi₀ : (r.step.2 : ℕ) + 1 ≤ m := by omega
  have hl : 0 < r.label := by cases r <;> simp [Rung.label]
  have e₀ := e _ hi₀
  rw [if_pos rfl] at e₀
  have hsum : ∀ q, b 0 q + b 1 q = H q := fun q => by
    rw [← hb.1, Fin.sum_univ_two, Finsupp.add_apply]
  have h₁ := hsum ((((r.step.2 : ℕ) + 1 : ℕ) : ℤ), (w.length : ℤ))
  have h₂ := hsum ((((r.step.2 : ℕ) + 1 : ℕ) : ℤ), (w.length : ℤ) + 1)
  refine ⟨fun x => r.step.1 * (b x ((((r.step.2 : ℕ) + 1 : ℕ) : ℤ), (w.length : ℤ)) -
    b x ((((r.step.2 : ℕ) + 1 : ℕ) : ℤ), (w.length : ℤ) + 1)), fun x => ?_, ?_, fun x i hi => ?_⟩
  · have h₀ := h x ((r.step.2 : ℕ) + 1)
    rcases Int.units_eq_one_or r.step.1 with hs | hs <;> rw [hs] at e₀ ⊢ <;>
      simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at e₀ ⊢
    · rw [Int.sign_eq_neg_one_of_neg (by omega)] at h₀
      omega
    · rw [Int.sign_eq_one_of_pos (by omega)] at h₀
      omega
  · rcases Int.units_eq_one_or r.step.1 with hs | hs <;> rw [hs] at e₀ ⊢ <;>
      simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at e₀ ⊢ <;> omega
  · have h₀ := h x i
    have e₁ := e i hi
    split_ifs at e₁ ⊢ with hi'
    · subst hi'
      rw [← mul_assoc, Int.units_coe_mul_self, one_mul]
      ring
    · rw [show H (i, (w.length : ℤ) + 1) - H (i, w.length) = 0 by omega, Int.sign_zero,
        or_self] at h₀
      omega

/-- The pigments whose heights change across a rung move along it, the others stay. -/
theorem levelColouring_row_some (hb : IsHeightFamily H b) {r : Rung m}
    (hH : Shows ℓ (w ++ some r :: w') H) {x : Fin 2} {c : ℤ}
    (hc : ∀ i : ℕ, i ≤ m → b x (i, w.length) =
      b x (i, (w.length : ℤ) + 1) + if i = (r.step.2 : ℕ) + 1 then r.step.1 * c else 0) :
    (c = 0 → levelColouring m b w.length (finTwoEquiv x) =
        levelColouring m b ((w.length : ℤ) + 1) (finTwoEquiv x)) ∧
      (c = 1 → Colouring.CanMove r.step (finTwoEquiv x) (levelColouring m b ((w.length : ℤ) + 1)) ∧
        levelColouring m b w.length (finTwoEquiv x) = Colouring.move r.step (finTwoEquiv x)
          (levelColouring m b ((w.length : ℤ) + 1)) (finTwoEquiv x)) := by
  have key : ∀ s : Fin m, (if levelColouring m b w.length (finTwoEquiv x) s then (1 : ℤ) else 0) =
      (if levelColouring m b ((w.length : ℤ) + 1) (finTwoEquiv x) s then 1 else 0) +
        (if s = r.step.target then c else 0) - if s = r.step.source then c else 0 := fun s => by
    have h₁ := apply_succ hb hH (j := w.length) (by simp) x s
    have h₂ := apply_succ hb hH (j := w.length + 1) (by simp) x s
    have h₃ := hc s s.2.le
    have h₄ := hc (s + 1) s.2
    push_cast at h₂ h₄
    rw [h₃, h₄, h₂] at h₁
    rcases Int.units_eq_one_or r.step.1 with h | h <;>
      simp only [Step.source, Step.target, Step.left, Step.right, h, if_true, Fin.ext_iff,
        show (-1 : ℤˣ) ≠ 1 by decide, if_false, Units.val_one, Units.val_neg] at h₁ ⊢ <;>
      split_ifs at h₁ ⊢ <;> omega
  have hne := r.step.source_ne_target
  refine ⟨?_, ?_⟩
  · rintro rfl
    funext s
    have := key s
    simp only [ite_self, add_zero, sub_zero] at this
    split_ifs at this <;> simp_all
  · rintro rfl
    have h₁ := key r.step.source
    have h₂ := key r.step.target
    rw [if_neg hne, if_pos rfl] at h₁
    rw [if_neg hne.symm, if_pos rfl] at h₂
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra h
      rw [if_neg h] at h₁
      split_ifs at h₁ <;> omega
    · by_contra h
      rw [Bool.not_eq_false] at h
      rw [if_pos h] at h₂
      split_ifs at h₂ <;> omega
    · funext s
      have := key s
      simp only [Colouring.move, true_and]
      generalize levelColouring m b w.length (finTwoEquiv x) s = L at this ⊢
      generalize levelColouring m b ((w.length : ℤ) + 1) (finTwoEquiv x) s = R at this ⊢
      by_cases hs : s = r.step.target
      · subst hs
        cases L <;> cases R <;> simp_all
      · by_cases hs' : s = r.step.source
        · subst hs'
          cases L <;> cases R <;> simp_all
        · cases L <;> cases R <;> simp_all

/-- **Coloured rungs.**  Across a rung one or both pigments move along it. -/
theorem rungMove_levelColouring (hb : IsHeightFamily H b) {r : Rung m}
    (hH : Shows ℓ (w ++ some r :: w') H) : Colouring.rungMove r (levelColouring m b w.length)
      (levelColouring m b ((w.length : ℤ) + 1)) := by
  obtain ⟨c, hc, hsum, h⟩ := exists_apply_row_some hb hH
  have h₀ := levelColouring_row_some hb hH (h 0)
  have h₁ := levelColouring_row_some hb hH (h 1)
  generalize levelColouring m b w.length = L at h₀ h₁ ⊢
  generalize levelColouring m b ((w.length : ℤ) + 1) = R at h₀ h₁ ⊢
  have ext : ∀ {L' : Colouring m}, L false = L' false → L true = L' true → L = L' :=
    fun e₀ e₁ => funext fun p => by cases p <;> assumption
  have other : ∀ (a : Step m) (p q : Bool) (R : Colouring m), p ≠ q →
      Colouring.move a p R q = R q := fun a p q R hpq => funext fun s => by
    simp [Colouring.move, hpq.symm]
  cases r with
  | single a =>
    rcases hc 0 with h0 | h0
    · have h1 : c 1 = 1 := by simp only [Rung.label] at hsum; omega
      exact ⟨true, (h₁.2 h1).1, ext ((h₀.1 h0).trans (other _ _ _ _ (by decide)).symm) (h₁.2 h1).2⟩
    · have h1 : c 1 = 0 := by simp only [Rung.label] at hsum; omega
      exact ⟨false, (h₀.2 h0).1, ext (h₀.2 h0).2 ((h₁.1 h1).trans (other _ _ _ _ (by decide)).symm)⟩
  | double a =>
    have h0 : c 0 = 1 := by
      have := hc 0
      have := hc 1
      simp only [Rung.label] at hsum
      omega
    have h1 : c 1 = 1 := by simp only [Rung.label] at hsum; omega
    refine ⟨false, (h₀.2 h0).1, (h₁.2 h1).1, ext ?_ ?_⟩
    · exact (h₀.2 h0).2.trans (other _ _ _ _ (by decide)).symm
    · refine (h₁.2 h1).2.trans (funext fun s => ?_)
      simp [Colouring.move, Rung.step, show finTwoEquiv 1 = true from rfl]

end Families

end FoamCat.Sl2
