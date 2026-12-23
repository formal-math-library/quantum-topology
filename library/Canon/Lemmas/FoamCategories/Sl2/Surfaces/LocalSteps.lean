/-
The surfaces of elementary sl2 foams act on coloured ladders like the foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Move
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Membranes
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Pictures
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovieGauge

/-!
# The surfaces of elementary foams on coloured ladders

* `FoamCat.Sl2.exists_localStep_move`: creation, annihilation, opening and closing of a rung.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {w w' : Rows m} {H H' H'' : ℤ × ℤ →₀ ℤ} {S : FoamBetween (web H) (web H')}
  {S' : FoamBetween (web H') (web H'')}

/-- Two different values keep the two variables apart. -/
theorem injective_of_ne (hφ : φ (X 0) ≠ φ (X 1)) :
    Function.Injective fun i : Fin 2 => φ (X i) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hφ.symm]

open Classical in
/-- A matrix that moves one pigment along a step acts on two rows like an operator if the sum over
the moved pigments does. -/
theorem isLocalStep_of_moved (hφ : φ (X 0) ≠ φ (X 1)) {p q : Rows m}
    {f : List (Colouring m) → (List (Colouring m) →₀ K)} {a : Step m}
    (hH : H' = H + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.1 : ℤ))
    {W : Matrix (HeightFamily H 2) (HeightFamily H' 2) (RatFunInt 2)}
    (hW : ∀ b c, W b c = if ∀ x, c.1 x = b.1 x +
            single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
              (if c.1 x (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) ≠
                b.1 x (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) then (a.1 : ℤ) else 0) then
          stepWeight (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) b.1 c.1 else 0)
    (h : ∀ b : HeightFamily H 2, (∑ r : Bool,
      if IsHeightFamily H' (moved b.1 a ((w.length : ℤ) + 1) r) then
        single (rowPath (moved b.1 a ((w.length : ℤ) + 1) r) q w.length)
          (specialValue φ (stepWeight (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) b.1
            (moved b.1 a ((w.length : ℤ) + 1) r)) *
              rowGauge (φ (X 0) - φ (X 1)) (moved b.1 a ((w.length : ℤ) + 1) r) q w.length)
      else 0) = rowGauge (φ (X 0) - φ (X 1)) b.1 p w.length • f (rowPath b.1 p w.length)) :
    IsLocalStep φ w p q f W := by
  have hε : (a.1 : ℤ) = 1 ∨ (a.1 : ℤ) = -1 := by
    rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]
  subst hH
  refine ⟨fun b c => ?_, fun b c hbc x i j hij => ?_, fun b => ?_⟩
  · rw [hW]
    split_ifs
    exacts [(isSpecialUnit_signedPower (injective_of_ne hφ) _ _).1, zero_mem _]
  · rw [hW] at hbc
    rw [(ite_ne_right_iff.1 hbc).1 x, Finsupp.add_apply, Finsupp.single_eq_of_ne, add_zero]
    rintro ⟨⟩
    exact hij ⟨by omega, by omega, rfl⟩
  · rw [← h b, ← finTwoEquiv.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) ((sum_raise_single b.2 hε fun c =>
      single (rowPath c q w.length) (specialValue φ (stepWeight (((a.2 : ℕ) : ℤ) + 1,
        (w.length : ℤ) + 1) b.1 c) * rowGauge (φ (X 0) - φ (X 1)) c q w.length)).trans ?_)
    · rw [hW]
      split_ifs
      · rfl
      · rw [show specialValue φ (0 : RatFunInt 2) = 0 by simpa using specialValue_algebraMap φ 0,
          zero_mul, Finsupp.single_zero]
    · simp only [moved, Equiv.symm_apply_apply]

/-- The difference of the variables across a step. -/
theorem across_dotVar (a : Step m) (t : Bool) : Colouring.across (dotVar φ) a t (!t) =
    expValue (φ (X 0) - φ (X 1)) (acrossExp a.dir t) := by
  rcases Int.units_eq_one_or a.1 with h | h <;> cases t <;>
    simp [Colouring.across, dotVar, expValue, acrossExp, Step.dir, h, finTwoEquiv,
      show (-1 : ℤˣ) ≠ 1 by decide] <;> ring

/-- The inverse of the difference of the variables across a step. -/
theorem inv_across_dotVar (a : Step m) (t : Bool) : (Colouring.across (dotVar φ) a t (!t))⁻¹ =
    expValue (φ (X 0) - φ (X 1)) ((acrossExp a.dir t).1, -1) := by
  have h : ((-1 : K) ^ (acrossExp a.dir t).1)⁻¹ = (-1) ^ (acrossExp a.dir t).1 := by
    rw [← inv_zpow, inv_neg, inv_one]
  rw [across_dotVar, expValue, expValue, mul_inv, h, ← zpow_neg]
  rfl

/-- The sign of a step is that of its direction. -/
theorem dirSign_dir (a : Step m) : dirSign a.dir = a.1 := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [dirSign, Step.dir, h, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The opposite step has the opposite direction. -/
theorem dir_reverse (a : Step m) : a.reverse.dir = !a.dir := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Step.reverse, Step.dir, h, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The sign of the opposite direction. -/
theorem dirSign_not (d : Bool) : dirSign (!d) = -dirSign d := by cases d <;> rfl

/-- The pigment on the source of a step. -/
theorem ite_source (a : Step m) (R : Colouring m) (p : Bool) : (if a.dir then
    ((pairAt a.2 R).pigment p).2 else ((pairAt a.2 R).pigment p).1) = R p a.source := by
  rw [pigment_pairAt]
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Step.dir, Step.source, Step.left, Step.right, h, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The pigment on the target of a step. -/
theorem ite_target (a : Step m) (R : Colouring m) (p : Bool) : (if a.dir then
    ((pairAt a.2 R).pigment p).1 else ((pairAt a.2 R).pigment p).2) = R p a.target := by
  rw [pigment_pairAt]
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Step.dir, Step.target, Step.left, Step.right, h, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The parity of a height as an element of `Fin 2`. -/
theorem exists_fin_two (z : ℤ) : ∃ r : Fin 2, z % 2 = (r : ℕ) := by
  rcases Int.emod_two_eq_zero_or_one z with h | h
  exacts [⟨0, h⟩, ⟨1, h⟩]

section Picture

variable {b : Fin 2 → ℤ × ℤ →₀ ℤ} {a : Step m} {j : ℤ} {c : Fin 2 → ℤ} {U M D : PairState}
  {q : Bool}

/-- The height of the brick after a pigment is moved. -/
theorem IsPicture.moved_eq (h : IsPicture b (((a.2 : ℕ) : ℤ) + 1, j) c U M D)
    (hq : M.pigment q = PairState.only (!a.dir)) (x : Fin 2) :
    moved b a j q x (((a.2 : ℕ) : ℤ) + 1, j) =
      ((M.put q a.dir).pigment (finTwoEquiv x)).1.toNat + c x := by
  rw [moved, raise_apply_self, h.mid_eq, Pi.single_apply]
  simp only [Equiv.eq_symm_apply]
  generalize finTwoEquiv x = p
  rw [PairState.pigment_put]
  split_ifs with hpq
  · subst hpq
    rw [hq, ← dirSign_dir]
    cases a.dir <;> simp [PairState.only, dirSign]
    ring
  · ring

/-- The value of the weight of the membrane that moves a pigment. -/
theorem IsPicture.specialValue_moved (hφ : φ (X 0) ≠ φ (X 1))
    (h : IsPicture b (((a.2 : ℕ) : ℤ) + 1, j) c U M D)
    (hq : M.pigment q = PairState.only (!a.dir)) :
    specialValue φ (stepWeight (((a.2 : ℕ) : ℤ) + 1, j) b (moved b a j q)) =
      expValue (φ (X 0) - φ (X 1)) (PairState.stepExp (c 1 % 2) U M (M.put q a.dir) D) :=
  h.specialValue_eq hφ (fun _ _ hr => raise_apply_of_ne _ _ _ hr) (h.moved_eq hq)

/-- The labels after a change between two uprights are not negative. -/
theorem IsPicture.isLabelled {n : Fin (m - 1)} {ε : ℤ}
    (h : IsPicture b (((n : ℕ) : ℤ) + 1, j) c U M D) (hb : IsHeightFamily H b)
    (hH : H' = H + single (((n : ℕ) : ℤ) + 1, j) ε)
    (hs : ∀ s : Fin m, H' ((s : ℕ), j) ≤ H' (((s : ℕ) : ℤ) + 1, j)) : PairState.IsLabelled ε M := by
  have hsum : ∀ r, H r = b 0 r + b 1 r := fun r => by
    rw [← hb.1, Fin.sum_univ_two, Finsupp.add_apply]
  have h₁ := hs (Step.left (1, n))
  have h₂ := hs (Step.right (1, n))
  have hl : ∀ x, b x (((n : ℕ) : ℤ), j) = c x := fun x => by
    simpa [hexNeighbour, PairState.ring] using h.ring_eq x 5
  have r₀ : b 0 (((n : ℕ) : ℤ) + 1 + 1, j) = M.1.1.toNat + M.1.2.toNat + c 0 := h.ring_eq 0 2
  have r₁ : b 1 (((n : ℕ) : ℤ) + 1 + 1, j) = M.2.1.toNat + M.2.2.toNat + c 1 := h.ring_eq 1 2
  have m₀ : b 0 (((n : ℕ) : ℤ) + 1, j) = M.1.1.toNat + c 0 := h.mid_eq 0
  have m₁ : b 1 (((n : ℕ) : ℤ) + 1, j) = M.2.1.toNat + c 1 := h.mid_eq 1
  simp only [Step.left, Step.right, Nat.cast_add, Nat.cast_one, hH, Finsupp.add_apply, hsum, hl,
    r₀, r₁, m₀, m₁, Finsupp.single_apply, Prod.mk.injEq, and_true] at h₁ h₂
  rw [if_neg (by omega), if_pos trivial] at h₁
  rw [if_pos trivial, if_neg (by omega)] at h₂
  constructor <;> linarith

/-- The factor of a rung above the level of a moved pigment. -/
theorem IsPicture.rungGauge_moved {δ : K} (h : IsPicture b (((a.2 : ℕ) : ℤ) + 1, j) c U M D)
    (hq : M.pigment q = PairState.only (!a.dir)) {r : Step m} (hr : r.2 = a.2)
    (hl : pairAt a.2 (levelColouring m (moved b a j q) j) = M.put q a.dir) :
    rungGauge δ (moved b a j q) j (.single r) =
      expValue δ (PairState.gaugeExp (c 1 % 2) r.dir (M.put q a.dir)) := by
  rw [← hl, ← hr]
  refine rungGauge_single ?_
  rw [hr, hl]
  exact h.moved_eq hq 1

/-- The factor of a rung above the level below. -/
theorem IsPicture.rungGauge_below {δ : K} (h : IsPicture b (((a.2 : ℕ) : ℤ) + 1, j) c U M D)
    {b' : Fin 2 → ℤ × ℤ →₀ ℤ} (hb' : ∀ x i, b' x (i, j + 1) = b x (i, j + 1)) {r : Step m}
    (hr : r.2 = a.2) (hl : pairAt a.2 (levelColouring m b' (j + 1)) = D) :
    rungGauge δ b' (j + 1) (.single r) = expValue δ (PairState.gaugeExp (c 1 % 2) r.dir D) := by
  rw [← hl, ← hr]
  refine rungGauge_single ?_
  rw [hr, hl, hb']
  exact h.ring_eq 1 3

end Picture

/-- The value of vanishing exponents. -/
theorem expValue_zero (δ : K) : expValue δ 0 = 1 := by simp [expValue]

/-- The creation of a rung and the opposite one. -/
theorem exists_localStep_create (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m) (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ [none, none] ++ w') H)
    (hH' : Shows ℓ (w ++ [some (.single a), some (.single a.reverse)] ++ w') H') :
    ∃ W, HasWeights S W ∧ IsLocalStep φ w [none, none] [some (.single a), some (.single a.reverse)]
      (Colouring.pieceValue (dotVar φ) (.create a)) W := by
  obtain ⟨hd, W, hW, hW'⟩ := hS.exists_weights hH hH' (r := .single a.reverse)
    (σ := a.reverse.1) (Or.inl ⟨rfl, rfl⟩)
  refine ⟨W, hW, isLocalStep_of_moved hφ (a := a.reverse)
    (by simpa [Rung.label, Rung.step] using hd) hW' fun b => ?_⟩
  have e₂ : (w.length : ℤ) + 1 + 1 = w.length + 2 := by ring
  have hp := hH.isPicture (n := a.2) b.2 (by simp) (by simp)
  have hU : levelColouring m b.1 w.length = levelColouring m b.1 ((w.length : ℤ) + 1) :=
    levelColouring_row_none b.2 (w := w) (w' := none :: w') (by simpa using hH)
  have hM : levelColouring m b.1 ((w.length : ℤ) + 1) =
      levelColouring m b.1 ((w.length : ℤ) + 2) := by
    have := levelColouring_row_none b.2 (w := w ++ [none]) (w' := w') (by simpa using hH)
    simpa [e₂] using this
  rw [hU, hM] at hp
  simp only [rowPath, rowGauge, Colouring.pieceValue, one_smul, e₂, mul_one]
  have hd' : H' = H + single (((a.reverse.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
      (a.reverse.1 : ℤ) := by
    simpa [Rung.label, Rung.step] using hd
  change H' = H + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.reverse.1 : ℤ) at hd'
  have hlab := hp.isLabelled b.2 hd' fun s => by
    obtain ⟨ℓ', -, e⟩ := hH'.succ (j := w.length + 1) (by simp)
    have := e s
    push_cast at this
    omega
  have hs : IsColoured b.1 _ _ := isColoured_levelColouring b.2 hH (j := w.length + 1) (by simp)
  push_cast at hs
  rw [hM] at hs
  generalize hR : levelColouring m b.1 ((w.length : ℤ) + 2) = R at *
  refine Finset.sum_congr rfl fun q _ => ?_
  have hfit : IsHeightFamily H' (moved b.1 a.reverse ((w.length : ℤ) + 1) q) ↔
      Colouring.CanMove a.reverse q R := by
    rw [hd', canMove_iff, dir_reverse, Bool.not_not]
    refine (hp.fits_iff b.2 q _).trans ?_
    rw [← dirSign_dir, dir_reverse, dirSign_not] at hlab ⊢
    exact PairState.fits_create _ _ _ hlab
  by_cases hq : Colouring.CanMove a.reverse q R
  · rw [if_pos (hfit.2 hq), if_pos hq]
    have hq' := canMove_iff.1 hq
    have l₀ : levelColouring m (moved b.1 a.reverse ((w.length : ℤ) + 1) q) w.length = R := by
      rw [moved, levelColouring_raise_of_ne (by simp), hU, hM]
    have l₁ : levelColouring m (moved b.1 a.reverse ((w.length : ℤ) + 1) q) ((w.length : ℤ) + 1) =
        Colouring.move a.reverse q R := (hs.moved hq).levelColouring_eq
    have l₂ : levelColouring m (moved b.1 a.reverse ((w.length : ℤ) + 1) q) ((w.length : ℤ) + 2) =
        R := by
      rw [moved, levelColouring_raise_of_ne (by simp), hR]
    rw [l₀, l₁, l₂]
    congr 1
    have g₁ := hp.rungGauge_moved (a := a.reverse) (δ := φ (X 0) - φ (X 1)) hq' (r := a) rfl
      (by rw [l₁]; exact pairAt_move a.reverse q R)
    have g₂ := hp.rungGauge_below (a := a.reverse) (δ := φ (X 0) - φ (X 1))
      (b' := moved b.1 a.reverse ((w.length : ℤ) + 1) q)
      (fun x i => raise_apply_of_ne _ _ _ (by simp))
      (r := a.reverse) rfl (by rw [e₂, l₂]; rfl)
    rw [e₂] at g₂
    obtain ⟨r, hr⟩ := exists_fin_two (b.1 1 ((a.2 : ℕ), (w.length : ℤ) + 1))
    have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
    rw [hp.specialValue_moved (a := a.reverse) hφ hq', g₁, g₂, hr, ← expValue_add hδ,
      ← expValue_add hδ, dir_reverse, ← add_assoc]
    rw [dir_reverse, Bool.not_not] at hq'
    refine ((PairState.stepExp_create r a.dir q (pairAt a.2 R) hq').expValue_eq _).trans ?_
    rw [ite_source, across_dotVar]
    split_ifs
    exacts [rfl, expValue_zero _]
  · rw [if_neg (mt hfit.1 hq), if_neg hq]

/-- Two colourings that agree away from two uprights are equal if they agree there. -/
theorem pairAt_eq_iff {a : Step m} {R R' : Colouring m}
    (h : ∀ p s, s ≠ a.source → s ≠ a.target → R p s = R' p s) :
    pairAt a.2 R = pairAt a.2 R' ↔ R = R' := by
  refine ⟨fun e => funext fun p => funext fun s => ?_, congrArg _⟩
  have hp : (pairAt a.2 R).pigment p = (pairAt a.2 R').pigment p := by rw [e]
  rw [pigment_pairAt, pigment_pairAt, Prod.mk.injEq] at hp
  by_cases h₁ : s = a.source
  · subst h₁
    rcases Int.units_eq_one_or a.1 with h | h <;>
      simpa [Step.source, Step.left, Step.right, h, show (-1 : ℤˣ) ≠ 1 by decide] using
        by first | exact hp.1 | exact hp.2
  · by_cases h₂ : s = a.target
    · subst h₂
      rcases Int.units_eq_one_or a.1 with h | h <;>
        simpa [Step.target, Step.left, Step.right, h, show (-1 : ℤˣ) ≠ 1 by decide] using
          by first | exact hp.1 | exact hp.2
    · exact h p s h₁ h₂

/-- A pigment that moves back is then on the source alone. -/
theorem pairAt_move_reverse (a : Step m) (q : Bool) (R : Colouring m) :
    pairAt a.2 (Colouring.move a.reverse q R) = (pairAt a.2 R).put q (!a.dir) := by
  rw [← dir_reverse]
  exact pairAt_move a.reverse q R

/-- The annihilation of a rung and the opposite one. -/
theorem exists_localStep_annihilate (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m) (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ [some (.single a), some (.single a.reverse)] ++ w') H)
    (hH' : Shows ℓ (w ++ [none, none] ++ w') H') :
    ∃ W, HasWeights S W ∧ IsLocalStep φ w [some (.single a), some (.single a.reverse)] [none, none]
      (Colouring.pieceValue (dotVar φ) (.annihilate a)) W := by
  obtain ⟨hd, W, hW, hW'⟩ := hS.exists_weights hH hH' (r := .single a.reverse)
    (σ := -a.reverse.1) (Or.inr ⟨rfl, rfl⟩)
  have hσ : -((a.reverse.1 : ℤˣ) : ℤ) = a.1 := by simp [Step.reverse]
  rw [hσ] at hd
  simp only [hσ] at hW'
  have hd' : H' = H + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.1 : ℤ) :=
    hd.trans (by simp [Rung.label, Rung.step, Step.reverse])
  refine ⟨W, hW, isLocalStep_of_moved hφ (a := a) hd' hW' fun b => ?_⟩
  have e₂ : (w.length : ℤ) + 1 + 1 = w.length + 2 := by ring
  have hp := hH.isPicture (n := a.2) b.2 (by rintro r ⟨⟩; rfl) (by rintro r ⟨⟩; rfl)
  obtain ⟨p', hp', hU⟩ := rungMove_levelColouring b.2 (w := w)
    (w' := some (.single a.reverse) :: w') (r := .single a) (by simpa using hH)
  obtain ⟨p, hq, hM⟩ : Colouring.rungMove (.single a.reverse)
      (levelColouring m b.1 ((w.length : ℤ) + 1)) (levelColouring m b.1 ((w.length : ℤ) + 2)) := by
    have := rungMove_levelColouring b.2 (w := w ++ [some (.single a)]) (w' := w')
      (r := .single a.reverse) (by simpa using hH)
    simpa [e₂] using this
  simp only [rowPath, rowGauge, Colouring.pieceValue, e₂, mul_one, Finset.smul_sum]
  have l₂ : ∀ q, levelColouring m (moved b.1 a ((w.length : ℤ) + 1) q) ((w.length : ℤ) + 2) =
      levelColouring m b.1 ((w.length : ℤ) + 2) := fun q => levelColouring_raise_of_ne (by simp)
  have g₁ : rungGauge (φ (X 0) - φ (X 1)) b.1 ((w.length : ℤ) + 1) (.single a) = _ :=
    rungGauge_single (hp.mid_eq 1)
  have g₂ : rungGauge (φ (X 0) - φ (X 1)) b.1 ((w.length : ℤ) + 2) (.single a.reverse) = _ :=
    rungGauge_single (by rw [← e₂]; exact hp.ring_eq 1 3)
  generalize levelColouring m b.1 w.length = U at *
  generalize levelColouring m b.1 ((w.length : ℤ) + 1) = M at *
  generalize levelColouring m b.1 ((w.length : ℤ) + 2) = D at *
  have eM : pairAt a.2 M = (pairAt a.2 D).put p (!a.dir) := by rw [hM, pairAt_move_reverse]
  have eU : pairAt a.2 U = ((pairAt a.2 D).put p (!a.dir)).put p' a.dir := by
    rw [hU, pairAt_move, eM]
  have hD : (pairAt a.2 D).pigment p = PairState.only a.dir := by
    have := canMove_iff.1 hq
    rwa [dir_reverse, Bool.not_not] at this
  refine Finset.sum_congr rfl fun q _ => ?_
  have hfit : IsHeightFamily H' (moved b.1 a ((w.length : ℤ) + 1) q) ↔
      U = D ∧ M = Colouring.move a.reverse q D := by
    rw [hd']
    refine (hp.fits_iff b.2 q _).trans ?_
    have h₂ := canMove_iff.1 hp'
    rw [eM] at h₂
    have hoff : ∀ q p s, s ≠ a.source → s ≠ a.target →
        Colouring.move a.reverse q D p s = D p s := fun q p s h h' =>
      Colouring.move_of_site (by rwa [a.source_reverse]) (by rwa [a.target_reverse])
    rw [eU, eM, ← dirSign_dir, PairState.fits_annihilate _ _ _ _ _ hD h₂, ← eU, ← eM,
      ← pairAt_move_reverse, pairAt_eq_iff fun p s h h' => ?_, pairAt_eq_iff fun p s h h' => ?_]
    · rw [hM, hoff _ _ _ h h', hoff _ _ _ h h']
    · rw [hU, Colouring.move_of_site h h', hM, hoff _ _ _ h h']
  by_cases hUM : U = D ∧ M = Colouring.move a.reverse q D
  · rw [if_pos (hfit.2 hUM), if_pos hUM, l₂, Finsupp.smul_single]
    congr 1
    obtain rfl : p = q := PairState.eq_of_put_eq (pairAt a.2 D) p q a.dir hD (by
      rw [← pairAt_move_reverse, ← pairAt_move_reverse, ← hM, ← hUM.2])
    have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
    obtain ⟨r, hr⟩ := exists_fin_two (b.1 1 ((a.2 : ℕ), (w.length : ℤ) + 1))
    rw [hp.specialValue_moved hφ (by rw [eM, PairState.pigment_put, if_pos rfl]), g₁, g₂, hr, hUM.1,
      eM, PairState.put_put _ _ _ hD, dir_reverse]
    refine ((PairState.stepExp_annihilate r a.dir p (pairAt a.2 D) hD).expValue_eq _).trans ?_
    rw [ite_target, expValue_add hδ, expValue_add hδ, smul_eq_mul]
    congr 1
    split_ifs
    · rw [← inv_across_dotVar, Bool.not_not]
    · exact expValue_zero _
  · rw [if_neg (mt hfit.1 hUM), if_neg hUM, smul_zero]

/-- A rung labelled `2` has the factor `1`. -/
theorem rungGauge_double (δ : K) (b : Fin 2 → ℤ × ℤ →₀ ℤ) (j : ℤ) (a : Step m) :
    rungGauge δ b j (.double a) = 1 := rfl

/-- The opening of a rung labelled `2`. -/
theorem exists_localStep_split (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m) (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ [some (.double a), none] ++ w') H)
    (hH' : Shows ℓ (w ++ [some (.single a), some (.single a)] ++ w') H') :
    ∃ W, HasWeights S W ∧ IsLocalStep φ w [some (.double a), none]
      [some (.single a), some (.single a)] (Colouring.pieceValue (dotVar φ) (.split a)) W := by
  obtain ⟨hd, W, hW, hW'⟩ := hS.exists_weights hH hH' (r := .single a) (σ := a.1)
    (Or.inl ⟨rfl, rfl⟩)
  have hd' : H' = H + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.1 : ℤ) :=
    hd.trans (by simp [Rung.label, Rung.step])
  refine ⟨W, hW, isLocalStep_of_moved hφ (a := a) hd' hW' fun b => ?_⟩
  have e₂ : (w.length : ℤ) + 1 + 1 = w.length + 2 := by ring
  have hp := hH.isPicture (n := a.2) b.2 (by rintro r ⟨⟩; rfl) (by simp)
  obtain ⟨p, hp₁, hp₂, hU⟩ := rungMove_levelColouring b.2 (w := w) (w' := none :: w')
    (r := .double a) (by simpa using hH)
  have hM : levelColouring m b.1 ((w.length : ℤ) + 1) =
      levelColouring m b.1 ((w.length : ℤ) + 2) := by
    have := levelColouring_row_none b.2 (w := w ++ [some (.double a)]) (w' := w')
      (by simpa using hH)
    simpa [e₂] using this
  have hs : IsColoured b.1 _ _ := isColoured_levelColouring b.2 hH (j := w.length + 1) (by simp)
  push_cast at hs
  rw [hM] at hp hp₁ hp₂ hU
  have l₀ : ∀ q, levelColouring m (moved b.1 a ((w.length : ℤ) + 1) q) w.length =
      levelColouring m b.1 w.length := fun q => levelColouring_raise_of_ne (by simp)
  have l₂ : ∀ q, levelColouring m (moved b.1 a ((w.length : ℤ) + 1) q) ((w.length : ℤ) + 2) =
      levelColouring m b.1 ((w.length : ℤ) + 2) := fun q => levelColouring_raise_of_ne (by simp)
  have l₁ : ∀ q, Colouring.CanMove a q (levelColouring m b.1 ((w.length : ℤ) + 2)) →
      levelColouring m (moved b.1 a ((w.length : ℤ) + 1) q) ((w.length : ℤ) + 1) =
        Colouring.move a q (levelColouring m b.1 ((w.length : ℤ) + 2)) := fun q hq => by
    rw [← hM] at hq ⊢
    exact (hs.moved hq).levelColouring_eq
  simp only [rowPath, rowGauge, e₂, mul_one, l₀, l₂]
  generalize levelColouring m b.1 w.length = U at *
  generalize levelColouring m b.1 ((w.length : ℤ) + 2) = D at *
  have hD : ∀ q, (pairAt a.2 D).pigment q = PairState.only (!a.dir) := fun q => by
    rcases Bool.eq_or_eq_not q p with rfl | rfl
    exacts [canMove_iff.1 hp₁, canMove_iff.1 hp₂]
  have eD : pairAt a.2 D = (PairState.only (!a.dir), PairState.only (!a.dir)) :=
    Prod.ext (hD false) (hD true)
  have eU : pairAt a.2 U = (PairState.only a.dir, PairState.only a.dir) := by
    rw [hU, pairAt_move, pairAt_move]
    cases p <;> rfl
  simp only [rungGauge_double, Colouring.pieceValue, one_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [if_pos (by
    rw [hd']
    refine (hp.fits_iff b.2 q _).2 ?_
    rw [eU, eD, ← dirSign_dir]
    exact (PairState.stepExp_split 0 a.dir q).1), l₁ q (canMove_iff.2 (hD q))]
  congr 1
  have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
  obtain ⟨r, hr⟩ := exists_fin_two (b.1 1 ((a.2 : ℕ), (w.length : ℤ) + 1))
  have g₁ := hp.rungGauge_moved (δ := φ (X 0) - φ (X 1)) (hD q) (r := a) rfl
    (by rw [l₁ q (canMove_iff.2 (hD q)), pairAt_move])
  have g₂ := hp.rungGauge_below (a := a) (δ := φ (X 0) - φ (X 1))
    (b' := moved b.1 a ((w.length : ℤ) + 1) q) (fun x i => raise_apply_of_ne _ _ _ (by simp))
    (r := a) rfl (by rw [e₂, l₂])
  rw [e₂] at g₂
  rw [hp.specialValue_moved hφ (hD q), g₁, g₂, hr, ← expValue_add hδ, ← expValue_add hδ,
    ← add_assoc, eU, eD]
  exact ((PairState.stepExp_split r a.dir q).2.expValue_eq _).trans (expValue_zero _)

/-- The closing of a rung labelled `2`, which is minus its surface. -/
theorem exists_localStep_merge (hφ : φ (X 0) ≠ φ (X 1)) (a : Step m) (hS : IsMembrane S)
    (hH : Shows ℓ (w ++ [some (.single a), some (.single a)] ++ w') H)
    (hH' : Shows ℓ (w ++ [some (.double a), none] ++ w') H') :
    ∃ W, HasWeights S W ∧ IsLocalStep φ w [some (.single a), some (.single a)]
      [some (.double a), none] (fun s => -Colouring.pieceValue (dotVar φ) (.merge a) s) W := by
  obtain ⟨hd, W, hW, hW'⟩ := hS.exists_weights hH hH' (r := .single a) (σ := -a.1)
    (Or.inr ⟨rfl, rfl⟩)
  have hσ : -(a.1 : ℤ) = a.reverse.1 := by simp [Step.reverse]
  rw [hσ] at hd
  simp only [hσ] at hW'
  have hd' : H' = H + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.reverse.1 : ℤ) :=
    hd.trans (by simp [Rung.label, Rung.step])
  refine ⟨W, hW, isLocalStep_of_moved hφ (a := a.reverse) hd' hW' fun b => ?_⟩
  have e₂ : (w.length : ℤ) + 1 + 1 = w.length + 2 := by ring
  have hp := hH.isPicture (n := a.2) b.2 (by rintro r ⟨⟩; rfl) (by rintro r ⟨⟩; rfl)
  obtain ⟨p', hp', hU⟩ := rungMove_levelColouring b.2 (w := w) (w' := some (.single a) :: w')
    (r := .single a) (by simpa using hH)
  obtain ⟨p, hq, hM⟩ : Colouring.rungMove (.single a)
      (levelColouring m b.1 ((w.length : ℤ) + 1)) (levelColouring m b.1 ((w.length : ℤ) + 2)) := by
    have := rungMove_levelColouring b.2 (w := w ++ [some (.single a)]) (w' := w')
      (r := .single a) (by simpa using hH)
    simpa [e₂] using this
  have l₀ : ∀ q, levelColouring m (moved b.1 a.reverse ((w.length : ℤ) + 1) q) w.length =
      levelColouring m b.1 w.length := fun q => levelColouring_raise_of_ne (by simp)
  have l₂ : ∀ q, levelColouring m (moved b.1 a.reverse ((w.length : ℤ) + 1) q)
      ((w.length : ℤ) + 2) = levelColouring m b.1 ((w.length : ℤ) + 2) :=
    fun q => levelColouring_raise_of_ne (by simp)
  have g₁ : rungGauge (φ (X 0) - φ (X 1)) b.1 ((w.length : ℤ) + 1) (.single a) = _ :=
    rungGauge_single (hp.mid_eq 1)
  have g₂ : rungGauge (φ (X 0) - φ (X 1)) b.1 ((w.length : ℤ) + 2) (.single a) = _ :=
    rungGauge_single (by rw [← e₂]; exact hp.ring_eq 1 3)
  simp only [rowPath, rowGauge, rungGauge_double, Colouring.pieceValue, e₂, mul_one, l₀, l₂,
    ← Finset.sum_neg_distrib, Finset.smul_sum]
  generalize levelColouring m b.1 w.length = U at *
  generalize levelColouring m b.1 ((w.length : ℤ) + 1) = M at *
  generalize levelColouring m b.1 ((w.length : ℤ) + 2) = D at *
  have eM : pairAt a.2 M = (pairAt a.2 D).put p a.dir := by rw [hM, pairAt_move]
  have h₁ := canMove_iff.1 hq
  have h₂ := canMove_iff.1 hp'
  obtain rfl : p' = !p := by
    rcases Bool.eq_or_eq_not p' p with rfl | h
    · rw [eM, PairState.pigment_put, if_pos rfl] at h₂
      exact absurd h₂ (PairState.only_ne _)
    · exact h
  have hD : ∀ q, (pairAt a.2 D).pigment q = PairState.only (!a.dir) := fun q => by
    rcases Bool.eq_or_eq_not q p with rfl | rfl
    · exact h₁
    · rw [eM, PairState.pigment_put, if_neg (by simp)] at h₂
      exact h₂
  have eD : pairAt a.2 D = (PairState.only (!a.dir), PairState.only (!a.dir)) :=
    Prod.ext (hD false) (hD true)
  have eU : pairAt a.2 U = (PairState.only a.dir, PairState.only a.dir) := by
    rw [hU, pairAt_move, eM]
    cases p <;> exact Prod.ext rfl rfl
  refine Finset.sum_congr rfl fun q _ => ?_
  have hfit : IsHeightFamily H' (moved b.1 a.reverse ((w.length : ℤ) + 1) q) ↔ p = q := by
    rw [hd']
    refine (hp.fits_iff b.2 q _).trans ?_
    rw [← dirSign_dir, dir_reverse, dirSign_not, eU, eM, eD]
    exact (PairState.stepExp_merge 0 a.dir p q).1
  have hMq : M = Colouring.move a q D ↔ p = q :=
    ⟨fun h => PairState.eq_of_put_eq (pairAt a.2 D) p q (!a.dir) h₁ (by
      rw [Bool.not_not, ← eM, h, pairAt_move]), fun h => h ▸ hM⟩
  by_cases hpq : p = q
  · rw [if_pos (hfit.2 hpq), if_pos (hMq.2 hpq), ← Finsupp.single_neg, neg_neg,
      Finsupp.smul_single]
    congr 1
    subst hpq
    have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
    obtain ⟨r, hr⟩ := exists_fin_two (b.1 1 ((a.2 : ℕ), (w.length : ℤ) + 1))
    rw [hp.specialValue_moved (a := a.reverse) hφ
      (by rw [dir_reverse, Bool.not_not]; exact eM ▸ (by rw [PairState.pigment_put, if_pos rfl])),
      g₁, g₂, hr, dir_reverse, eM]
    have hput := PairState.put_put (pairAt a.2 D) p (!a.dir) h₁
    rw [Bool.not_not] at hput
    rw [hput, eU, eD]
    refine ((PairState.stepExp_merge r a.dir p p).2.expValue_eq _).trans ?_
    rw [expValue_add hδ, expValue_add hδ, ← inv_across_dotVar, smul_eq_mul]
  · rw [if_neg (mt hfit.1 hpq), if_neg (mt hMq.1 hpq), neg_zero, smul_zero]

/-- **Elementary foams on two rows.**  The membrane of a creation, an annihilation or the opening or
closing of a rung acts on coloured ladders like the foam, up to its sign. -/
theorem exists_localStep_move (hφ : φ (X 0) ≠ φ (X 1)) {lo hi : List (Rung m)} {P : Piece m lo hi}
    {p q : Rows m}
    (hP : IsTwoRow P p q) (hS : IsMembrane S) (hH : Shows ℓ (w ++ p ++ w') H)
    (hH' : Shows ℓ (w ++ q ++ w') H') :
    ∃ W, HasWeights S W ∧ IsLocalStep φ w p q
      (fun s => P.surfaceSign • Colouring.pieceValue (dotVar φ) P s) W := by
  cases hP with
  | create a => simpa [Piece.surfaceSign] using exists_localStep_create hφ a hS hH hH'
  | annihilate a => simpa [Piece.surfaceSign] using exists_localStep_annihilate hφ a hS hH hH'
  | split a => simpa [Piece.surfaceSign] using exists_localStep_split hφ a hS hH hH'
  | merge a => simpa [Piece.surfaceSign] using exists_localStep_merge hφ a hS hH hH'

end FoamCat.Sl2
