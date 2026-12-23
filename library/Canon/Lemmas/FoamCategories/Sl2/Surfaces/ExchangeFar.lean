/-
The exchange of two rungs of an sl2 ladder at distant nodes.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Move
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Exchange

/-!
# The exchange of distant rungs

The two membranes of an exchange at nodes without a common upright are slides of rungs: each moves
one pigment, with the weight one.

* `FoamCat.Sl2.exchangeSum_far`: the sum over the moved pigments is the value of the exchange.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {w w' : Rows m} {H H' H'' : ℤ × ℤ →₀ ℤ} {a b : Step m} {f f' : Fin 2 → ℤ × ℤ →₀ ℤ} {j : ℤ}

/-- The factor of a rung labelled `1` depends on the pigments and the height at its node. -/
theorem rungGauge_congr (δ : K) {i : ℤ} {r : Step m}
    (h : pairAt r.2 (levelColouring m f i) = pairAt r.2 (levelColouring m f' j))
    (h' : f 1 (((r.2 : ℕ) : ℤ) + 1, i) = f' 1 (((r.2 : ℕ) : ℤ) + 1, j)) :
    rungGauge δ f i (.single r) = rungGauge δ f' j (.single r) := by
  rw [rungGauge_single (c := f 1 (((r.2 : ℕ) : ℤ) + 1, i) -
      (pairAt r.2 (levelColouring m f i)).2.1.toNat) (by ring),
    rungGauge_single (c := f 1 (((r.2 : ℕ) : ℤ) + 1, i) -
      (pairAt r.2 (levelColouring m f i)).2.1.toNat) (by rw [← h', ← h]; ring), h]

/-- A step at a distant node does not change the pigments at a node. -/
theorem pairAt_move_of_far (hab : a.2 ≠ b.2) (hn : ¬ a.Near b) (q : Bool) (R : Colouring m) :
    pairAt a.2 (Colouring.move b q R) = pairAt a.2 R := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := Step.uprights_ne (a := (1, a.2)) (b := b) hab hn
  have hl : Step.left (1, a.2) ≠ b.source ∧ Step.left (1, a.2) ≠ b.target := ⟨e₃, e₄⟩
  have hr : Step.right (1, a.2) ≠ b.source ∧ Step.right (1, a.2) ≠ b.target := ⟨e₁, e₂⟩
  simp only [pairAt, Colouring.move_of_site hl.1 hl.2, Colouring.move_of_site hr.1 hr.2]

/-- **The exchange of distant rungs.** The sum over the families that the two membranes reach has
one term, with the weight one. -/
theorem exchangeSum_far (hφ : φ (X 0) ≠ φ (X 1)) (hab : a.2 ≠ b.2) (hn : ¬ a.Near b)
    (hH : Shows ℓ (w ++ [some (.single a), some (.single b)] ++ w') H)
    (h' : H' = H + single (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (b.reverse.1 : ℤ))
    (h'' : H'' = H' + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.1 : ℤ))
    (hf : IsHeightFamily H f) : exchangeSum φ H' H'' f a b w.length =
      rowGauge (φ (X 0) - φ (X 1)) f [some (.single a), some (.single b)] w.length •
        Colouring.pieceValue (dotVar φ) (.exchange a b)
          (rowPath f [some (.single a), some (.single b)] w.length) := by
  have e₂ : (w.length : ℤ) + 1 + 1 = w.length + 2 := by ring
  have e₀ : (w.length : ℤ) + 1 - 1 = w.length := by ring
  have hab' : (a.2 : ℕ) ≠ b.2 := fun h => hab (Fin.ext h)
  have h₁ : (a.2 : ℕ) + 1 ≠ b.2 := fun h => hn (Or.inr h.symm)
  have h₂ : (b.2 : ℕ) + 1 ≠ a.2 := fun h => hn (Or.inl h.symm)
  have hHa : Shows ℓ (w ++ some (.single a) :: (some (.single b) :: w')) H := by simpa using hH
  have hHb : Shows ℓ ((w ++ [some (.single a)]) ++ some (.single b) :: w') H := by simpa using hH
  have cL : IsColoured f _ _ := isColoured_levelColouring hf hH (j := w.length) (by simp)
  have cM : IsColoured f _ _ := isColoured_levelColouring hf hH (j := w.length + 1) (by simp)
  have cR : IsColoured f _ _ := isColoured_levelColouring hf hH (j := w.length + 2) (by simp)
  push_cast at cM cR
  have rowa : ∀ x (i : ℕ), i ≤ m → i ≠ (a.2 : ℕ) + 1 →
      f x (i, w.length) = f x (i, (w.length : ℤ) + 1) := fun x i hi hne =>
    apply_row_of_ne hf hHa x hi (by rintro r ⟨⟩; exact hne)
  have rowb : ∀ x (i : ℕ), i ≤ m → i ≠ (b.2 : ℕ) + 1 →
      f x (i, (w.length : ℤ) + 2) = f x (i, (w.length : ℤ) + 1) := fun x i hi hne => by
    have := apply_row_of_ne hf hHb x hi (by rintro r ⟨⟩; exact hne)
    simpa [e₂] using this.symm
  obtain ⟨p, hp, hL⟩ := rungMove_levelColouring hf hHa
  obtain ⟨q, hq, hM⟩ : Colouring.rungMove (.single b)
      (levelColouring m f ((w.length : ℤ) + 1)) (levelColouring m f ((w.length : ℤ) + 2)) := by
    have := rungMove_levelColouring hf hHb
    simpa [e₂] using this
  have c₁ := cM.moved (a := b.reverse) (q := q) (hM ▸ Colouring.canMove_reverse_move)
  have hM' := congrArg (Colouring.move b.reverse q) hM
  rw [Colouring.move_reverse_move hq] at hM'
  rw [hM'] at c₁
  have hUb := congrArg (pairAt b.2) hL
  rw [pairAt_move_of_far hab.symm fun h => hn h.symm] at hUb
  have hMa := congrArg (pairAt a.2) hM
  rw [pairAt_move_of_far hab hn] at hMa
  have hMb := congrArg (pairAt b.2) hM
  rw [pairAt_move] at hMb
  have hUa := congrArg (pairAt a.2) hL
  rw [pairAt_move, hMa] at hUa
  have hq' := canMove_iff.1 hq
  have hp' := canMove_iff.1 hp
  rw [hMa] at hp'
  have off : ∀ x (i : ℤ) j, i ≠ (b.2 : ℕ) + 1 →
      moved f b.reverse ((w.length : ℤ) + 1) q x (i, j) = f x (i, j) := fun x i j h =>
    raise_apply_of_ne _ _ _ fun h' => h (congrArg Prod.fst h')
  have P₁ := isPicture_of_isColoured (n := b.2) (by rwa [e₀]) cM (by rwa [e₂])
    (fun x => by rw [e₀, rowa x _ (by omega) h₁.symm])
    fun x => by rw [e₂, rowb x _ (by omega) (by omega)]
  have P₂ := isPicture_of_isColoured (n := a.2) (b := moved f b.reverse ((w.length : ℤ) + 1) q)
    (by rw [e₀]; exact cL.moved_of_ne (by omega)) c₁ (by rw [e₂]; exact cR.moved_of_ne (by omega))
    (fun x => by
      rw [off _ _ _ (by omega), off _ _ _ (by omega), e₀, rowa x _ (by omega) (by omega)])
    fun x => by rw [off _ _ _ (by omega), off _ _ _ (by omega), e₂, rowb x _ (by omega) h₂.symm]
  rw [hUb, hMb] at P₁
  rw [hUa] at P₂
  have hput := PairState.put_put _ q (!b.dir) hq'
  rw [Bool.not_not] at hput
  have fits₁ : ∀ r, IsHeightFamily H' (moved f b.reverse ((w.length : ℤ) + 1) r) ↔ q = r :=
    fun r => by
      rw [h']
      refine (P₁.fits_iff hf r _).trans ?_
      rw [← dirSign_dir, dir_reverse, dirSign_not]
      exact (PairState.stepExp_up 0 b.dir q r _ hq').1
  have fits₂ : ∀ r, IsHeightFamily H'' (exchanged f a b ((w.length : ℤ) + 1) q r) ↔ p = r :=
    fun r => by
      rw [h'']
      refine (P₂.fits_iff ((fits₁ q).2 rfl) r _).trans ?_
      rw [← dirSign_dir]
      exact (PairState.stepExp_down 0 a.dir p r _ hp').1
  have hqM : ((pairAt b.2 (levelColouring m f ((w.length : ℤ) + 2))).put q b.dir).pigment q =
      PairState.only (!b.reverse.dir) := by
    rw [PairState.pigment_put, if_pos rfl, dir_reverse, Bool.not_not]
  have weight₁ : specialValue φ (stepWeight (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) f
      (moved f b.reverse ((w.length : ℤ) + 1) q)) = 1 := by
    obtain ⟨r, hr⟩ := exists_fin_two (f 1 ((b.2 : ℕ), (w.length : ℤ) + 1))
    refine (P₁.specialValue_moved (a := b.reverse) hφ hqM).trans ?_
    rw [dir_reverse, hput, hr]
    exact ((PairState.stepExp_up r b.dir q q _ hq').2.expValue_eq _).trans (expValue_zero _)
  have weight₂ : specialValue φ (stepWeight (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
      (moved f b.reverse ((w.length : ℤ) + 1) q)
      (exchanged f a b ((w.length : ℤ) + 1) q p)) = 1 := by
    obtain ⟨r, hr⟩ := exists_fin_two
      (moved f b.reverse ((w.length : ℤ) + 1) q 1 ((a.2 : ℕ), (w.length : ℤ) + 1))
    refine (P₂.specialValue_moved hφ hp').trans ?_
    rw [hr]
    exact ((PairState.stepExp_down r a.dir p p _ hp').2.expValue_eq _).trans (expValue_zero _)
  have l₁ : levelColouring m (exchanged f a b ((w.length : ℤ) + 1) q p) ((w.length : ℤ) + 1) =
      Colouring.move a p (levelColouring m f ((w.length : ℤ) + 2)) :=
    (c₁.moved (canMove_iff.2 hp')).levelColouring_eq
  have lev : ∀ j, j ≠ (w.length : ℤ) + 1 →
      levelColouring m (exchanged f a b ((w.length : ℤ) + 1) q p) j = levelColouring m f j :=
    fun j hj => (levelColouring_raise_of_ne hj).trans (levelColouring_raise_of_ne hj)
  have g₁ : rungGauge (φ (X 0) - φ (X 1)) (exchanged f a b ((w.length : ℤ) + 1) q p)
      ((w.length : ℤ) + 1) (.single b) =
        rungGauge (φ (X 0) - φ (X 1)) f ((w.length : ℤ) + 2) (.single b) := by
    refine rungGauge_congr _ ?_ ?_
    · rw [l₁, pairAt_move_of_far hab.symm fun h => hn h.symm]
    · have e := P₁.moved_eq (a := b.reverse) hqM 1
      rw [dir_reverse, hput] at e
      rw [← e₂]
      exact (raise_apply_of_ne _ _ _ (by simpa using mod_cast hab'.symm)).trans
        (e.trans (P₁.ring_eq 1 3).symm)
  have g₂ : rungGauge (φ (X 0) - φ (X 1)) (exchanged f a b ((w.length : ℤ) + 1) q p)
      ((w.length : ℤ) + 2) (.single a) =
        rungGauge (φ (X 0) - φ (X 1)) f ((w.length : ℤ) + 1) (.single a) := by
    refine rungGauge_congr _ ?_ ?_
    · rw [lev _ (by simp), hMa]
    · have := rowb 1 (a.2 + 1) (by omega) (by omega)
      push_cast at this
      rw [← this]
      exact (raise_apply_of_ne _ _ _ (by simp)).trans (raise_apply_of_ne _ _ _ (by simp))
  rw [exchangeSum, Finset.sum_eq_single q (fun q' _ h => Finset.sum_eq_zero fun r _ => if_neg
    fun h' => h ((fits₁ q').1 h'.1).symm) (by simp), Finset.sum_eq_single p (fun r _ h => if_neg
      fun h' => h ((fits₂ r).1 h'.2).symm) (by simp), if_pos ⟨(fits₁ q).2 rfl, (fits₂ p).2 rfl⟩,
    weight₁, weight₂, one_mul, one_mul]
  simp only [rowPath, rowGauge, Colouring.pieceValue, e₂, g₁, g₂, l₁, lev w.length (by simp),
    lev ((w.length : ℤ) + 2) (by simp), if_neg (Step.uprights_ne hab hn).2.2.1, mul_one]
  rw [Finset.sum_eq_single p (fun p' _ h => Finset.sum_eq_zero fun q' _ => if_neg fun h' =>
      h (Colouring.move_inj_pigment hp (hL.symm.trans h'.2.1)).symm) (by simp),
    Finset.sum_eq_single q (fun q' _ h => if_neg fun h' =>
      h (Colouring.move_inj_pigment hq (hM.symm.trans h'.1)).symm) (by simp),
    if_pos ⟨hM, hL, canMove_iff.2 hp'⟩, Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm]

end FoamCat.Sl2
