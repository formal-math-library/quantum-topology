/-
A thin rung passes a ladder of the neighbouring colour.
-/
import Canon.Lemmas.FoamCategories.Bending.ThickCrossingSteps
import Canon.Lemmas.FoamCategories.Bending.ThickRung

/-!
# A thin rung past a ladder of the neighbouring colour

* `FoamCat.crossUpPass`, `FoamCat.crossDownPass`: the crossings of one rung with all rungs of a
  ladder of the neighbouring colour.
* `FoamCat.thickMerge_mul_thickUp`, `FoamCat.thickMerge_mul_thickDown`: merging the ladder and
  crossing the thick rung is crossing the rungs one by one and merging.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] {n : ℕ} (L : List ℕ) (p c : ℕ) (R : List ℕ)

/-- A rung of the left colour crosses a ladder of `r` rungs of the right colour. -/
noncomputable def crossUpPass : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, f => whisk k [] (ladder (L ++ [p]) 1 r (1 + f)) (crossUpFoam k L p r f R) *
      whisk k (eRung (L ++ [p + 1]) r f 1) [] (crossUpPass r (1 + f))

/-- A rung of the right colour crosses a ladder of `r` rungs of the left colour. -/
noncomputable def crossDownPass : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, q => whisk k [] (ladder L 0 r (1 + q)) (crossDownFoam k L r q c R) *
      whisk k (eRung L r (1 + q) 1) [] (crossDownPass r (1 + q))

variable {k L p c R}

/-- The crossings of a rung of the left colour with a ladder are a foam. -/
theorem crossUpPass_mem : ∀ {r f : ℕ}, p + 1 ≤ n → r + 1 ≤ n → r + f ≤ n →
    crossUpPass k L p R r f ∈ foamCells k n (some (eraseZeros (L ++ [p, 1, r + f] ++ R)))
      (eRung L p r 1 ++ ladder (L ++ [p]) 1 r f) (ladder (L ++ [p + 1]) 0 r f ++ eRung L p 0 1)
  | 0, f, _, _, _ => one_mem_cells_of_eq _ (by simp [ladder])
  | r + 1, f, hp, hr, hf => by
    have ho : some (eraseZeros (L ++ [p, 1, r + 1 + f] ++ R)) =
        some (eraseZeros (L ++ [p, 1, r + (1 + f)] ++ R)) := by rw [Nat.add_assoc]
    have hg := crossUpFoam_mem (k := k) (n := n) L p r f R hp hr
    have hlab : wordAct (webAct n) (ladder (L ++ [p]) 1 r (1 + f))
        (some (eraseZeros (L ++ [p, 1, r + 1 + f] ++ R))) =
        some (eraseZeros (L ++ [p, r + 1, f + 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L ++ [p]) (A := 1) (R := R) (r := r) (f := 1 + f)
        (by omega)
      rw [ho]
      simpa [ladderLabels, Nat.add_comm 1 r, Nat.add_comm 1 f] using h
    refine mul_mem_cells (y := eRung (L ++ [p + 1]) r f 1 ++
        (eRung L p r 1 ++ ladder (L ++ [p]) 1 r (1 + f)))
      (whisk_mem _ _ hg hlab (by simp [upWeb, ladder, Nat.add_comm 1 r]) (by simp [downWeb])) ?_
    refine whisk_mem _ _ (crossUpPass_mem hp (by omega) (by omega)) ?_ (by simp) ?_
    · rw [wordAct_nil, ho]
    · simp [ladder]

/-- The crossings of a rung of the right colour with a ladder are a foam. -/
theorem crossDownPass_mem : ∀ {r q : ℕ}, c + 1 ≤ n → r + q + 1 ≤ n →
    crossDownPass k L c R r q ∈ foamCells k n (some (eraseZeros (L ++ [r + q, c + 1] ++ R)))
      (eRung (L ++ [r]) q c 1 ++ ladder L 0 r q) (ladder L 0 r (1 + q) ++ eRung L (r + q) c 1)
  | 0, q, _, _ => one_mem_cells_of_eq _ (by
      simp [ladder, eRung, mergeWord, splitWord, eraseZeros])
  | r + 1, q, hc, hq => by
    have ho : some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R)) =
        some (eraseZeros (L ++ [r + (1 + q), c + 1] ++ R)) := by rw [Nat.add_assoc]
    have hg := crossDownFoam_mem (k := k) (n := n) L r q c R (by omega) (by omega)
    have hlab : wordAct (webAct n) (ladder L 0 r (1 + q))
        (some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R))) =
        some (eraseZeros (L ++ [r, q + 1, c + 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := (c + 1) :: R) (r := r)
        (f := 1 + q) (by omega)
      rw [ho]
      simpa [ladderLabels, eraseZeros, Nat.add_comm 1 q] using h
    refine mul_mem_cells (y := eRung L r (1 + q) 1 ++
        (eRung (L ++ [r]) (1 + q) c 1 ++ ladder L 0 r (1 + q)))
      (whisk_mem _ _ hg hlab (by simp [downWeb, ladder]) (by simp [upWeb, Nat.add_comm q 1])) ?_
    refine whisk_mem _ _ (crossDownPass_mem hc (by omega)) ?_ (by simp) ?_
    · rw [wordAct_nil, ho]
    · simp [ladder, Nat.add_assoc]

/-- A crossing into a rung that empties the middle upright is a thick crossing. -/
theorem crossUpFoam_zero (L : List ℕ) (p f : ℕ) (R : List ℕ) (hp : p + 1 ≤ n) (hf : 1 + f ≤ n)
    (h2 : 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [p, 1, 1 + f] ++ R)))
      (eRung L p 1 1 ++ eRung (L ++ [p]) 1 f 1) (eRung (L ++ [p + 1]) 0 f 1 ++ eRung L p 0 1)
      (crossUpFoam k L p 0 f R) (thickUp k L p 1 f R) := by
  set o := some (eraseZeros (L ++ [p, 1, 1 + f] ++ R)) with ho
  have hT : wordAct (webAct n) (splitWord (L ++ [p, 1]) 1 f) o =
      some (eraseZeros (L ++ [p, 1, 1, f] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [p, 1]) 1 f R (by simp)]
    simp
  have z := (isWebAdjoint_split (k := k) (n := n) (L ++ [p]) 1 1 (f :: R) (by omega)).zigzag_right
  have z' := z.whisk (o := o) (mergeWord L p 1 ++ splitWord (L ++ [p]) 1 1)
    (splitWord (L ++ [p, 1]) 1 f) (hT.trans (by simp))
    (X := eRung L p 1 1 ++ eRung (L ++ [p]) 1 f 1) (Y := eRung L p 1 1 ++ eRung (L ++ [p]) 1 f 1)
    (by simp [eRung]) (by simp [eRung])
  have e := z'.mul_right (thickUp_mem (k := k) (n := n) L p 1 f R hp (by omega) hf)
  have u₁ : ∀ A C, pieceCell k A (.cup 1 0) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₂ : ∀ A C, pieceCell k A (.cup 0 1) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₃ : ∀ A C, pieceCell k A (.coassoc 1 0 1) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₄ : ∀ A C, pieceCell k A (.unzip 1 0) C = 1 := fun A C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels])
  have u₅ : ∀ A v C, pieceCell k A (.interchange (.split 1 0) [] v) C = 1 := fun A v C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels, Vertex.labels])
  have u₆ : ∀ A v C, pieceCell k A (.interchange v [] (.merge 0 1)) C = 1 := fun A v C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels, Vertex.labels])
  simp only [crossUpFoam, thickUp, squareToN, squareI, squareN, mergeCoassoc, mergeLeft,
    mergeRight, eRung, placed, swapDown, u₁, u₂, u₃, u₄, u₅, u₆, map_mul, map_one, whisk_whisk,
    mergeWord_eq_nil _ _ _ (Or.inl rfl), mergeWord_eq_nil _ _ _ (Or.inr rfl),
    splitWord_eq_nil _ _ _ (Or.inr rfl), Nat.add_zero,
    Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append, List.append_nil, one_mul,
    mul_one, mul_assoc] at e ⊢
  simpa [eraseZeros] using e

/-- A crossing out of a rung that empties the left upright is a thick crossing. -/
theorem crossDownFoam_zero (L : List ℕ) (q c : ℕ) (R : List ℕ) :
    crossDownFoam k L 0 q c R = thickDown k L 1 q c R := by
  have e₀ : ∀ A a b, mergeWord (L ++ 0 :: A) a b = mergeWord (L ++ A) a b := fun A a b => by
    simp [mergeWord, eraseZeros]
  have e₁ : ∀ A a b, splitWord (L ++ 0 :: A) a b = splitWord (L ++ A) a b := fun A a b => by
    simp [splitWord, eraseZeros]
  have e₂ : ∀ π C, pieceCell k (L ++ [0]) π C = pieceCell k L π C := fun π C =>
    pieceCell_congr π (by simp [eraseZeros]) rfl
  have u₁ : ∀ A M v C, pieceCell k A (.interchangeInv (.merge 0 1) M v) C = 1 := fun A M v C =>
    pieceCell_eq_one A C (by simp [FoamPiece.labels, Vertex.labels])
  have hsq : squareToI k (L ++ [0]) 1 1 q (c :: R) = squareToI k L 1 1 q (c :: R) := by
    simp [squareToI, placed, mergeAssoc, mergeLeft, mergeRight, squareI, squareN, e₀, e₁, e₂]
    simp [pieceCell, eraseZeros]
  simp only [crossDownFoam, thickDown, placed, swapUp, u₁, e₀, e₁, e₂, hsq, map_one, one_mul,
    mergeWord_eq_nil _ _ _ (Or.inl rfl), List.nil_append, List.append_nil, Nat.zero_add,
    eraseZeros_nil, Nat.add_comm q 1]

/-- **Merging a ladder, then the rung of the left colour passes**: the same as passing it rung
by rung and merging. -/
theorem thickMerge_mul_thickUp : ∀ {r f : ℕ}, p + 1 ≤ n → r + 2 ≤ n → r + 1 + f ≤ n →
    FoamEq k n (some (eraseZeros (L ++ [p, 1, r + 1 + f] ++ R)))
      (eRung L p (r + 1) 1 ++ ladder (L ++ [p]) 1 (r + 1) f)
      (eRung (L ++ [p + 1]) 0 f (r + 1) ++ eRung L p 0 1)
      (whisk k (eRung L p (r + 1) 1) [] (thickMerge k (L ++ [p]) 1 R (r + 1) f) *
        thickUp k L p (r + 1) f R)
      (crossUpPass k L p R (r + 1) f *
        whisk k [] (eRung L p 0 1) (thickMerge k (L ++ [p + 1]) 0 R (r + 1) f))
  | 0, f, hp, hr, hf => by
    simpa [crossUpPass, thickMerge, ladder] using
      (crossUpFoam_zero (k := k) (n := n) L p f R hp (by omega) (by omega)).symm
  | r + 1, f, hp, hr, hf => by
    set o := some (eraseZeros (L ++ [p, 1, r + 1 + 1 + f] ++ R)) with ho
    have ho' : o = some (eraseZeros (L ++ [p, 1, r + 1 + (1 + f)] ++ R)) := by
      rw [ho, show r + 1 + 1 + f = r + 1 + (1 + f) by omega]
    set E := eRung L p 0 1 with hE
    set top := eRung (L ++ [p + 1]) (r + 1) f 1 with htop
    set tI := eRung (L ++ [p]) (1 + (r + 1)) f 1 with htI
    set T₁ := eRung L p (r + 1) 1 with hT₁
    set T₂ := eRung L p (r + 1 + 1) 1 with hT₂
    set K := eRung (L ++ [p]) 1 (1 + f) (r + 1) with hK
    set D := ladder (L ++ [p]) 1 (r + 1) (1 + f) with hD
    have g := crossUpFoam_mem (k := k) (n := n) L p (r + 1) f R hp hr
    have g' : crossUpFoam k L p (r + 1) f R ∈
        foamCells k n (some (eraseZeros (L ++ [p, 1 + (r + 1), 1 + f] ++ R))) (T₂ ++ tI)
          (top ++ T₁) := by
      simpa [upWeb, downWeb, hT₂, htI, htop, hT₁, Nat.add_comm (r + 1) 1, Nat.add_comm f 1,
        Nat.add_assoc] using g
    have hD₁ : wordAct (webAct n) D o =
        some (eraseZeros (L ++ [p, 1 + (r + 1), 1 + f] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L ++ [p]) (A := 1) (R := R) (r := r + 1)
        (f := 1 + f) (by omega)
      rw [ho']
      simpa [ladderLabels, hD] using h
    have mM := thickMerge_mem (k := k) (n := n) (L := L ++ [p]) (A := 1) (R := R) (r := r + 1)
      (f := 1 + f) (by omega) (by omega)
    have mM₁ : thickMerge k (L ++ [p]) 1 R (r + 1) (1 + f) ∈ foamCells k n o D K := by
      rw [ho']
      simpa [ladderLabels, hD, hK] using mM
    have hK₁ : wordAct (webAct n) K o =
        some (eraseZeros (L ++ [p, 1 + (r + 1), 1 + f] ++ R)) := by
      have h := wordAct_eRung (n := n) (L ++ [p]) 1 (1 + f) (r + 1) R (by omega)
      rw [ho']
      simpa [hK] using h
    have mG : whisk k [] D (crossUpFoam k L p (r + 1) f R) ∈
        foamCells k n o (T₂ ++ (tI ++ D)) (top ++ (T₁ ++ D)) :=
      whisk_mem _ _ g' hD₁ (by simp) (by simp)
    have mt := thickUp_mem (k := k) (n := n) L p (r + 1) (1 + f) R hp (by omega) (by omega)
    have mT : whisk k top [] (thickUp k L p (r + 1) (1 + f) R) ∈
        foamCells k n o (top ++ (T₁ ++ K)) (top ++ (eRung (L ++ [p + 1]) 0 (1 + f) (r + 1) ++ E)) :=
      whisk_mem _ _ mt (by simp [ho', Nat.add_assoc]) (by simp [hT₁, hK]) (by simp [hE])
    have hE₁ : wordAct (webAct n) E o =
        some (eraseZeros (L ++ [p + 1, 0, r + 1 + 1 + f] ++ R)) := by
      have h := wordAct_eRung (n := n) L p 0 1 ((r + 1 + 1 + f) :: R) hp
      simpa [ho, hE] using h
    have mR : whisk k [] E (rungsMerge k (L ++ [p + 1]) 0 (r + 1) 1 f R) ∈
        foamCells k n o (top ++ (eRung (L ++ [p + 1]) 0 (1 + f) (r + 1) ++ E))
          (eRung (L ++ [p + 1]) 0 f (r + 1 + 1) ++ E) :=
      whisk_mem _ _ (rungsMerge_mem (L := L ++ [p + 1]) (A := 0) (r := r + 1) (s := 1) (f := f)
        (R := R) (by omega) hf) (hE₁.trans (by simp)) (by simp [htop]) (by simp)
    -- the induction hypothesis above the lower rungs
    have ih := (thickMerge_mul_thickUp (r := r) (f := 1 + f) hp (by omega) (by omega)).whisk
      (o := o) top [] ho' (X := top ++ (T₁ ++ D))
      (Y := top ++ (eRung (L ++ [p + 1]) 0 (1 + f) (r + 1) ++ E)) (by simp [hT₁, hD]) (by simp [hE])
    have e₁ := (FoamEq.mul_left mG ih.symm).mul_right mR
    -- the crossing passes the merging of the lower rungs
    have ex : FoamEq k n o (T₂ ++ tI ++ D) (top ++ T₁ ++ K)
        (whisk k [] D (crossUpFoam k L p (r + 1) f R) *
          whisk k (top ++ T₁) [] (thickMerge k (L ++ [p]) 1 R (r + 1) (1 + f)))
        (whisk k (T₂ ++ tI) [] (thickMerge k (L ++ [p]) 1 R (r + 1) (1 + f)) *
          whisk k [] K (crossUpFoam k L p (r + 1) f R)) :=
      FoamEq.exchange mM₁ hD₁ g'
    have e₂ := ex.mul_right (mul_mem_cells (by simpa using mT) mR)
    -- the step
    have st := rungsMerge_mul_thickUp (k := k) (n := n) L p (r + 1) f R hp hr hf
    have mI : whisk k (T₂ ++ tI) [] (thickMerge k (L ++ [p]) 1 R (r + 1) (1 + f)) ∈
        foamCells k n o (T₂ ++ tI ++ D) (T₂ ++ (tI ++ K)) :=
      whisk_mem _ _ mM₁ rfl (by simp) (by simp)
    have e₃ := FoamEq.mul_left mI (by
      simpa [ho, hT₂, htI, hK, hE] using st.symm)
    simp only [crossUpPass, thickMerge, ladder, hE, htop, hT₁, hT₂, htI, hK, hD, ho, map_mul,
      whisk_whisk, List.append_assoc, List.nil_append, List.append_nil, Nat.zero_add, mul_assoc]
      at e₁ e₂ e₃ ⊢
    exact ((e₁.trans e₂).trans e₃).symm

/-- **Merging a ladder, then the rung of the right colour passes**: the same as passing it rung
by rung and merging. -/
theorem thickMerge_mul_thickDown : ∀ {r q : ℕ}, c + 1 ≤ n → r + q + 2 ≤ n →
    FoamEq k n (some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R)))
      (eRung (L ++ [r + 1]) q c 1 ++ ladder L 0 (r + 1) q)
      (eRung L 0 (1 + q) (r + 1) ++ eRung L (r + 1 + q) c 1)
      (whisk k (eRung (L ++ [r + 1]) q c 1) [] (thickMerge k L 0 ((c + 1) :: R) (r + 1) q) *
        thickDown k L (r + 1) q c R)
      (crossDownPass k L c R (r + 1) q *
        whisk k [] (eRung L (r + 1 + q) c 1) (thickMerge k L 0 (c :: R) (r + 1) (1 + q)))
  | 0, q, _, _ => by
    simp [crossDownPass, thickMerge, ladder, crossDownFoam_zero, FoamEq.refl]
  | r + 1, q, hc, hq => by
    set o := some (eraseZeros (L ++ [r + 1 + 1 + q, c + 1] ++ R)) with ho
    have ho' : o = some (eraseZeros (L ++ [r + 1 + (1 + q), c + 1] ++ R)) := by
      rw [ho, show r + 1 + 1 + q = r + 1 + (1 + q) by omega]
    set E := eRung L (r + 1 + 1 + q) c 1 with hE
    set B₁ := eRung (L ++ [r + 1]) (1 + q) c 1 with hB₁
    set B₂ := eRung (L ++ [r + 1 + 1]) q c 1 with hB₂
    set top := eRung L (r + 1) (1 + q) 1 with htop
    set tI := eRung L (r + 1) q 1 with htI
    set K := eRung L 0 (1 + q) (r + 1) with hK
    set D := ladder L 0 (r + 1) (1 + q) with hD
    set K' := eRung L 0 (1 + (1 + q)) (r + 1) with hK'
    have g := crossDownFoam_mem (k := k) (n := n) L (r + 1) q c R (by omega) (by omega)
    have g' : crossDownFoam k L (r + 1) q c R ∈
        foamCells k n (some (eraseZeros (L ++ [r + 1, 1 + q, c + 1] ++ R))) (B₂ ++ tI)
          (top ++ B₁) := by
      simpa [upWeb, downWeb, hB₂, htI, htop, hB₁, Nat.add_comm q 1] using g
    have hD₁ : wordAct (webAct n) D o =
        some (eraseZeros (L ++ [r + 1, 1 + q, c + 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := (c + 1) :: R) (r := r + 1)
        (f := 1 + q) (by omega)
      rw [ho']
      simpa [ladderLabels, hD, eraseZeros] using h
    have mM := thickMerge_mem (k := k) (n := n) (L := L) (A := 0) (R := (c + 1) :: R) (r := r + 1)
      (f := 1 + q) (by omega) (by omega)
    have mM₁ : thickMerge k L 0 ((c + 1) :: R) (r + 1) (1 + q) ∈ foamCells k n o D K := by
      rw [ho']
      simpa [ladderLabels, hD, hK, eraseZeros] using mM
    have mG : whisk k [] D (crossDownFoam k L (r + 1) q c R) ∈
        foamCells k n o (B₂ ++ (tI ++ D)) (top ++ (B₁ ++ D)) :=
      whisk_mem _ _ g' hD₁ (by simp) (by simp)
    have mt := thickDown_mem (k := k) (n := n) L (1 + q) (r + 1) c R hc (by omega)
    have mT : whisk k top [] (thickDown k L (r + 1) (1 + q) c R) ∈
        foamCells k n o (top ++ (B₁ ++ K)) (top ++ (K' ++ E)) :=
      whisk_mem _ _ mt (by simp [ho', Nat.add_assoc]) (by simp [hB₁, hK, eRung_empty])
        (by rw [hK', hE, show r + 1 + 1 + q = r + 1 + (1 + q) by omega]; simp [eRung_empty])
    have hE₁ : wordAct (webAct n) E o =
        some (eraseZeros (L ++ [0, r + 1 + 1 + (1 + q)] ++ c :: R)) := by
      have h := wordAct_eRung (n := n) L (r + 1 + 1 + q) c 1 R (by omega)
      rw [hE, ho, show c + 1 = 1 + c by omega, h,
        show r + 1 + 1 + q + 1 = r + 1 + 1 + (1 + q) by omega]
      simp [eraseZeros]
    have mR : whisk k [] E (rungsMerge k L 0 (r + 1) 1 (1 + q) (c :: R)) ∈
        foamCells k n o (top ++ (K' ++ E)) (eRung L 0 (1 + q) (r + 1 + 1) ++ E) :=
      whisk_mem _ _ (rungsMerge_mem (L := L) (A := 0) (r := r + 1) (s := 1) (f := 1 + q)
        (R := c :: R) (by omega) (by omega)) hE₁ (by simp [htop, hK']) (by simp)
    -- the induction hypothesis above the lower rungs
    have ih := (thickMerge_mul_thickDown (r := r) (q := 1 + q) hc (by omega)).whisk
      (o := o) top [] ho' (X := top ++ (B₁ ++ D)) (Y := top ++ (K' ++ E))
      (by simp [hB₁, hD])
      (by rw [hK', hE, show r + 1 + 1 + q = r + 1 + (1 + q) by omega]; simp)
    have e₁ := (FoamEq.mul_left mG ih.symm).mul_right mR
    -- the crossing passes the merging of the lower rungs
    have ex : FoamEq k n o (B₂ ++ tI ++ D) (top ++ B₁ ++ K)
        (whisk k [] D (crossDownFoam k L (r + 1) q c R) *
          whisk k (top ++ B₁) [] (thickMerge k L 0 ((c + 1) :: R) (r + 1) (1 + q)))
        (whisk k (B₂ ++ tI) [] (thickMerge k L 0 ((c + 1) :: R) (r + 1) (1 + q)) *
          whisk k [] K (crossDownFoam k L (r + 1) q c R)) :=
      FoamEq.exchange mM₁ hD₁ g'
    have e₂ := ex.mul_right (mul_mem_cells (by simpa using mT) mR)
    -- the step
    have st := rungsMerge_mul_thickDown (k := k) (n := n) L (r + 1) q c R hc hq
    have mI : whisk k (B₂ ++ tI) [] (thickMerge k L 0 ((c + 1) :: R) (r + 1) (1 + q)) ∈
        foamCells k n o (B₂ ++ tI ++ D) (B₂ ++ (tI ++ K)) :=
      whisk_mem _ _ mM₁ rfl (by simp) (by simp)
    have e₃ := FoamEq.mul_left mI (by simpa [ho, hB₂, htI, hK, hE] using st.symm)
    simp only [crossDownPass, thickMerge, ladder, hE, htop, hB₁, hB₂, htI, hK, hD, ho, map_mul,
      whisk_whisk, List.append_assoc, List.nil_append, List.append_nil, Nat.zero_add,
      show r + 1 + (1 + q) = r + 1 + 1 + q by omega, mul_assoc] at e₁ e₂ e₃ ⊢
    exact ((e₁.trans e₂).trans e₃).symm

end FoamCat
