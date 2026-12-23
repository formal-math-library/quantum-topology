/-
The inverse of rho where one of the two uprights is empty.
-/
import Canon.Lemmas.FoamCategories.Bending.DigonPolynomials
import Canon.Lemmas.FoamCategories.Foamation.BubbleFoams
import Canon.Lemmas.FoamCategories.Foamation.RhoCuts

/-!
# `ρ_{i,λ}` at a digon

If one of the two labels at the node is `0`, the ladder of the other letter vanishes and
`ρ_{i,λ}` consists of the dotted caps or cups of a digon. The identity of the digon splits
through them, and the bubbles form a unitriangular matrix, so the splitting is an inverse.

* `FoamCat.FoamEq.dual_of_caps`, `FoamCat.FoamEq.dual_of_cups`: a splitting of an identity
  through maps with a unitriangular pairing is dual to them.
* `FoamCat.exists_digonCap_inverse`, `FoamCat.exists_digonCup_inverse`: the inverses in foams.
* `FoamCat.exists_isRhoInverse_right_zero`, `FoamCat.exists_isRhoInverse_left_zero`: at a weight.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k]

section Unitriangular

variable {o : Option (List ℕ)} {x : List WebStep} {N : ℕ} {C φ U : ℕ → FoamCell k}

/-- A splitting of an identity through caps with a unitriangular pairing is dual to them. -/
theorem FoamEq.dual_of_caps (hC : ∀ l < N, C l ∈ foamCells k n o x [])
    (hφ : ∀ l < N, φ l ∈ foamCells k n o [] x) (hU : ∀ p < N, U p ∈ foamCells k n o [] x)
    (hlow : ∀ p < N, ∀ l < p, FoamEq k n o [] [] (U p * C l) 0)
    (htop : ∀ p < N, FoamEq k n o [] [] (U p * C p) 1)
    (hsum : FoamEq k n o x x (∑ l ∈ Finset.range N, C l * φ l) 1) {l' : ℕ} (hl' : l' < N)
    (p : ℕ) (hp : p < N) :
    FoamEq k n o [] [] (φ p * C l') (if l' = p then 1 else 0) := by
  classical
  induction hq : N - p using Nat.strong_induction_on generalizing p with
  | _ q ih =>
    subst hq
    have hmid : FoamEq k n o [] []
        (∑ l ∈ Finset.range N, (U p * C l) * (φ l * C l')) (U p * C l') := by
      have e := FoamEq.mul_left (hU p hp) (hsum.mul_right (hC l' hl'))
      rw [one_mul, Finset.sum_mul, Finset.mul_sum] at e
      simpa only [mul_assoc] using e
    have hterm : ∀ l ∈ Finset.range N, FoamEq k n o [] [] ((U p * C l) * (φ l * C l'))
        ((if l = p then φ p * C l' else 0) +
          (if p < l ∧ l = l' then U p * C l' else 0)) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hD := mul_mem_cells (hφ l hl) (hC l' hl')
      rcases lt_trichotomy l p with h | h | h
      · rw [if_neg (by omega), if_neg (by omega), add_zero]
        exact ((hlow p hp l h).mul_right hD).trans (.of_eq (zero_mul _))
      · subst h
        rw [if_pos rfl, if_neg (by omega), add_zero]
        exact ((htop l hl).mul_right hD).trans (.of_eq (one_mul _))
      · rw [if_neg (by omega), zero_add]
        refine (FoamEq.mul_left (mul_mem_cells (hU p hp) (hC l hl))
          (ih (N - l) (by omega) l hl rfl)).trans (.of_eq ?_)
        by_cases e : l = l'
        · subst e
          rw [if_pos rfl, if_pos ⟨h, rfl⟩, mul_one]
        · rw [if_neg fun e' => e e'.symm, if_neg fun e' => e e'.2, mul_zero]
    have htot := (FoamEq.sum _ hterm).symm.trans hmid
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range N) p,
      if_pos (Finset.mem_range.2 hp)] at htot
    rcases lt_trichotomy l' p with h | h | h
    · rw [Finset.sum_eq_zero fun l _ => if_neg (by omega), add_zero] at htot
      rw [if_neg (by omega)]
      exact htot.trans (hlow p hp l' h)
    · rw [Finset.sum_eq_zero fun l _ => if_neg (by omega), add_zero] at htot
      subst h
      rw [if_pos rfl]
      exact htot.trans (htop _ hp)
    · rw [Finset.sum_eq_single l' (fun l _ hne => if_neg fun e => hne e.2)
        (fun h' => absurd (Finset.mem_range.2 hl') h'), if_pos ⟨h, rfl⟩] at htot
      rw [if_neg (by omega)]
      simpa using htot.sub (FoamEq.refl (U p * C l'))

/-- A splitting of an identity through cups with a unitriangular pairing is dual to them. -/
theorem FoamEq.dual_of_cups (hC : ∀ l < N, C l ∈ foamCells k n o [] x)
    (hφ : ∀ l < N, φ l ∈ foamCells k n o x []) (hU : ∀ p < N, U p ∈ foamCells k n o x [])
    (hlow : ∀ p < N, ∀ l < p, FoamEq k n o [] [] (C l * U p) 0)
    (htop : ∀ p < N, FoamEq k n o [] [] (C p * U p) 1)
    (hsum : FoamEq k n o x x (∑ l ∈ Finset.range N, φ l * C l) 1) {l' : ℕ} (hl' : l' < N)
    (p : ℕ) (hp : p < N) :
    FoamEq k n o [] [] (C l' * φ p) (if l' = p then 1 else 0) := by
  classical
  induction hq : N - p using Nat.strong_induction_on generalizing p with
  | _ q ih =>
    subst hq
    have hmid : FoamEq k n o [] []
        (∑ l ∈ Finset.range N, (C l' * φ l) * (C l * U p)) (C l' * U p) := by
      have e := (FoamEq.mul_left (hC l' hl') hsum).mul_right (hU p hp)
      rw [mul_one, Finset.mul_sum, Finset.sum_mul] at e
      simpa only [mul_assoc] using e
    have hterm : ∀ l ∈ Finset.range N, FoamEq k n o [] [] ((C l' * φ l) * (C l * U p))
        ((if l = p then C l' * φ p else 0) +
          (if p < l ∧ l = l' then C l' * U p else 0)) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hD := mul_mem_cells (hC l' hl') (hφ l hl)
      rcases lt_trichotomy l p with h | h | h
      · rw [if_neg (by omega), if_neg (by omega), add_zero]
        exact (FoamEq.mul_left hD (hlow p hp l h)).trans (.of_eq (mul_zero _))
      · subst h
        rw [if_pos rfl, if_neg (by omega), add_zero]
        exact (FoamEq.mul_left hD (htop l hl)).trans (.of_eq (mul_one _))
      · rw [if_neg (by omega), zero_add]
        refine ((ih (N - l) (by omega) l hl rfl).mul_right
          (mul_mem_cells (hC l hl) (hU p hp))).trans (.of_eq ?_)
        by_cases e : l = l'
        · subst e
          rw [if_pos rfl, if_pos ⟨h, rfl⟩, one_mul]
        · rw [if_neg fun e' => e e'.symm, if_neg fun e' => e e'.2, zero_mul]
    have htot := (FoamEq.sum _ hterm).symm.trans hmid
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range N) p,
      if_pos (Finset.mem_range.2 hp)] at htot
    rcases lt_trichotomy l' p with h | h | h
    · rw [Finset.sum_eq_zero fun l _ => if_neg (by omega), add_zero] at htot
      rw [if_neg (by omega)]
      exact htot.trans (hlow p hp l' h)
    · rw [Finset.sum_eq_zero fun l _ => if_neg (by omega), add_zero] at htot
      subst h
      rw [if_pos rfl]
      exact htot.trans (htop _ hp)
    · rw [Finset.sum_eq_single l' (fun l _ hne => if_neg fun e => hne e.2)
        (fun h' => absurd (Finset.mem_range.2 hl') h'), if_pos ⟨h, rfl⟩] at htot
      rw [if_neg (by omega)]
      simpa using htot.sub (FoamEq.refl (C l' * U p))

end Unitriangular

section Digon

variable (L : List ℕ) (r : ℕ) (R : List ℕ)

/-- The dotted caps of the digon `r`, `1` and their inverse. -/
theorem exists_digonCap_inverse (h : r + 1 ≤ n) :
    ∃ φ : ℕ → FoamCell k,
      (∀ l, φ l ∈ foamCells k n (some (eraseZeros (L ++ [r + 1, 0] ++ R))) []
        (eRung L r 0 1 ++ fRung L r 0 1)) ∧
      φ r = cupEFFoam k L r 0 R ∧
      FoamEq k n (some (eraseZeros (L ++ [r + 1, 0] ++ R))) (eRung L r 0 1 ++ fRung L r 0 1)
        (eRung L r 0 1 ++ fRung L r 0 1)
        (∑ l ∈ Finset.range (r + 1),
          whisk k [] (fRung L r 0 1) (dotFoam k L r 0 R) ^ l * capEFFoam k L r 0 R * φ l) 1 ∧
      ∀ p < r + 1, ∀ l' < r + 1, FoamEq k n (some (eraseZeros (L ++ [r + 1, 0] ++ R))) [] []
        (φ p * (whisk k [] (fRung L r 0 1) (dotFoam k L r 0 R) ^ l' * capEFFoam k L r 0 R))
        (if l' = p then 1 else 0) := by
  have ho : eraseZeros (L ++ [r + 1, 0] ++ R) = eraseZeros (L ++ [r + 1] ++ 0 :: R) := by simp
  have hxw : eRung L r 0 1 ++ fRung L r 0 1 = mergeWord L r 1 ++ splitWord L r 1 := by
    simp [eRung, fRung, mergeWord, splitWord]
  have hdot : whisk k [] (fRung L r 0 1) (dotFoam k L r 0 R) =
      whisk k (mergeWord L r 1) (splitWord L r 1) (pieceCell k (L ++ [r]) (.dot 1 0) (0 :: R)) := by
    simp [dotFoam, placed, fRung, mergeWord, splitWord, whisk_whisk]
  have hcap : capEFFoam k L r 0 R = pieceCell k L (.cap r 1) (0 :: R) := by
    simp [capEFFoam, placed, pieceCell, FoamPiece.labels]
  have hcup : cupEFFoam k L r 0 R = pieceCell k L (.cup r 1) (0 :: R) := by
    simp [cupEFFoam, placed, pieceCell, FoamPiece.labels]
  have mC := capEFFoam_mem (k := k) (n := n) L r 0 R h (by omega)
  have mU := cupEFFoam_mem (k := k) (n := n) L r 0 R h (by omega)
  have mD : ∀ l, whisk k [] (fRung L r 0 1) (dotFoam k L r 0 R) ^ l ∈
      foamCells k n (some (eraseZeros (L ++ [r + 1, 0] ++ R)))
        (eRung L r 0 1 ++ fRung L r 0 1) (eRung L r 0 1 ++ fRung L r 0 1) := by
    refine fun l => pow_mem_cells ?_ l
    rw [hxw, hdot, ho]
    exact whisk_mem _ _
      (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [r]) 1 0 (0 :: R))
      (wordAct_splitWord L r 1 (0 :: R)) (by simp) (by simp)
  let φ : ℕ → FoamCell k := fun l => ((-1 : k) ^ (r - l)) • (cupEFFoam k L r 0 R *
    whisk k (mergeWord L r 1) (splitWord L r 1)
      (facetDecor k L r (1 :: 0 :: R) (elemSymm k r ((r - l : ℕ) : ℤ))))
  have mφ : ∀ l, φ l ∈ foamCells k n (some (eraseZeros (L ++ [r + 1, 0] ++ R))) []
      (eRung L r 0 1 ++ fRung L r 0 1) := fun l => by
    refine Submodule.smul_mem _ _ (mul_mem_cells mU ?_)
    rw [hxw, ho]
    have hf : facetDecor k L r (1 :: 0 :: R) (elemSymm k r ((r - l : ℕ) : ℤ)) ∈
        foamCells k n (some (eraseZeros (L ++ [r, 1] ++ 0 :: R))) [] [] := by
      simpa using facetDecor_mem (k := k) (n := n) L r (1 :: 0 :: R)
        (elemSymm k r ((r - l : ℕ) : ℤ))
    exact whisk_mem _ _ hf (wordAct_splitWord L r 1 (0 :: R)) (by simp) (by simp)
  have hsum : FoamEq k n (some (eraseZeros (L ++ [r + 1, 0] ++ R)))
      (eRung L r 0 1 ++ fRung L r 0 1) (eRung L r 0 1 ++ fRung L r 0 1)
      (∑ l ∈ Finset.range (r + 1),
        whisk k [] (fRung L r 0 1) (dotFoam k L r 0 R) ^ l * capEFFoam k L r 0 R * φ l) 1 := by
    have e := (digon_eq_sum_left (k := k) (n := n) (L := L) (R := 0 :: R) h).symm
    rw [Fin.sum_univ_eq_sum_range fun j => ((-1 : k) ^ (r - j)) •
      (whisk k (mergeWord L r 1) (splitWord L r 1)
          (pieceCell k (L ++ [r]) (.dot 1 0) (0 :: R) ^ j) *
        pieceCell k L (.cap r 1) (0 :: R) * pieceCell k L (.cup r 1) (0 :: R) *
        whisk k (mergeWord L r 1) (splitWord L r 1)
          (facetDecor k L r (1 :: 0 :: R) (elemSymm k r ((r - j : ℕ) : ℤ))))] at e
    rw [hxw, ho]
    refine (FoamEq.of_eq (Finset.sum_congr rfl fun l _ => ?_)).trans e
    simp only [φ, hdot, hcap, hcup, map_pow, mul_smul_comm, mul_assoc]
  refine ⟨φ, mφ, by simp [φ, elemSymm, facetDecor_one], hsum, fun p hp l' hl' => ?_⟩
  refine FoamEq.dual_of_caps (C := fun l => whisk k [] (fRung L r 0 1) (dotFoam k L r 0 R) ^ l *
      capEFFoam k L r 0 R)
    (U := fun p => cupEFFoam k L r 0 R * whisk k [] (fRung L r 0 1) (dotFoam k L r 0 R) ^ (r - p))
    (fun l _ => mul_mem_cells (mD l) mC) (fun l _ => mφ l)
    (fun p _ => mul_mem_cells mU (mD _)) (fun p hp l hl => ?_) (fun p hp => ?_) hsum hl' p hp
  · have e := cupEF_dot_capEF (k := k) (n := n) L r 0 R (r - p + l) h (by omega)
    rw [if_neg (by omega), pow_add] at e
    simpa only [mul_assoc] using e
  · have e := cupEF_dot_capEF (k := k) (n := n) L r 0 R (r - p + p) h (by omega)
    rw [if_pos (by omega), pow_zero, one_smul, pow_add] at e
    simpa only [mul_assoc] using e

/-- The dotted cups of the digon `1`, `r` and their inverse. -/
theorem exists_digonCup_inverse (h : r + 1 ≤ n) :
    ∃ χ : ℕ → FoamCell k,
      (∀ l, χ l ∈ foamCells k n (some (eraseZeros (L ++ [0, r + 1] ++ R)))
        (fRung L 0 r 1 ++ eRung L 0 r 1) []) ∧
      χ r = capFEFoam k L 0 r R ∧
      FoamEq k n (some (eraseZeros (L ++ [0, r + 1] ++ R))) (fRung L 0 r 1 ++ eRung L 0 r 1)
        (fRung L 0 r 1 ++ eRung L 0 r 1)
        (∑ l ∈ Finset.range (r + 1), χ l * (((-1 : k) ^ r) •
          (cupFEFoam k L 0 r R * whisk k (fRung L 0 r 1) [] (dotFoam k L 0 r R) ^ l))) 1 ∧
      ∀ p < r + 1, ∀ l' < r + 1, FoamEq k n (some (eraseZeros (L ++ [0, r + 1] ++ R))) [] []
        ((((-1 : k) ^ r) •
          (cupFEFoam k L 0 r R * whisk k (fRung L 0 r 1) [] (dotFoam k L 0 r R) ^ l')) * χ p)
        (if l' = p then 1 else 0) := by
  have ho : eraseZeros (L ++ [0, r + 1] ++ R) = eraseZeros (L ++ [0] ++ [1 + r] ++ R) := by
    simp [Nat.add_comm 1 r]
  have hxw : fRung L 0 r 1 ++ eRung L 0 r 1 =
      mergeWord (L ++ [0]) 1 r ++ splitWord (L ++ [0]) 1 r := by
    simp [eRung, fRung, mergeWord, splitWord]
  have hdot : whisk k (fRung L 0 r 1) [] (dotFoam k L 0 r R) =
      whisk k (mergeWord (L ++ [0]) 1 r) (splitWord (L ++ [0]) 1 r)
        (pieceCell k (L ++ [0]) (.dot 1 0) (r :: R)) := by
    simp [dotFoam, placed, fRung, mergeWord, splitWord, whisk_whisk]
  have hcap : capFEFoam k L 0 r R = pieceCell k (L ++ [0]) (.cap 1 r) R := by
    simp [capFEFoam, placed, pieceCell, FoamPiece.labels]
  have hcup : cupFEFoam k L 0 r R = pieceCell k (L ++ [0]) (.cup 1 r) R := by
    simp [cupFEFoam, placed, pieceCell, FoamPiece.labels]
  have mC := capFEFoam_mem (k := k) (n := n) L 0 r R (by omega) h
  have mU := cupFEFoam_mem (k := k) (n := n) L 0 r R (by omega) h
  have mD : ∀ l, whisk k (fRung L 0 r 1) [] (dotFoam k L 0 r R) ^ l ∈
      foamCells k n (some (eraseZeros (L ++ [0, r + 1] ++ R)))
        (fRung L 0 r 1 ++ eRung L 0 r 1) (fRung L 0 r 1 ++ eRung L 0 r 1) := by
    refine fun l => pow_mem_cells ?_ l
    rw [hxw, hdot, ho]
    have hp : pieceCell k (L ++ [0]) (.dot 1 0) (r :: R) ∈
        foamCells k n (some (eraseZeros (L ++ [0] ++ [1, r] ++ R))) [] [] := by
      have e : L ++ [0] ++ [1, r] ++ R = L ++ [0] ++ [1] ++ r :: R := by simp
      rw [e]
      exact pieceCell_dot_mem (k := k) (n := n) (L ++ [0]) 1 0 (r :: R)
    exact whisk_mem _ _ hp (wordAct_splitWord (L ++ [0]) 1 r R) (List.append_nil _ ▸ rfl)
      (List.append_nil _ ▸ rfl)
  let χ : ℕ → FoamCell k := fun l => ((-1 : k) ^ (r + l)) •
    (whisk k (mergeWord (L ++ [0]) 1 r) (splitWord (L ++ [0]) 1 r)
        (facetDecor k (L ++ [0] ++ [1]) r R (elemSymm k r ((r - l : ℕ) : ℤ))) *
      capFEFoam k L 0 r R)
  have mχ : ∀ l, χ l ∈ foamCells k n (some (eraseZeros (L ++ [0, r + 1] ++ R)))
      (fRung L 0 r 1 ++ eRung L 0 r 1) [] := fun l => by
    refine Submodule.smul_mem _ _ (mul_mem_cells ?_ mC)
    rw [hxw, ho]
    have hf := facetDecor_mem (k := k) (n := n) (L ++ [0] ++ [1]) r R
      (elemSymm k r ((r - l : ℕ) : ℤ))
    rw [show L ++ [0] ++ [1] ++ [r] ++ R = L ++ [0] ++ [1, r] ++ R by simp] at hf
    exact whisk_mem _ _ hf (wordAct_splitWord (L ++ [0]) 1 r R) (List.append_nil _ ▸ rfl)
      (List.append_nil _ ▸ rfl)
  have hsum : FoamEq k n (some (eraseZeros (L ++ [0, r + 1] ++ R)))
      (fRung L 0 r 1 ++ eRung L 0 r 1) (fRung L 0 r 1 ++ eRung L 0 r 1)
      (∑ l ∈ Finset.range (r + 1), χ l * (((-1 : k) ^ r) •
        (cupFEFoam k L 0 r R * whisk k (fRung L 0 r 1) [] (dotFoam k L 0 r R) ^ l))) 1 := by
    have e := (digon_eq_sum_right (k := k) (n := n) (L := L ++ [0]) (r := r) (R := R)
      (by omega)).symm
    rw [Fin.sum_univ_eq_sum_range fun j => ((-1 : k) ^ (r - j)) •
      (whisk k (mergeWord (L ++ [0]) 1 r) (splitWord (L ++ [0]) 1 r)
          (facetDecor k (L ++ [0] ++ [1]) r R (elemSymm k r ((j : ℕ) : ℤ))) *
        pieceCell k (L ++ [0]) (.cap 1 r) R * pieceCell k (L ++ [0]) (.cup 1 r) R *
        whisk k (mergeWord (L ++ [0]) 1 r) (splitWord (L ++ [0]) 1 r)
          (pieceCell k (L ++ [0]) (.dot 1 0) (r :: R) ^ (r - j))), ← Finset.sum_range_reflect] at e
    rw [hxw, ho]
    refine (FoamEq.of_eq (Finset.sum_congr rfl fun l hl => ?_)).trans e
    rw [Finset.mem_range] at hl
    simp only [χ, hdot, hcap, hcup, map_pow, smul_mul_smul_comm, mul_assoc,
      show r + 1 - 1 - l = r - l by omega, show r - (r - l) = l by omega]
    congr 1
    rw [← pow_add, show r + l + r = l + 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  refine ⟨χ, mχ, ?_, hsum, fun p hp l' hl' => ?_⟩
  · simp [χ, elemSymm, facetDecor_one, ← two_mul, pow_mul]
  refine FoamEq.dual_of_cups
    (C := fun l => ((-1 : k) ^ r) •
      (cupFEFoam k L 0 r R * whisk k (fRung L 0 r 1) [] (dotFoam k L 0 r R) ^ l))
    (U := fun p => whisk k (fRung L 0 r 1) [] (dotFoam k L 0 r R) ^ (r - p) * capFEFoam k L 0 r R)
    (fun l _ => Submodule.smul_mem _ _ (mul_mem_cells mU (mD l))) (fun l _ => mχ l)
    (fun p _ => mul_mem_cells (mD _) mC) (fun p hp l hl => ?_) (fun p hp => ?_) hsum hl' p hp
  · have e := (cupFE_dot_capFE (k := k) (n := n) L 0 r R (l + (r - p)) h (by omega)).smul
      ((-1 : k) ^ r)
    rw [if_neg (by omega), smul_zero, pow_add] at e
    simpa only [smul_mul_assoc, mul_assoc] using e
  · have e := (cupFE_dot_capFE (k := k) (n := n) L 0 r R (p + (r - p)) h (by omega)).smul
      ((-1 : k) ^ r)
    rw [if_pos (by omega), smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
      pow_add] at e
    simpa only [smul_mul_assoc, mul_assoc] using e

end Digon

section Weight

variable {lam : Fin m → ℤ} {i : Fin (m - 1)} {L R : List ℕ} {r : ℕ}

/-- The inverse of `ρ_{i,λ}` when the right upright of the node is empty. -/
theorem exists_isRhoInverse_right_zero (h : IsBounded n lam) (hi : L.length = i)
    (hd : labels lam = L ++ (r + 1) :: 0 :: R) :
    ∃ φ : ℕ → FoamCell k, IsRhoInverse n k lam i 0 φ (fun _ => 0) ∧
      φ r = cupEFFoam k L r 0 R := by
  obtain ⟨-, ha, hb, -⟩ := toNat_of_cut hi hd
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  have hd₀ : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = ((r + 1 : ℕ) : ℤ) := by
    rw [coroot_of_cut h hi hd]
    simp
  have hEF := wordBounded_EF_of_pos h (i := i) (by omega)
  have hFE : ¬ WordBounded n [((-1 : ℤˣ), i), (1, i)] lam := by
    rw [wordBounded_FE_iff, isBounded_step_iff _ h, Units.val_one]
    omega
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hi hd h (wordBounded_EF_iff.1 hEF).2
  obtain ⟨w₂, -⟩ := rungWord_of_cut (n := n) hi d₁ (wordBounded_EF_iff.1 hEF).2
    (by rwa [(act_neg_act lam).2])
  have ho : weightLabels n lam = some (eraseZeros (L ++ [r + 1, 0] ++ R)) := by
    rw [weightLabels, if_pos h, hd]
    simp
  obtain ⟨φ, hφ, htop, hsum, hdual⟩ :=
    exists_digonCap_inverse (k := k) (n := n) L r R (by omega)
  have hx : rungWord n [(1, i), (-1, i)] lam = eRung L r 0 1 ++ fRung L r 0 1 := by
    rw [rungWord_pair, w₁, w₂]
  refine ⟨φ, isRhoInverse_of_not_FE (by omega) hFE (fun l _ => ?_) ?_ (fun l hl l' hl' => ?_), htop⟩
  · rw [ho, hx]
    exact hφ l
  · simp only [ho, hx, hd₀, Int.toNat_natCast, dottedCapFoam_of_cut hi hd hEF, pow_zero, one_smul]
    exact hsum
  · rw [hd₀, Int.toNat_natCast] at hl hl'
    simp only [ho, dottedCapFoam_of_cut hi hd hEF, pow_zero, one_smul]
    exact hdual l hl l' hl'

/-- The inverse of `ρ_{i,λ}` when the left upright of the node is empty. -/
theorem exists_isRhoInverse_left_zero (h : IsBounded n lam) (hi : L.length = i)
    (hd : labels lam = L ++ 0 :: (r + 1) :: R) :
    ∃ χ : ℕ → FoamCell k, IsRhoInverse n k lam i 0 (fun _ => 0) χ ∧
      χ r = capFEFoam k L 0 r R := by
  obtain ⟨-, ha, hb, -⟩ := toNat_of_cut hi hd
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  have hd₀ : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = -((r + 1 : ℕ) : ℤ) := by
    rw [coroot_of_cut h hi hd]
    simp
  have hFE := wordBounded_FE_of_neg h (i := i) (by omega)
  have hEF : ¬ WordBounded n [((1 : ℤˣ), i), (-1, i)] lam := by
    rw [wordBounded_EF_iff, isBounded_step_iff _ h, Units.val_neg, Units.val_one]
    omega
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hi hd h (wordBounded_FE_iff.1 hFE).2
  obtain ⟨w₂, -⟩ := rungWord_of_cut_neg (n := n) hi d₁ (wordBounded_FE_iff.1 hFE).2
    (by rwa [(act_neg_act lam).1])
  have ho : weightLabels n lam = some (eraseZeros (L ++ [0, r + 1] ++ R)) := by
    rw [weightLabels, if_pos h, hd]
    simp
  obtain ⟨χ, hχ, htop, hsum, hdual⟩ :=
    exists_digonCup_inverse (k := k) (n := n) L r R (by omega)
  have hy : rungWord n [(-1, i), (1, i)] lam = fRung L 0 r 1 ++ eRung L 0 r 1 := by
    rw [rungWord_pair, w₁, w₂]
  refine ⟨χ, isRhoInverse_of_not_EF (by omega) hEF (fun l _ => ?_) ?_ (fun l hl l' hl' => ?_), htop⟩
  · rw [ho, hy]
    exact hχ l
  · simp only [ho, hy, hd₀, neg_neg, Int.toNat_natCast, dottedCupFoam_of_cut hi hd hFE]
    exact hsum
  · rw [hd₀, neg_neg, Int.toNat_natCast] at hl hl'
    simp only [ho, dottedCupFoam_of_cut hi hd hFE]
    exact hdual l hl l' hl'

end Weight

end FoamCat
