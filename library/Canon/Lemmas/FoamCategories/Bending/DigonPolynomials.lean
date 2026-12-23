/-
The nilHecke relation of a digon with an edge of label 1.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister

/-!
# Digons with an edge of label `1`

For a digon with edges `r` and `1` the box of the thick nilHecke relation is a row or a column:
the Schur functions are the powers of the dot and the elementary symmetric functions.

* `FoamCat.facetDecor_X_pow`: powers of the dot.
* `FoamCat.columnSchur_oneVariable`: a Schur function in one variable is a power of it.
* `FoamCat.digon_eq_sum_left`, `FoamCat.digon_eq_sum_right`: the identity of the digon.
* `FoamCat.blister_top_left`, `FoamCat.blister_top_right`: the blisters with the highest dot.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A power of the first elementary function on a `1`-facet is a power of the dot. -/
theorem facetDecor_X_pow (L R : List ℕ) (j : ℕ) :
    facetDecor k L 1 R (MvPolynomial.X 0 ^ j) = pieceCell k L (.dot 1 0) R ^ j := by
  rcases subsingleton_or_nontrivial k with h | h
  · have : Subsingleton (FoamCell k) := Module.subsingleton k _
    exact Subsingleton.elim _ _
  classical
  simp [facetDecor, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
    List.finRange_succ]

/-- The elementary symmetric functions in one variable. -/
theorem elemSymm_one (z : ℤ) :
    elemSymm k 1 z = if z = 0 then 1 else if z = 1 then MvPolynomial.X 0 else 0 := by
  unfold elemSymm
  split_ifs <;> first | rfl | omega | (congr 1; exact Subsingleton.elim _ _)

/-- A Schur function in one variable with `α` columns of length `1` is the power `α`. -/
theorem columnSchur_oneVariable {r α : ℕ} (hα : α ≤ r) (c : Fin r → ℕ)
    (hc : ∀ i : Fin r, c i = if (i : ℕ) < α then 1 else 0) :
    columnSchur k 1 c = MvPolynomial.X 0 ^ α := by
  classical
  rw [columnSchur, Matrix.det_apply, Finset.sum_eq_single 1]
  · have hdiag : ∀ i : Fin r, elemSymm k 1 ((c i : ℤ) - (i : ℕ) + (i : ℕ)) =
        if (i : ℕ) < α then MvPolynomial.X 0 else 1 := fun i => by
      rw [sub_add_cancel, hc, elemSymm_one]
      split_ifs <;> simp_all
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, Matrix.of_apply, hdiag,
      Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    congr 1
    rw [Fin.card_filter_val_lt, min_eq_right hα]
  · intro σ _ hσ
    by_contra hne
    have hfac : ∀ i, elemSymm k 1 ((c (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)) ≠ 0 := fun i h0 =>
      hne (by rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0), smul_zero])
    have hin : ∀ i, ((σ i : ℕ) < α → (i : ℕ) ≤ σ i) ∧
        (α ≤ (σ i : ℕ) → (σ i : ℕ) ≤ i) := fun i => by
      have h := hfac i
      rw [elemSymm_one, hc] at h
      split_ifs at h with h₁ h₂ h₃ h₄ <;> first | exact absurd rfl h | constructor <;> omega
    apply hσ
    have low : ∀ v : ℕ, ∀ i, (σ i : ℕ) = v → v < α → σ i = i := by
      intro v
      induction v using Nat.strong_induction_on with
      | _ v ih =>
        intro i hi hv
        by_contra hne'
        have hlt : (i : ℕ) < v := lt_of_le_of_ne (hi ▸ (hin i).1 (hi ▸ hv))
          fun e => hne' (Fin.ext (hi.trans e.symm))
        obtain ⟨i', hi'⟩ := σ.surjective i
        have := ih i hlt i' (by rw [hi']) (by omega)
        rw [hi'] at this
        exact hne' (this ▸ hi')
    have high : ∀ d : ℕ, ∀ i, r - (σ i : ℕ) = d → α ≤ (σ i : ℕ) → σ i = i := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i hi hv
        by_contra hne'
        have hlt : (σ i : ℕ) < i :=
          lt_of_le_of_ne ((hin i).2 hv) fun e => hne' (Fin.ext e)
        obtain ⟨i', hi'⟩ := σ.surjective i
        have := ih (r - (i : ℕ)) (by omega) i' (by rw [hi']) (by rw [hi']; omega)
        rw [hi'] at this
        exact hne' (this ▸ hi')
    refine Equiv.ext fun i => ?_
    rcases Nat.lt_or_ge (σ i : ℕ) α with h | h
    · simpa using low _ i rfl h
    · simpa using high _ i rfl h
  · simp

variable (L : List ℕ) (r : ℕ) (R : List ℕ)

/-- The box with one row. -/
theorem boxSum_one_left (f : MvPolynomial (Fin 1) k → MvPolynomial (Fin r) k → FoamCell k) :
    boxSum k 1 r f = ∑ j : Fin (r + 1), ((-1 : k) ^ (r - (j : ℕ))) •
      f (MvPolynomial.X 0 ^ (j : ℕ)) (elemSymm k r ((r - (j : ℕ) : ℕ) : ℤ)) := by
  classical
  have hbox : boxPartitions 1 r = Finset.univ := by
    refine Finset.filter_true_of_mem fun α _ i j _ => ?_
    rw [Subsingleton.elim i j]
  rw [boxSum, hbox, ← (Equiv.funUnique (Fin 1) (Fin (r + 1))).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [columnSchur_one, columnSchur_oneVariable (α := (j : ℕ)) (by omega) _ fun i => ?_]
  · simp
  · simp only [colLengths, Equiv.funUnique_symm_apply, uniqueElim_const]
    split_ifs with h <;> simp [h]

/-- The partitions with one column, by their length. -/
def oneColumn (r : ℕ) (m : Fin (r + 1)) : Fin r → Fin (1 + 1) :=
  fun i => if (i : ℕ) < m then 1 else 0

/-- The box with one column. -/
theorem boxSum_one_right (f : MvPolynomial (Fin r) k → MvPolynomial (Fin 1) k → FoamCell k) :
    boxSum k r 1 f = ∑ m : Fin (r + 1), ((-1 : k) ^ (r - (m : ℕ))) •
      f (elemSymm k r ((m : ℕ) : ℤ)) (MvPolynomial.X 0 ^ (r - (m : ℕ))) := by
  classical
  have hbox : boxPartitions r 1 = Finset.univ.image (oneColumn r) := by
    ext α
    simp only [boxPartitions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hα
      refine ⟨⟨(Finset.univ.filter fun i => α i = 1).card, Nat.lt_succ_of_le ?_⟩, ?_⟩
      · exact (Finset.card_le_univ _).trans (by simp)
      · funext i
        by_cases hi : α i = 1
        · have : (i : ℕ) < (Finset.univ.filter fun j => α j = 1).card := by
            refine Nat.lt_of_succ_le (le_trans (le_of_eq (Fin.card_Iic i).symm)
              (Finset.card_le_card fun j hj => ?_))
            have hji := hα j i (Finset.mem_Iic.1 hj)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [Fin.ext_iff, Fin.val_one] at hi hji ⊢
            omega
          simp [oneColumn, this, hi]
        · have : ¬ (i : ℕ) < (Finset.univ.filter fun j => α j = 1).card := by
            refine Nat.not_lt.2 ((Finset.card_le_card (t := Finset.Iio i) fun j hj => ?_).trans
              (le_of_eq (Fin.card_Iio i)))
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine Finset.mem_Iio.2 (not_le.1 fun hle => hi ?_)
            have hji := hα i j hle
            simp only [Fin.ext_iff, Fin.val_one] at hj hji ⊢
            omega
          rw [oneColumn, if_neg this]
          simp only [Fin.ext_iff, Fin.val_one, Fin.val_zero] at hi ⊢
          omega
    · rintro ⟨m, rfl⟩ i j hij
      simp only [oneColumn]
      split_ifs <;> simp_all only [Fin.le_def, Fin.val_one, Fin.val_zero] <;> omega
  have hinj : Function.Injective (oneColumn r) := fun m m' h => by
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := congrFun h ⟨m, by omega⟩
      simp [oneColumn, hlt] at this
    · have := congrFun h ⟨m', by omega⟩
      simp [oneColumn, hlt] at this
  have hsum : ∀ m : Fin (r + 1), ∑ i, ((oneColumn r m i : Fin (1 + 1)) : ℕ) = m := fun m => by
    simp only [oneColumn, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ m.2)]
    simp
  rw [boxSum, hbox, Finset.sum_image fun x _ y _ h => hinj h]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : ((colLengths (fun i => ((oneColumn r m i : Fin (1 + 1)) : ℕ)) 1 0 : ℕ)) = m := by
    rw [colLengths]
    simp only [oneColumn, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
    rw [Finset.filter_congr (q := fun i : Fin r => (i : ℕ) < m) fun i _ => by
      split_ifs <;> simp [*], Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ m.2)]
  rw [hsum, mul_one, columnSchur_one, hm,
    columnSchur_oneVariable (α := r - (m : ℕ)) (Nat.sub_le _ _) _ fun i => ?_]
  simp only [oneColumn, apply_ite Fin.val, Fin.val_one, Fin.val_zero, Fin.val_rev]
  split_ifs <;> omega

variable {L r R}

/-- The identity of the digon with the edges `r` and `1`. -/
theorem digon_eq_sum_left (h : r + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1] ++ R)))
      (mergeWord L r 1 ++ splitWord L r 1) (mergeWord L r 1 ++ splitWord L r 1) 1
      (∑ j : Fin (r + 1), ((-1 : k) ^ (r - (j : ℕ))) •
        (whisk k (mergeWord L r 1) (splitWord L r 1)
            (pieceCell k (L ++ [r]) (.dot 1 0) R ^ (j : ℕ)) *
          pieceCell k L (.cap r 1) R * pieceCell k L (.cup r 1) R *
          whisk k (mergeWord L r 1) (splitWord L r 1)
            (facetDecor k L r (1 :: R) (elemSymm k r ((r - (j : ℕ) : ℕ) : ℤ))))) := by
  have hcup := pieceCell_cup_mem (k := k) (n := n) L r 1 R h
  have hcap := pieceCell_cap_mem (k := k) (n := n) L r 1 R h
  have hdec : ∀ {m : FoamCell k}, m ∈ foamCells k n (some (eraseZeros (L ++ [r, 1] ++ R))) [] [] →
      whisk k (mergeWord L r 1) (splitWord L r 1) m ∈
        foamCells k n (some (eraseZeros (L ++ [r + 1] ++ R)))
          (mergeWord L r 1 ++ splitWord L r 1) (mergeWord L r 1 ++ splitWord L r 1) :=
    fun hm => whisk_mem _ _ hm (wordAct_splitWord L r 1 R) (by simp) (by simp)
  refine FoamEq.of_rel_sub ?_ (one_mem_cells _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (mul_mem_cells (hdec ?_) hcap) hcup)
      (hdec ?_)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inr (.inr (.inl ⟨L, r, 1, R, rfl, rfl, rfl, ?_⟩))))
    simp [boxSum_one_left, placed, facetDecor_X_pow]
  · exact pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [r]) 1 0 R) _
  · simpa using facetDecor_mem (k := k) (n := n) L r (1 :: R)
      (elemSymm k r ((r - (j : ℕ) : ℕ) : ℤ))

/-- The identity of the digon with the edges `1` and `r`. -/
theorem digon_eq_sum_right (h : 1 + r ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R)))
      (mergeWord L 1 r ++ splitWord L 1 r) (mergeWord L 1 r ++ splitWord L 1 r) 1
      (∑ m : Fin (r + 1), ((-1 : k) ^ (r - (m : ℕ))) •
        (whisk k (mergeWord L 1 r) (splitWord L 1 r)
            (facetDecor k (L ++ [1]) r R (elemSymm k r ((m : ℕ) : ℤ))) *
          pieceCell k L (.cap 1 r) R * pieceCell k L (.cup 1 r) R *
          whisk k (mergeWord L 1 r) (splitWord L 1 r)
            (pieceCell k L (.dot 1 0) (r :: R) ^ (r - (m : ℕ))))) := by
  have hcup := pieceCell_cup_mem (k := k) (n := n) L 1 r R h
  have hcap := pieceCell_cap_mem (k := k) (n := n) L 1 r R h
  have hdec : ∀ {m : FoamCell k}, m ∈ foamCells k n (some (eraseZeros (L ++ [1, r] ++ R))) [] [] →
      whisk k (mergeWord L 1 r) (splitWord L 1 r) m ∈
        foamCells k n (some (eraseZeros (L ++ [1 + r] ++ R)))
          (mergeWord L 1 r ++ splitWord L 1 r) (mergeWord L 1 r ++ splitWord L 1 r) :=
    fun hm => whisk_mem _ _ hm (wordAct_splitWord L 1 r R) (by simp) (by simp)
  refine FoamEq.of_rel_sub ?_ (one_mem_cells _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (mul_mem_cells (hdec ?_) hcap) hcup)
      (hdec ?_)))
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inr (.inr (.inl ⟨L, 1, r, R, rfl, rfl, rfl, ?_⟩))))
    rw [boxSum_one_right]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [facetDecor_X_pow]
    simp [placed]
  · have hf := facetDecor_mem (k := k) (n := n) (L ++ [1]) r R (elemSymm k r ((j : ℕ) : ℤ))
    rwa [show L ++ [1] ++ [r] ++ R = L ++ [1, r] ++ R by simp] at hf
  · exact pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) L 1 0 (r :: R)) _

/-- The digon `r`, `1` with `r` dots on the edge `1` is the facet. -/
theorem blister_top_left (h : r + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [r + 1] ++ R))) [] []
      (pieceCell k L (.cup r 1) R *
        whisk k (mergeWord L r 1) (splitWord L r 1) (pieceCell k (L ++ [r]) (.dot 1 0) R ^ r) *
        pieceCell k L (.cap r 1) R) 1 := by
  refine (FoamEq.of_rel_sub ?_ (one_mem_cells _ _) (mul_mem_cells (mul_mem_cells
    (pieceCell_cup_mem L r 1 R h) (whisk_mem _ _ (pow_mem_cells
      (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [r]) 1 0 R) _)
      (wordAct_splitWord L r 1 R) (by simp) (by simp))) (pieceCell_cap_mem L r 1 R h))).symm
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inr (.inl (.inr (.inl
    ⟨L, r, R, fun _ => 0, antitone_const, rfl, rfl, rfl, ?_⟩)))))
  simp [placed, facetDecor_X_pow]

/-- The digon `1`, `r` with `r` dots on the edge `1` is the facet, up to the sign `(-1)^r`. -/
theorem blister_top_right (h : 1 + r ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R))) [] []
      (pieceCell k L (.cup 1 r) R *
        whisk k (mergeWord L 1 r) (splitWord L 1 r) (pieceCell k L (.dot 1 0) (r :: R) ^ r) *
        pieceCell k L (.cap 1 r) R) (((-1 : k) ^ r) • 1) := by
  have hr : r + 1 ≤ n := by omega
  have hd₁ := pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) L 1 0 (r :: R) :
    pieceCell k L (.dot 1 0) (r :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [1, r] ++ R))) [] []) r
  have hd₂ := pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [r]) 1 0 R :
    pieceCell k (L ++ [r]) (.dot 1 0) R ∈
      foamCells k n (some (eraseZeros (L ++ [r, 1] ++ R))) [] []) r
  have m₁ := mul_mem_cells (mul_mem_cells (pieceCell_cup_mem (k := k) L 1 r R h)
    (whisk_mem (X := mergeWord L 1 r ++ splitWord L 1 r) (Y := mergeWord L 1 r ++ splitWord L 1 r)
      (mergeWord L 1 r) (splitWord L 1 r) hd₁ (wordAct_splitWord L 1 r R) (by simp) (by simp)))
    (pieceCell_cap_mem L 1 r R h)
  have m₂ := mul_mem_cells (mul_mem_cells (pieceCell_cup_mem (k := k) L r 1 R hr)
    (whisk_mem (X := mergeWord L r 1 ++ splitWord L r 1) (Y := mergeWord L r 1 ++ splitWord L r 1)
      (mergeWord L r 1) (splitWord L r 1) hd₂ (wordAct_splitWord L r 1 R) (by simp) (by simp)))
    (pieceCell_cap_mem L r 1 R hr)
  simp only [Nat.add_comm r 1] at m₂
  have e : FoamEq k n (some (eraseZeros (L ++ [1 + r] ++ R))) [] []
      (pieceCell k L (.cup 1 r) R *
        whisk k (mergeWord L 1 r) (splitWord L 1 r) (pieceCell k L (.dot 1 0) (r :: R) ^ r) *
        pieceCell k L (.cap 1 r) R)
      (((-1 : k) ^ r) • (pieceCell k L (.cup r 1) R *
        whisk k (mergeWord L r 1) (splitWord L r 1) (pieceCell k (L ++ [r]) (.dot 1 0) R ^ r) *
        pieceCell k L (.cap r 1) R)) := by
    refine FoamEq.of_rel_sub ?_ m₁ (Submodule.smul_mem _ _ m₂)
    simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inr (.inl (.inr (.inr ⟨L, r, 1, R, 1, MvPolynomial.X 0 ^ r,
      ⟨0, by simp⟩, ⟨Finsupp.single 0 r, by rw [MvPolynomial.X_pow_eq_monomial]⟩,
      by rw [Nat.add_comm r 1], rfl, rfl, ?_⟩)))))
    simp [placed, facetDecor_X_pow]
  have h₀ := (blister_top_left (k := k) (L := L) (R := R) hr).smul ((-1 : k) ^ r)
  simp only [Nat.add_comm r 1] at h₀
  exact e.trans h₀

end FoamCat
