import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.MonomialFrame

/-!
# The vertex functions of a triangle and of its dual in the degeneration

Take the standard flag, the flag of a matrix of monomials and the opposite flag.  As `t` tends to
zero their vertex functions are led by `t` to the power of the Monge gaps of the exponents, and
those of the triangle made of the dual of the second flag, the standard and the opposite flag by
the inverse powers.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.mongeGap`: the gap of the inequality at a small square.

## Main statements

* `GarsideBaxter.DonaldsonThomas.leads_vertexCoordinate`,
  `GarsideBaxter.DonaldsonThomas.eventually_isGenericTriple`: the triangle.
* `GarsideBaxter.DonaldsonThomas.leads_abs_vertexCoordinate_dual`: the dual triangle.
-/

open Filter Topology Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ} {g : ℝ → GL (Fin m) ℝ} {φ : ℕ → ℕ → ℤ} {s : ℕ → ℝ}

/-- The gap of the Monge inequality at the square with the corner `(r, l)`. -/
def mongeGap (φ : ℕ → ℕ → ℤ) (r l : ℕ) : ℤ :=
  φ r (l + 1) + φ (r + 1) l - φ r l - φ (r + 1) (l + 1)

/-- The frame of the opposite flag. -/
noncomputable def oppositeFrame (m : ℕ) : GL (Fin m) ℝ :=
  permGL Fin.revPerm

/-- The matrix of the opposite frame. -/
theorem oppositeFrame_coe :
    (oppositeFrame m : Matrix (Fin m) (Fin m) ℝ) =
      (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev := by
  rw [oppositeFrame, ← one_mul (permGL Fin.revPerm), mul_permGL, Units.val_one]
  rfl

/-- A minor of the triangle. -/
theorem leads_wedgeMinor (hg : ∀ᶠ t in 𝓝[>] 0, (g t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix φ s t) {a b c : ℕ} (h : a + b + c = m) (hφ : IsMonge m b φ) :
    Leads (fun t => wedgeMinor (colFrames ![1, g t, oppositeFrame m]) ![a, b, c])
      (∑ l ∈ Finset.range b, φ (a + l) l)
      (segmentSign m (a + b) * ∏ l ∈ Finset.range b, s (a + l)) := by
  refine (leads_frameMinor s h hφ).congr' (hg.mono fun t ht => ?_)
  simp only
  rw [wedgeMinor_three _ _ (by simpa using h)]
  simp [ht, oppositeFrame_coe]

/-- The shifts of a triple of weights. -/
theorem shifted_weights (a b c : ℕ) :
    let w : Fin 3 → ℕ := ![a + 1, b + 1, c + 1]
    let e : Fin 3 → Fin 3 → ℕ := fun i => Pi.single i 1
    w - e 0 + e 1 = ![a, b + 2, c + 1] ∧ w - e 1 + e 2 = ![a + 1, b, c + 2] ∧
      w - e 2 + e 0 = ![a + 2, b + 1, c] ∧ w + e 0 - e 1 = ![a + 2, b, c + 1] ∧
      w + e 1 - e 2 = ![a + 1, b + 2, c] ∧ w + e 2 - e 0 = ![a, b + 1, c + 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [Matrix.vecHead, Matrix.vecTail]

/-- **The vertex functions of the triangle.** -/
theorem leads_vertexCoordinate (hg : ∀ᶠ t in 𝓝[>] 0, (g t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix φ s t) (hφ : IsMonge m m φ) (hs : ∀ r, s r ≠ 0) {a b c : ℕ}
    (h : a + b + c + 3 = m) :
    Leads (fun t => vertexCoordinate
        (fun i => ((![1, g t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m))
        ![a + 1, b + 1, c + 1])
      (mongeGap φ (a + b + 1) b) 1 := by
  simp only [vertexCoordinate_mk, vertexXRatio]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shifted_weights a b c
  simp only [h1, h2, h3, h4, h5, h6]
  have hne : ∀ n u : ℕ, segmentSign m n * ∏ l ∈ Finset.range u, s (n - u + l) ≠ 0 := fun n u =>
    mul_ne_zero (segmentSign_ne_zero m n) (Finset.prod_ne_zero_iff.2 fun l _ => hs _)
  have hlead : ∀ a' b' c' : ℕ, a' + b' + c' = m → Leads
      (fun t => wedgeMinor (colFrames ![1, g t, oppositeFrame m]) ![a', b', c'])
      (∑ l ∈ Finset.range b', φ (a' + l) l)
      (segmentSign m (a' + b') * ∏ l ∈ Finset.range b', s (a' + l)) :=
    fun a' b' c' h' => leads_wedgeMinor hg h' (hφ.mono (by omega))
  have hs' : ∀ a' b' : ℕ,
      segmentSign m (a' + b') * ∏ l ∈ Finset.range b', s (a' + l) ≠ 0 := fun a' b' => by
    simpa using hne (a' + b') b'
  have H := Leads.div
    (((hlead a (b + 2) (c + 1) (by omega)).mul (hlead (a + 1) b (c + 2) (by omega))).mul
      (hlead (a + 2) (b + 1) c (by omega)))
    (((hlead (a + 2) b (c + 1) (by omega)).mul (hlead (a + 1) (b + 2) c (by omega))).mul
      (hlead a (b + 1) (c + 2) (by omega)))
    (mul_ne_zero (mul_ne_zero (hs' _ _) (hs' _ _)) (hs' _ _))
  refine Eq.mp (congrArg₂ (fun e k => Leads _ e k) ?_ ?_) H
  · simp only [Finset.sum_range_succ, mongeGap]
    ring_nf
  · rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (hs' _ _) (hs' _ _)) (hs' _ _))]
    simp only [Finset.prod_range_succ]
    ring_nf

/-- The three flags are generic for small `t`. -/
theorem eventually_isGenericTriple (hg : ∀ᶠ t in 𝓝[>] 0, (g t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix φ s t) (hφ : IsMonge m m φ) (hs : ∀ r, s r ≠ 0) :
    ∀ᶠ t in 𝓝[>] 0, IsGenericTriple
      fun i => ((![1, g t, oppositeFrame m] i : GL (Fin m) ℝ) : Flag ℝ m) := by
  have h : ∀ a : Fin 3 → Fin (m + 1), (a 0 : ℕ) + a 1 + a 2 = m → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      wedgeMinor (colFrames ![1, g t, oppositeFrame m]) ![(a 0 : ℕ), a 1, a 2] ≠ 0 :=
    fun a ha => (leads_wedgeMinor hg ha (hφ.mono (a 1).is_le)).eventually_ne_zero
      (mul_ne_zero (segmentSign_ne_zero _ _) (Finset.prod_ne_zero_iff.2 fun l _ => hs _))
  have hall : ∀ a : Fin 3 → Fin (m + 1), ∀ᶠ t in 𝓝[>] (0 : ℝ), (a 0 : ℕ) + a 1 + a 2 = m →
      wedgeMinor (colFrames ![1, g t, oppositeFrame m]) ![(a 0 : ℕ), a 1, a 2] ≠ 0 := fun a =>
    (Classical.em ((a 0 : ℕ) + a 1 + a 2 = m)).elim (fun ha => (h a ha).mono fun t ht _ => ht)
      fun ha => Eventually.of_forall fun t hsum => absurd hsum ha
  filter_upwards [eventually_all.2 hall] with t ht
  refine (isGenericTriple_mk_iff _).2 fun a ha => ?_
  rw [Fin.sum_univ_three] at ha
  have := ht (fun i => ⟨a i, by fin_cases i <;> simp <;> omega⟩) ha
  rwa [show ![a 0, a 1, a 2] = a by funext i; fin_cases i <;> rfl] at this

/-- The columns that lead the minor of the dual triangle. -/
noncomputable def dualPerm (m : ℕ) (a b : ℕ) (h : a + b ≤ m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective
    (fun i => if h1 : (i : ℕ) < a then ⟨m - 1 - i, by omega⟩
      else if h2 : (i : ℕ) < a + b then ⟨i - a, by omega⟩
      else ⟨b + (m - 1 - i), by omega⟩)
    (Finite.injective_iff_bijective.1 fun i j hij => by
      have := i.isLt
      have := j.isLt
      split_ifs at hij <;> simp only [Fin.ext_iff] at hij ⊢ <;> omega)

/-- The values of `dualPerm`. -/
theorem dualPerm_apply {a b : ℕ} (h : a + b ≤ m) (i : Fin m) :
    ((dualPerm m a b h i : Fin m) : ℕ) = if (i : ℕ) < a then m - 1 - i
      else if (i : ℕ) < a + b then i - a else b + (m - 1 - i) := by
  rw [dualPerm, Equiv.ofBijective_apply]
  split_ifs <;> rfl

/-- **A minor of the dual of a frame of monomials against the standard and the opposite frame**,
times the determinant of the frame. -/
theorem leads_abs_dualMinor (hg : ∀ᶠ t in 𝓝[>] 0, (g t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix φ s t) (hφ : IsMonge m m φ) (hs : ∀ r, |s r| = 1) {a b c : ℕ}
    (h : a + b + c = m) :
    Leads (fun t => |(g t : Matrix (Fin m) (Fin m) ℝ).det * wedgeMinor
        (colFrames ![contragredientGL (g t) * oppositeFrame m, 1, oppositeFrame m]) ![a, b, c]|)
      ((∑ l ∈ Finset.range b, φ l l) + ∑ q ∈ Finset.range c, φ (m - 1 - q) (b + c - 1 - q))
      1 := by
  set N : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t =>
    (rowsMatrix (prefixCols ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) a ++
      (prefixCols (monomialMatrix φ s t)ᵀ b ++
        prefixCols ((monomialMatrix φ s t)ᵀ.submatrix id Fin.rev) c)))ᵀ with hN
  set row : ℕ → ℕ := fun i => if i < a + b then i - a else m - 1 - (i - a - b) with hrow
  set p : Fin m → Fin m → Prop := fun r i => a ≤ (i : ℕ) ∨ r = dualPerm m a b (by omega) i
  set e : Fin m → Fin m → ℤ := fun r i => if a ≤ (i : ℕ) then φ (row i) r else 0 with he
  set κ : Fin m → Fin m → ℝ := fun _ i => if a ≤ (i : ℕ) then s (row i) else 1 with hκ
  have hentry : ∀ t (r i : Fin m), N t r i = if a ≤ (i : ℕ) then s (row i) * t ^ φ (row i) r
      else if r = dualPerm m a b (by omega) i then 1 else 0 := by
    intro t r i
    have hi := i.isLt
    have hσ := dualPerm_apply (show a + b ≤ m by omega) i
    simp only [hN, Matrix.transpose_apply, rowsMatrix, Matrix.of_apply]
    rw [getD_append_three _ _ _ (by omega)]
    split_ifs with h1 h2 h3 <;> try omega
    · rw [colVec, dif_pos (by omega)]
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
      rw [if_pos (Fin.ext (by
        rw [‹r = _›, hσ, if_pos h1, Fin.val_rev]; simp only; omega))]
    · rw [colVec, dif_pos (by omega)]
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
      rw [if_neg fun hr => ‹¬r = _› (Fin.ext (by
        rw [hr, hσ, if_pos h1, Fin.val_rev]; simp only; omega))]
    all_goals rw [colVec, dif_pos (by omega)]
    all_goals simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, monomialMatrix,
      Matrix.of_apply, hrow, Fin.val_rev]
    · simp only [if_pos ‹(i : ℕ) < a + b›]
    · simp only [if_neg ‹¬(i : ℕ) < a + b›]
      rw [show m - ((i : ℕ) - a - b + 1) = m - 1 - (i - a - b) by omega]
  have h₀ : ∀ i, p (dualPerm m a b (by omega) i) i := fun i => Or.inr rfl
  have hl := leads_det p e κ (dualPerm m a b (by omega)) h₀ ?_ N ?_ ?_
  · have hdet : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(N t).det| = |(g t : Matrix (Fin m) (Fin m) ℝ).det *
        wedgeMinor (colFrames ![contragredientGL (g t) * oppositeFrame m, 1, oppositeFrame m])
          ![a, b, c]| := by
      filter_upwards [hg] with t ht
      set A : GL (Fin m) ℝ := (contragredientGL (g t))⁻¹ with hA
      have hAc : (A : Matrix (Fin m) (Fin m) ℝ) = (monomialMatrix φ s t)ᵀ := by
        rw [← ht]; rfl
      rw [← Matrix.det_transpose (g t : Matrix (Fin m) (Fin m) ℝ), ht, ← hAc,
        ← wedgeMinor_mul_left, wedgeMinor_three _ _ (by simpa using h), hN, Matrix.det_transpose]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hA,
        inv_mul_cancel_left, mul_one, oppositeFrame_coe]
      rw [Units.val_mul, oppositeFrame_coe, ← hA, hAc,
        show (monomialMatrix φ s t)ᵀ * (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev =
          (monomialMatrix φ s t)ᵀ.submatrix id Fin.rev by
            ext i j; simp [Matrix.mul_apply, Matrix.one_apply]]
      rfl
    refine Eq.mp (congrArg₂ (fun e k => Leads _ e k) ?_ ?_) (hl.abs.congr' hdet)
    · have : ∀ i : Fin m, e (dualPerm m a b (by omega) i) i = (fun k : ℕ => if a ≤ k then
          φ (row k) (if k < a + b then k - a else b + (m - 1 - k)) else 0) i := fun i => by
        simp only [he]
        split_ifs with h1 h2
        · rw [dualPerm_apply, if_neg (by omega), if_pos h2]
        · rw [dualPerm_apply, if_neg (by omega), if_neg h2]
        · rfl
      rw [Finset.sum_congr rfl fun i _ => this i, Fin.sum_univ_eq_sum_range
        (fun k : ℕ => if a ≤ k then φ (row k) (if k < a + b then k - a else b + (m - 1 - k))
          else 0)]
      conv_lhs => rw [show Finset.range m = Finset.range (a + b + c) by rw [h]]
      rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_eq_zero fun k hk => if_neg (by
        have := Finset.mem_range.1 hk; omega), zero_add]
      congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_ <;>
        have := Finset.mem_range.1 hk <;> simp only [hrow]
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        congr 1 <;> omega
    · rw [abs_mul, Finset.abs_prod, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (Units.isUnit _),
        Int.cast_one, one_mul]
      exact Finset.prod_eq_one fun i _ => by simp only [hκ]; split <;> simp [hs]
  · intro σ hσ i j hij hj hlt hlt' _
    have hmov : ∀ k, σ k ≠ dualPerm m a b (by omega) k → a ≤ (k : ℕ) := fun k hk =>
      (hσ k).resolve_right hk
    have hi := hmov i hlt.ne'
    have hj' := hmov j (hj ▸ hlt'.ne)
    refine ⟨Or.inl hj', ?_⟩
    simp only [he, if_pos hi, if_pos hj', hj]
    rw [Fin.lt_def] at hlt
    have hlast := hlt'
    rw [Fin.lt_def, dualPerm_apply, dualPerm_apply] at hlast
    have := j.isLt
    have hrows : row i < row j := by
      simp only [hrow]
      split_ifs at hlast ⊢ <;> omega
    linarith [hφ (row i) (row j) (dualPerm m a b (by omega) i) (σ i) hrows
      (by simp only [hrow]; split_ifs <;> omega) hlt (σ i).isLt]
  · intro t _ r i hp
    rw [hentry]
    simp only [he, hκ]
    split_ifs with h1 h2
    · rfl
    · simp
    · exact absurd (hp.resolve_left h1) h2
  · intro t _ r i hp
    rw [not_or] at hp
    rw [hentry, if_neg hp.1, if_neg hp.2]

/-- **The vertex functions of the dual triangle.** -/
theorem leads_abs_vertexCoordinate_dual (hg : ∀ᶠ t in 𝓝[>] 0,
      (g t : Matrix (Fin m) (Fin m) ℝ) = monomialMatrix φ s t)
    (hφ : IsMonge m m φ) (hs : ∀ r, |s r| = 1) {a b c : ℕ} (h : a + b + c + 3 = m) :
    Leads (fun t => |vertexCoordinate (fun i =>
        ((![contragredientGL (g t) * oppositeFrame m, 1, oppositeFrame m] i : GL (Fin m) ℝ) :
          Flag ℝ m)) ![a + 1, b + 1, c + 1]|)
      (-mongeGap φ (a + b + 1) b) 1 := by
  simp only [vertexCoordinate_mk, vertexXRatio]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shifted_weights a b c
  simp only [h1, h2, h3, h4, h5, h6]
  set G : ℕ → ℕ → ℤ := fun b c => ∑ q ∈ Finset.range c, φ (m - 1 - q) (b + c - 1 - q) with hG
  have hstep : ∀ b c, G b (c + 1) = G (b + 1) c + φ (m - 1 - c) b := fun b c => by
    simp only [hG]
    rw [Finset.sum_range_succ, show b + (c + 1) - 1 - c = b by omega]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [show b + (c + 1) - 1 = b + 1 + c - 1 by omega]
  have hlead := fun a' b' c' (h' : a' + b' + c' = m) => leads_abs_dualMinor hg hφ hs h'
  have H := Leads.div
    (((hlead a (b + 2) (c + 1) (by omega)).mul (hlead (a + 1) b (c + 2) (by omega))).mul
      (hlead (a + 2) (b + 1) c (by omega)))
    (((hlead (a + 2) b (c + 1) (by omega)).mul (hlead (a + 1) (b + 2) c (by omega))).mul
      (hlead a (b + 1) (c + 2) (by omega)))
    (by norm_num)
  refine Eq.mp (congrArg₂ (fun e k => Leads _ e k) ?_ ?_) (H.congr' ?_)
  · simp only [← show ∀ b c, G b c = ∑ q ∈ Finset.range c, φ (m - 1 - q) (b + c - 1 - q) from
      fun _ _ => rfl, hstep, mongeGap, Finset.sum_range_succ]
    rw [show m - 1 - c = a + b + 1 + 1 by omega, show m - 1 - (c + 1) = a + b + 1 by omega]
    ring_nf
  · norm_num
  · filter_upwards [hg] with t _
    have hd : |(g t : Matrix (Fin m) (Fin m) ℝ).det| ≠ 0 :=
      abs_ne_zero.2 ((Matrix.isUnit_iff_isUnit_det _).1 (g t).isUnit).ne_zero
    simp only [abs_mul, abs_div]
    generalize |(g t : Matrix (Fin m) (Fin m) ℝ).det| = D at hd ⊢
    field_simp

end GarsideBaxter.DonaldsonThomas
