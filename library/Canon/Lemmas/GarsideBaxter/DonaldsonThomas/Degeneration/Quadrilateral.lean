import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.Intersection

/-!
# The edge functions of a quadrilateral and of its rotated dual in the degeneration

Between the standard and the opposite flag put the flags of two matrices of monomials, the first
with the Monge inequality, the second with the opposite one.  As `t` tends to zero the edge
functions of this quadrilateral are led by `t` to the powers of the steps of the first columns,
and those of the quadrilateral of the dual flags, rotated by one, by the inverse powers.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.edgeStep`: the step of the first columns.

## Main statements

* `GarsideBaxter.DonaldsonThomas.leads_edgeCoordinate`: the quadrilateral.
* `GarsideBaxter.DonaldsonThomas.leads_abs_edgeCoordinate_dual`: the rotated dual one.
-/

open Filter Topology Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ} {g h : ℝ → GL (Fin m) ℝ} {φ ψ : ℕ → ℕ → ℤ} {s s' : ℕ → ℝ}

/-- The step of the first columns of two tables of exponents. -/
def edgeStep (φ ψ : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  ψ (a + 1) 0 - ψ a 0 + φ a 0 - φ (a + 1) 0

/-- The first column of a standard or opposite frame. -/
theorem colVec_frame (hm : 0 < m) :
    colVec (1 : Matrix (Fin m) (Fin m) ℝ) 0 = Pi.single ⟨0, hm⟩ 1 ∧
      colVec ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) 0 =
        Pi.single ⟨m - 1, by omega⟩ 1 := by
  constructor <;> funext i <;> rw [colVec, dif_pos hm] <;>
    simp [Matrix.one_apply, Pi.single_apply, Fin.ext_iff, Fin.val_rev]

/-- **The edge functions of the quadrilateral.** -/
theorem leads_edgeCoordinate (hg : ∀ᶠ t in 𝓝[>] 0, (g t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix φ s t) (hh : ∀ᶠ t in 𝓝[>] 0, (h t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix ψ s' t) (hs : ∀ r, s r ≠ 0) (hs' : ∀ r, s' r ≠ 0) {a b : ℕ}
    (hab : a + b + 2 = m) :
    Leads (fun t => edgeCoordinate
        (fun i => ((![1, g t, oppositeFrame m, h t] i : GL (Fin m) ℝ) : Flag ℝ m)) (a + 1))
      (edgeStep φ ψ a) (-(s' (a + 1) * s a / (s' a * s (a + 1)))) := by
  have hmono : ∀ f : ℕ → ℕ → ℤ, IsMonge m 1 f := fun f r r' l l' _ _ _ _ => by omega
  set N : (ℕ → ℕ → ℤ) → (ℕ → ℝ) → ℕ → ℕ → ℝ → ℝ := fun f σ a' c' t =>
    rowsDet (prefixCols (1 : Matrix (Fin m) (Fin m) ℝ) a' ++ (prefixCols (monomialMatrix f σ t) 1 ++
      prefixCols ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) c'))
  have hlead : ∀ (f : ℕ → ℕ → ℤ) (σ : ℕ → ℝ) (a' c' : ℕ), a' + 1 + c' = m →
      Leads (N f σ a' c') (f a' 0) (segmentSign m (a' + 1) * σ a') := fun f σ a' c' h' => by
    simpa using leads_frameMinor σ h' (hmono f)
  have hne : ∀ (σ : ℕ → ℝ) (a' : ℕ), σ a' ≠ 0 → segmentSign m (a' + 1) * σ a' ≠ 0 :=
    fun σ a' h' => mul_ne_zero (segmentSign_ne_zero _ _) h'
  have H := Leads.div
    ((Leads.monomial 0 (-1)).mul ((hlead ψ s' (a + 1) b (by omega)).mul
      (hlead φ s a (b + 1) (by omega))))
    ((hlead ψ s' a (b + 1) (by omega)).mul (hlead φ s (a + 1) b (by omega)))
    (mul_ne_zero (hne s' a (hs' a)) (hne s (a + 1) (hs _)))
  refine Eq.mp (congrArg₂ (fun e k => Leads _ e k) ?_ ?_) (H.congr' ?_)
  · simp only [edgeStep]
    ring
  · have := segmentSign_ne_zero m (a + 1)
    have := segmentSign_ne_zero m (a + 1 + 1)
    field_simp
  filter_upwards [hg, hh] with t ht ht'
  simp only [edgeCoordinate_mk, edgeXRatio]
  rw [wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega),
    wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega)]
  simp only [show m - (a + 1) = b + 1 by omega, Matrix.cons_val, Nat.add_sub_cancel,
    Units.val_one, ht, ht', oppositeFrame_coe, prefixCols_zero, List.nil_append, List.append_nil]
  have hmove : ∀ a' c' : ℕ, a' + c' + 1 ≤ m →
      rowsDet (prefixCols (1 : Matrix (Fin m) (Fin m) ℝ) a' ++
        (prefixCols ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) c' ++
          prefixCols (monomialMatrix ψ s' t) 1)) = (-1) ^ c' * N ψ s' a' c' t := by
    intro a' c' h'
    have := rowsDet_append_comm (prefixCols (1 : Matrix (Fin m) (Fin m) ℝ) a')
      (prefixCols ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) c')
      (prefixCols (monomialMatrix ψ s' t) 1) [] (by simpa using h')
    simpa [N] using this
  rw [hmove (a + 1) b (by omega), hmove a (b + 1) (by omega)]
  simp only [zpow_zero, pow_succ]
  have : ((-1 : ℝ) ^ b) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

variable (g h)

/-- The minor of the duals of the two frames and one standard vector. -/
noncomputable def dualMinor (a b : ℕ) (p : Fin m) (t : ℝ) : ℝ :=
  rowsDet (prefixCols (contragredientGL (g t) * oppositeFrame m : GL (Fin m) ℝ) a ++
    prefixCols (contragredientGL (h t) * oppositeFrame m : GL (Fin m) ℝ) b ++ [Pi.single p 1])

variable {g h}

/-- The dual frame is orthogonal to the columns outside the reversed ones. -/
theorem colVec_dual_dotProduct (u : GL (Fin m) ℝ) {i : ℕ} (hi : i < m) (l : ℕ) :
    colVec ((contragredientGL u * oppositeFrame m : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i
        ⬝ᵥ colVec (u : Matrix (Fin m) (Fin m) ℝ) l =
      if l + i + 1 = m then 1 else 0 := by
  by_cases hl : l < m
  · have hone : ((contragredientGL u * oppositeFrame m : GL (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ)ᵀ * (u : Matrix (Fin m) (Fin m) ℝ) =
        ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev)ᵀ := by
      rw [Units.val_mul, Matrix.transpose_mul, oppositeFrame_coe, Matrix.mul_assoc,
        show ((contragredientGL u : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)ᵀ *
          (u : Matrix (Fin m) (Fin m) ℝ) = 1 from
          show ((u⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)ᵀᵀ * _ = 1 by
            rw [Matrix.transpose_transpose, Units.inv_mul], mul_one]
    have := congrFun₂ hone ⟨i, hi⟩ ⟨l, hl⟩
    rw [Matrix.mul_apply] at this
    simp only [dotProduct, colVec, dif_pos hi, dif_pos hl, Matrix.transpose_apply] at this ⊢
    rw [this]
    simp [Matrix.one_apply, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | omega
  · rw [if_neg (by omega)]
    simp [colVec, hl, dotProduct]

/-- **The extreme ratio of a minor of the duals.** -/
theorem leads_abs_dualMinor_ratio (hg : ∀ᶠ t in 𝓝[>] 0, (g t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix φ s t) (hh : ∀ᶠ t in 𝓝[>] 0, (h t : Matrix (Fin m) (Fin m) ℝ) =
      monomialMatrix ψ s' t) (hs : ∀ r, |s r| = 1) (hs' : ∀ r, |s' r| = 1)
    (hφ : IsMonge m m φ) (hψ : IsMonge m m fun r l => -ψ r l)
    (hcross : ∀ r r' l l', r < r' → r' < m → l < m → l' < m →
      φ r' l + ψ r l' < φ r l + ψ r' l') (hm : 0 < m) {a b : ℕ} (hab : a + b + 1 = m) :
    Leads (fun t => |dualMinor g h a b ⟨m - 1, by omega⟩ t| / |dualMinor g h a b ⟨0, hm⟩ t|)
      (ψ (m - 1) 0 - ψ a 0 + φ a 0 - φ 0 0) 1 := by
  set A : ℝ → Matrix (Fin m) (Fin m) ℝ := monomialMatrix φ s
  set B : ℝ → Matrix (Fin m) (Fin m) ℝ := monomialMatrix ψ s'
  set η : ℝ → Fin m → ℝ := fun t => meetVector (A t) (B t) (a + 1)
  have h0 : Leads (fun t => |η t ⟨0, hm⟩|) _ 1 :=
    leads_abs_meetVector_zero hs hs' hm (show b + a + 1 = m by omega) (hφ.mono (by omega))
      (hψ.mono (by omega)) fun r r' l l' h1 h2 h3 h4 =>
        hcross r r' l l' h1 h2 (by omega) (by omega)
  have hrev : ∀ (f : ℕ → ℕ → ℤ) (σ : ℕ → ℝ) (t : ℝ),
      (monomialMatrix f σ t : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id =
        monomialMatrix (fun r l => f (m - 1 - r) l) (fun r => σ (m - 1 - r)) t := by
    intro f σ t
    ext i j
    simp only [monomialMatrix, Matrix.submatrix_apply, Matrix.of_apply, id, Fin.val_rev]
    rw [show m - ((i : ℕ) + 1) = m - 1 - i by omega]
  have h1 : Leads (fun t => |η t ⟨m - 1, by omega⟩|) _ 1 :=
    (leads_abs_meetVector_zero (φ := fun r l => ψ (m - 1 - r) l)
      (ψ := fun r l => φ (m - 1 - r) l) (fun r => hs' (m - 1 - r)) (fun r => hs (m - 1 - r)) hm
      (show a + b + 1 = m by omega)
      (fun r r' l l' hr hr' hl hl' => by
        linarith [hψ (m - 1 - r') (m - 1 - r) l l' (by omega) (by omega) hl (by omega)])
      (fun r r' l l' hr hr' hl hl' => by
        linarith [hφ (m - 1 - r') (m - 1 - r) l l' (by omega) (by omega) hl (by omega)])
      (fun r r' l l' hr hr' hl hl' => by
        linarith [hcross (m - 1 - r') (m - 1 - r) l' l (by omega) (by omega) (by omega)
          (by omega)])).congr' (Eventually.of_forall fun t => by
        simp only [η, A, B]
        rw [abs_meetVector_last hm (show b + a + 1 = m by omega), hrev, hrev])
  refine Eq.mp (congrArg₂ (fun e k => Leads _ e k) ?_ (div_one 1)) ((h1.div h0 one_ne_zero).congr'
    ?_)
  · simp only [Nat.sub_zero]
    rw [Finset.sum_range_succ' (fun l => φ (m - 1 - (b - l)) l), Finset.sum_range_succ'
      (fun l => ψ (a - l) l), Nat.sub_zero, Nat.sub_zero, show m - 1 - b = a by omega]
    have e1 : ∀ l ∈ Finset.range b, φ (m - 1 - (b - (l + 1))) (l + 1) = φ (a + 1 + l) (l + 1) :=
      fun l hl => by
        have := Finset.mem_range.1 hl
        rw [show m - 1 - (b - (l + 1)) = a + 1 + l by omega]
    have e2 : ∀ l ∈ Finset.range a, ψ (m - 1 - (b + 1 + l)) (l + 1) = ψ (a - (l + 1)) (l + 1) :=
      fun l hl => by
        have := Finset.mem_range.1 hl
        rw [show m - 1 - (b + 1 + l) = a - (l + 1) by omega]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  filter_upwards [hg, hh, h0.eventually_ne_zero one_ne_zero] with t ht ht' hη0
  have hη0' : η t ⟨0, hm⟩ ≠ 0 := abs_ne_zero.1 hη0
  set P := ((contragredientGL (g t) * oppositeFrame m : GL (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ)
  set Q := ((contragredientGL (h t) * oppositeFrame m : GL (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ)
  have horth : ∀ v ∈ prefixCols P a ++ prefixCols Q b, v ⬝ᵥ η t = 0 := by
    intro v hv
    simp only [List.mem_append, prefixCols, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · refine meetVector_dotProduct_left (by omega) _ fun l hl => ?_
      simp only [P]
      rw [← ht, colVec_dual_dotProduct _ (by omega), if_neg (by omega)]
    · refine meetVector_dotProduct_right _ fun l hl => ?_
      simp only [Q]
      rw [← ht', colVec_dual_dotProduct _ (by omega), if_neg (by omega)]
  have hlen : (prefixCols P a ++ prefixCols Q b).length + 1 = m := by simpa using hab
  have hprop := rowsDet_mul_meetVector hlen horth (fun h' => hη0' (congrFun h' _)) ⟨m - 1, by omega⟩
    ⟨0, hm⟩
  have hne : dualMinor g h a b ⟨0, hm⟩ t ≠ 0 := by
    intro hz
    obtain ⟨z, hz0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
    set l := prefixCols P a ++ prefixCols Q b ++ [Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)]
    have hperp : ∀ v ∈ l, v ⬝ᵥ z = 0 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have := congrFun hmul ⟨i, by simp [l] at hi; omega⟩
      simpa [rowsMatrix, Matrix.mulVec, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi] using this
    have hspan : ∀ (u : GL (Fin m) ℝ) (n : ℕ), n ≤ m → (∀ i < n, colVec
        ((contragredientGL u * oppositeFrame m : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i
          ⬝ᵥ z = 0) → ∃ α : ℕ → ℝ, ∀ r, z r = ∑ k ∈ Finset.range (m - n),
            colVec (u : Matrix (Fin m) (Fin m) ℝ) k r * α k := by
      intro u n hn hu
      set α : Fin m → ℝ := ((u⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *ᵥ z
      have hz' : (u : Matrix (Fin m) (Fin m) ℝ) *ᵥ α = z := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      set α' : ℕ → ℝ := fun k => if hk : k < m then α ⟨k, hk⟩ else 0
      refine ⟨α', fun r => ?_⟩
      have hfull : z r = ∑ k ∈ Finset.range m,
          colVec (u : Matrix (Fin m) (Fin m) ℝ) k r * α' k := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun k => colVec (u : Matrix (Fin m) (Fin m) ℝ) k r * α' k)]
        conv_lhs => rw [← hz']
        simp [Matrix.mulVec, dotProduct, colVec, α']
      have htail : ∀ k, m - n ≤ k → k < m → α' k = 0 := fun k hk hkm => by
        have h' := hu (m - 1 - k) (by omega)
        have hexp : colVec ((contragredientGL u * oppositeFrame m : GL (Fin m) ℝ) :
            Matrix (Fin m) (Fin m) ℝ) (m - 1 - k) ⬝ᵥ z = α ⟨k, hkm⟩ := by
          have hsum : z = fun r => ∑ l : Fin m,
              colVec (u : Matrix (Fin m) (Fin m) ℝ) l r * α l := by
            funext r
            conv_lhs => rw [← hz']
            simp [Matrix.mulVec, dotProduct, colVec]
          rw [hsum]
          simp only [dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm, Finset.sum_eq_single ⟨k, hkm⟩]
          · simp only [← mul_assoc, ← Finset.sum_mul]
            have := colVec_dual_dotProduct u (show m - 1 - k < m by omega) k
            rw [if_pos (by omega), dotProduct] at this
            rw [this, one_mul]
          · intro l _ hl
            simp only [← mul_assoc, ← Finset.sum_mul]
            have := colVec_dual_dotProduct u (show m - 1 - k < m by omega) l
            rw [if_neg (fun e => hl (Fin.ext (by simp only; omega))), dotProduct] at this
            rw [this, zero_mul]
          · simp
        simp only [α', dif_pos hkm]
        exact hexp.symm.trans h'
      rw [hfull, show Finset.range m = Finset.range (m - n + n) by
        rw [show m - n + n = m by omega], Finset.sum_range_add,
        Finset.sum_eq_zero (s := Finset.range n) fun k hk => by
          have := Finset.mem_range.1 hk
          rw [htail _ (by omega) (by omega), mul_zero], add_zero]
    obtain ⟨α, hα⟩ := hspan (g t) a (by omega) fun i hi => hperp _ (by
      simp [l, P, prefixCols]
      exact .inl ⟨i, hi, rfl⟩)
    obtain ⟨β, hβ⟩ := hspan (h t) b (by omega) fun i hi => hperp _ (by
      simp [l, Q, prefixCols]
      exact .inr (.inl ⟨i, hi, rfl⟩))
    rw [ht] at hα
    rw [ht'] at hβ
    rw [show m - a = m + 1 - (a + 1) by omega] at hα
    rw [show m - b = a + 1 by omega] at hβ
    exact hz0 (eq_zero_of_meetVector_ne_zero hm (by omega) hη0'
      (by simpa using hperp (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) (by simp [l])) hα hβ)
  rw [div_eq_div_iff hη0 (abs_ne_zero.2 hne), ← abs_mul, ← abs_mul, dualMinor, dualMinor]
  exact congrArg (|·|) (by linear_combination hprop.symm)

/-- **The edge functions of the rotated dual quadrilateral.** -/
theorem leads_abs_edgeCoordinate_dual (hg : ∀ᶠ t in 𝓝[>] 0,
      (g t : Matrix (Fin m) (Fin m) ℝ) = monomialMatrix φ s t)
    (hh : ∀ᶠ t in 𝓝[>] 0, (h t : Matrix (Fin m) (Fin m) ℝ) = monomialMatrix ψ s' t)
    (hs : ∀ r, |s r| = 1) (hs' : ∀ r, |s' r| = 1)
    (hφ : IsMonge m m φ) (hψ : IsMonge m m fun r l => -ψ r l)
    (hcross : ∀ r r' l l', r < r' → r' < m → l < m → l' < m →
      φ r' l + ψ r l' < φ r l + ψ r' l') {a b : ℕ} (hab : a + b + 2 = m) :
    Leads (fun t => |edgeCoordinate (fun i =>
        ((![contragredientGL (g t) * oppositeFrame m, 1,
          contragredientGL (h t) * oppositeFrame m, oppositeFrame m] i : GL (Fin m) ℝ) :
            Flag ℝ m)) (a + 1)|)
      (-edgeStep φ ψ a) 1 := by
  have hm : 0 < m := by omega
  have H := (leads_abs_dualMinor_ratio hg hh hs hs' hφ hψ hcross hm
      (show a + 1 + b + 1 = m by omega)).div
    (leads_abs_dualMinor_ratio hg hh hs hs' hφ hψ hcross hm (show a + (b + 1) + 1 = m by omega))
    one_ne_zero
  refine Eq.mp (congrArg₂ (fun e k => Leads _ e k) ?_ (div_one 1)) (H.congr' ?_)
  · simp only [edgeStep]
    ring
  refine Eventually.of_forall fun t => ?_
  simp only [edgeCoordinate_mk, edgeXRatio]
  rw [wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega),
    wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega)]
  simp only [show m - (a + 1) = b + 1 by omega, Matrix.cons_val, Nat.add_sub_cancel,
    Units.val_one, oppositeFrame_coe, prefixCols_zero, List.nil_append, List.append_nil]
  set P := ((contragredientGL (g t) * oppositeFrame m : GL (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ)
  set Q := ((contragredientGL (h t) * oppositeFrame m : GL (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ)
  obtain ⟨hfirst, hlast⟩ := colVec_frame (m := m) hm
  have hone : ∀ M : Matrix (Fin m) (Fin m) ℝ, prefixCols M 1 = [colVec M 0] := fun M => by
    simp [prefixCols]
  have hlastEq : ∀ a' b' : ℕ, rowsDet (prefixCols P a' ++ (prefixCols Q b' ++
      prefixCols ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id Fin.rev) 1)) =
        dualMinor g h a' b' ⟨m - 1, by omega⟩ t := fun a' b' => by
    simp [dualMinor, hone, hlast, P, Q]
  have hfirstEq : ∀ a' b' : ℕ, a' + b' + 1 ≤ m → |rowsDet (prefixCols P a' ++
      (prefixCols (1 : Matrix (Fin m) (Fin m) ℝ) 1 ++ prefixCols Q b'))| =
        |dualMinor g h a' b' ⟨0, hm⟩ t| := fun a' b' h' => by
    have := rowsDet_append_comm (prefixCols P a') (prefixCols (1 : Matrix (Fin m) (Fin m) ℝ) 1)
      (prefixCols Q b') [] (by simp; omega)
    simp only [List.append_nil] at this
    rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp [dualMinor, hone, hfirst, P, Q]
  rw [hlastEq, hlastEq, abs_div, abs_mul, abs_mul, hfirstEq _ _ (by omega),
    hfirstEq _ _ (by omega)]
  rw [div_div_div_eq]
  ring

end GarsideBaxter.DonaldsonThomas
