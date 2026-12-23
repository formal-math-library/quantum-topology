import Canon.Lemmas.FreeFermion.SpinTarget

/-!
# The chain of two-level blocks and its invertibility

The localizer of the trigonometric loop at the spin weights is, in the spin eigenbasis, a chain of
two-level blocks. Scaling down everything but the two single blocks keeps it invertible for a large
spin.
-/

namespace FreeFermion

open Matrix Finset
open scoped Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {e : G.ι → ℤˣ} {n : Type} [Fintype n] [DecidableEq n]

/-- The share of the second end at a basis vector. -/
noncomputable def endShare (j : ℕ) (k : Fin (2 * j + 1)) : ℝ := ((k : ℕ) : ℝ) / (2 * j)

/-- Scaling by `s` everywhere but at the basis vector `m`. -/
noncomputable def endScale (j : ℕ) (s : ℝ) (m k : Fin (2 * j + 1)) : ℝ := if k = m then 1 else s

/-- The chain with everything but the two single blocks scaled by `s`. -/
noncomputable def spinPath (R : Rep (G.ext e) n) (j : ℕ) (A B : Matrix n n ℂ) (s : ℝ) :
    Matrix (SpinIdx n j) (SpinIdx n j) ℂ :=
  spinOp R A B (fun k => endScale j s 0 k * (1 - endShare j k))
    (fun k => endScale j s 0 k * endShare j k)
    (fun k => endScale j s (Fin.last _) k * (1 - endShare j k))
    (fun k => endScale j s (Fin.last _) k * endShare j k)

omit [DecidableEq n] in
/-- A product with a diagonal factor, applied to a vector. -/
lemma kronecker_diagonal_mulVec {l : Type*} [Fintype l] [DecidableEq l] (A : Matrix n n ℂ)
    (f : l → ℂ) (v : n × l → ℂ) (a : n) (k : l) :
    ((A ⊗ₖ diagonal f) *ᵥ v) (a, k) = f k * (A *ᵥ fun c => v (c, k)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, diagonal_apply,
    mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
  exact sum_congr rfl fun c _ => by ring

omit [DecidableEq n] in
/-- A product with the adjoint step, applied to a vector at a basis vector after the first. -/
lemma kronecker_stepDown_mulVec (j : ℕ) (A : Matrix n n ℂ) (v : n × Fin (2 * j + 1) → ℂ) (a : n)
    (k : Fin (2 * j)) :
    ((A ⊗ₖ (stepUp j)ᴴ) *ᵥ v) (a, k.succ) =
      (stepWeight j k : ℂ) * (A *ᵥ fun c => v (c, k.castSucc)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_sum,
    conjTranspose_apply, stepUp, of_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single k.castSucc (fun l _ hl => ?_) (by simp)]
  · simp [Complex.conj_ofReal]; ring
  · rw [if_neg]
    · simp
    · intro h; exact hl (Fin.ext (by simp at h ⊢; omega))

omit [DecidableEq n] in
/-- A product with the step, applied to a vector at a basis vector before the last. -/
lemma kronecker_stepUp_mulVec (j : ℕ) (A : Matrix n n ℂ) (v : n × Fin (2 * j + 1) → ℂ) (a : n)
    (k : Fin (2 * j)) :
    ((A ⊗ₖ stepUp j) *ᵥ v) (a, k.castSucc) =
      (stepWeight j k : ℂ) * (A *ᵥ fun c => v (c, k.succ)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_sum, stepUp,
    of_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single k.succ (fun l _ hl => ?_) (by simp)]
  · simp; ring
  · rw [if_neg]
    · simp
    · intro h; exact hl (Fin.ext (by simp at h ⊢; omega))

omit [DecidableEq n] in
/-- The adjoint step does not reach the first basis vector. -/
lemma kronecker_stepDown_mulVec_zero (j : ℕ) (A : Matrix n n ℂ) (v : n × Fin (2 * j + 1) → ℂ)
    (a : n) : ((A ⊗ₖ (stepUp j)ᴴ) *ᵥ v) (a, 0) = 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    stepUp, of_apply]
  exact sum_eq_zero fun c _ => sum_eq_zero fun l _ => by simp

omit [DecidableEq n] in
/-- The step does not reach the last basis vector. -/
lemma kronecker_stepUp_mulVec_last (j : ℕ) (A : Matrix n n ℂ) (v : n × Fin (2 * j + 1) → ℂ)
    (a : n) : ((A ⊗ₖ stepUp j) *ᵥ v) (a, Fin.last _) = 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, stepUp, of_apply]
  refine sum_eq_zero fun c _ => sum_eq_zero fun l _ => ?_
  rw [if_neg (by simp; omega)]
  simp

/-- Two Hamiltonians on a two-level block coupled through the generator have no common kernel, if
their difference is small compared with the coupling. -/
lemma two_level {Γ H D : Matrix n n ℂ} (hΓ : Γ * Γ = 1) (hH : H.IsHermitian) (hD : D.IsHermitian)
    (hΓH : Γ * H = -(H * Γ)) (hΓD : Γ * D = -(D * Γ)) {s τ C : ℝ} (hτ : 0 < τ) (hs : s ^ 2 ≤ 1)
    (hC : ∀ v, nrm (D *ᵥ v) ≤ C * nrm v) (hCτ : C ^ 2 < 4 * τ ^ 2) {u v : n → ℂ}
    (h₁ : ((s : ℂ) • (H + D)) *ᵥ u - (Complex.I * τ) • (Γ *ᵥ v) = 0)
    (h₂ : (Complex.I * τ) • (Γ *ᵥ u) + ((s : ℂ) • H) *ᵥ v = 0) : u = 0 ∧ v = 0 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have ht : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hu : (Complex.I * τ) • u + (s : ℂ) • (Γ *ᵥ (H *ᵥ v)) = 0 := by
    have := congrArg (Γ *ᵥ ·) h₂
    simpa [mulVec_add, mulVec_smul, mulVec_mulVec, hΓ, smul_mulVec] using this
  set w := H *ᵥ v with hw
  have hv0 : v = 0 := by
    have e1 : (Complex.I * τ) • (((s : ℂ) • (H + D)) *ᵥ u) =
        (s : ℂ) • (((s : ℂ) • (H + D)) *ᵥ (-(Γ *ᵥ w))) := by
      rw [← mulVec_smul, ← mulVec_smul, eq_neg_of_add_eq_zero_left hu, smul_neg]
    have e2 : (H + D) * Γ = -(Γ * (H + D)) := by rw [Matrix.mul_add, Matrix.add_mul, hΓH, hΓD]; abel
    have e3 : ((s ^ 2 : ℝ) : ℂ) • ((H + D) *ᵥ w) + ((τ ^ 2 : ℝ) : ℂ) • v = 0 := by
      have := congrArg ((Complex.I * τ) • ·) h₁
      rw [smul_sub, e1, smul_smul, smul_zero, smul_mulVec, mulVec_neg, mulVec_mulVec, e2, neg_mulVec,
        neg_neg, ← mulVec_mulVec, smul_smul] at this
      have := congrArg (Γ *ᵥ ·) this
      simp only [mulVec_sub, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hΓ, Matrix.one_mul,
        one_mulVec, mulVec_zero] at this
      rw [show (Complex.I * τ) * (Complex.I * τ) = -((τ ^ 2 : ℝ) : ℂ) by
        push_cast; linear_combination (τ : ℂ) ^ 2 * hI] at this
      rw [← hw] at *
      simpa [sq, neg_smul] using this
    have e4 : s ^ 2 * nrm w ^ 2 + τ ^ 2 * nrm v ^ 2 ≤ s ^ 2 * (nrm (D *ᵥ v) * nrm w) := by
      have sq : ∀ z : n → ℂ, star z ⬝ᵥ z = ((nrm z ^ 2 : ℝ) : ℂ) := fun z => by
        rw [nrm_sq]; push_cast
        exact sum_congr rfl fun i _ => by simpa [mul_comm] using Complex.conj_mul' (z i)
      have herm : ∀ {M : Matrix n n ℂ}, M.IsHermitian → ∀ x y : n → ℂ,
          star x ⬝ᵥ (M *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := fun hM x y => by
        rw [star_mulVec, hM.eq, dotProduct_mulVec]
      have := congrArg (fun z => star v ⬝ᵥ z) e3
      simp only [dotProduct_add, dotProduct_smul, add_mulVec, dotProduct_zero, herm hH, herm hD,
        ← hw, sq, smul_eq_mul] at this
      have hn : ((s ^ 2 * nrm w ^ 2 + τ ^ 2 * nrm v ^ 2 : ℝ) : ℂ) =
          -(((s ^ 2 : ℝ) : ℂ) * (star (D *ᵥ v) ⬝ᵥ w)) := by
        push_cast at this ⊢; linear_combination this
      have := congrArg norm hn
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (norm_dotProduct_le _ _) (sq_nonneg s)
    have e5 : s ^ 2 * (nrm (D *ᵥ v) * nrm w) ≤
        s ^ 2 * nrm w ^ 2 + s ^ 2 * (nrm (D *ᵥ v) ^ 2 / 4) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (nrm w - nrm (D *ᵥ v) / 2)])
        (sq_nonneg s)
    have e6 : nrm (D *ᵥ v) ^ 2 ≤ C ^ 2 * nrm v ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (nrm_nonneg _) (hC v) 2
    have e7 : τ ^ 2 * nrm v ^ 2 ≤ C ^ 2 * nrm v ^ 2 / 4 := by
      have := mul_le_mul hs e6 (sq_nonneg _) zero_le_one
      linarith
    refine nrm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm ?_ (sq_nonneg _)))
    nlinarith [sq_nonneg (nrm v)]
  subst hv0
  refine ⟨?_, rfl⟩
  simpa [hw, ht, Complex.I_ne_zero] using hu

/-- The chain is invertible for a large spin. -/
lemma isUnit_spinPath {R : Rep (G.ext e) n} {j : ℕ} (hj : 0 < j) {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAu : IsUnit A) (hBu : IsUnit B)
    (hγA : R.gam * A = -(A * R.gam)) (hγB : R.gam * B = -(B * R.gam)) {C s : ℝ}
    (hC : ∀ v, nrm ((B - A) *ᵥ v) ≤ C * nrm v) (hCj : C ^ 2 < 32 * j) (hs : s ^ 2 ≤ 1) :
    IsUnit (spinPath R j A B s) := by
  refine isUnit_of_injective fun v hv => ?_
  obtain ⟨v₁, v₂, rfl⟩ : ∃ v₁ v₂, v = Sum.elim v₁ v₂ :=
    ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
  have hblk : ∀ (a b : Fin (2 * j + 1) → ℝ) (w : n × Fin (2 * j + 1) → ℂ) (c : n) k,
      (blockComb A B a b *ᵥ w) (c, k) =
        (((a k : ℂ) • A + (b k : ℂ) • B) *ᵥ fun d => w (d, k)) c := fun a b w c k => by
    simp [blockComb, add_mulVec, kronecker_diagonal_mulVec, smul_mulVec]
  have hrow₁ := fun c k => congrFun hv (Sum.inl (c, k))
  have hrow₂ := fun c k => congrFun hv (Sum.inr (c, k))
  simp only [spinPath, spinOp, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Pi.add_apply, Pi.zero_apply, hblk, smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at hrow₁ hrow₂
  have h0 : (fun d => v₁ (d, (0 : Fin (2 * j + 1)))) = 0 := by
    refine mulVec_injective_iff_isUnit.2 hAu (funext fun c => ?_)
    simpa [kronecker_stepDown_mulVec_zero, endScale, endShare] using hrow₁ c 0
  have hlast : (fun d => v₂ (d, Fin.last (2 * j))) = 0 := by
    refine mulVec_injective_iff_isUnit.2 hBu (funext fun c => ?_)
    have : (2 * (j : ℝ)) / (2 * j) = 1 := div_self (by positivity)
    simpa [kronecker_stepUp_mulVec_last, endScale, endShare, this] using hrow₂ c (Fin.last _)
  have hmid : ∀ k : Fin (2 * j),
      (fun d => v₁ (d, k.succ)) = 0 ∧ (fun d => v₂ (d, k.castSucc)) = 0 := fun k => by
    have hjr : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    have hscale₁ : endScale j s 0 k.succ = s := by simp [endScale, Fin.succ_ne_zero]
    have hscale₂ : endScale j s (Fin.last _) k.castSucc = s := by
      simp [endScale, (Fin.castSucc_lt_last k).ne]
    have hshare : endShare j k.succ = endShare j k.castSucc + 1 / (2 * (j : ℝ)) := by
      simp [endShare]; ring
    set r := endShare j k.castSucc with hr
    set H : Matrix n n ℂ := ((1 - r : ℝ) : ℂ) • A + (r : ℂ) • B with hH
    set D : Matrix n n ℂ := ((1 / (2 * j) : ℝ) : ℂ) • (B - A) with hD
    have hw0 : 0 < stepWeight j k := (Real.sqrt_pos.2 (by positivity)).trans_le
      (sqrt_le_stepWeight j k.2)
    refine two_level (H := H) (D := D) (s := s) (τ := stepWeight j k / j)
      (C := C / (2 * j)) R.gam_mul_self
      ((Phases.isHermitian_real_smul _ hA).add (Phases.isHermitian_real_smul _ hB))
      (Phases.isHermitian_real_smul _ (hB.sub hA)) ?_ ?_ (by positivity) hs (fun w => ?_) ?_ ?_ ?_
    · simp only [hH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hγA, hγB]
      module
    · simp only [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hγA, hγB]
      module
    · rw [hD, smul_mulVec, nrm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      calc nrm ((B - A) *ᵥ w) ≤ C * nrm w := hC w
        _ = _ := by field_simp
    · have h1 : 2 * (j : ℝ) ≤ stepWeight j k ^ 2 := by
        calc (2 * (j : ℝ)) = Real.sqrt (2 * j) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_le_stepWeight j k.2) 2
      rw [div_pow, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_right hCj hj2, mul_le_mul_of_nonneg_left h1 hj2.le]
    · funext c
      have := hrow₁ c k.succ
      rw [kronecker_stepDown_mulVec, hscale₁, hshare] at this
      simp only [hH, hD, add_mulVec, sub_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this ⊢
      push_cast at this ⊢
      linear_combination this
    · funext c
      have := hrow₂ c k.castSucc
      rw [kronecker_stepUp_mulVec, hscale₂] at this
      simp only [hH, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at this ⊢
      push_cast at this ⊢
      linear_combination this
  funext p
  rcases p with ⟨c, k⟩ | ⟨c, k⟩
  · induction k using Fin.cases with
    | zero => exact congrFun h0 c
    | succ k => exact congrFun (hmid k).1 c
  · induction k using Fin.lastCases with
    | last => exact congrFun hlast c
    | cast k => exact congrFun (hmid k).2 c

end FreeFermion
