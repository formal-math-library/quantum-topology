/-
Framings and their relative signs, read on the kernel.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FurtherTheory.MonopoleFloer.BorderMatrices

/-!
# Borders compared on the kernel

Let two borders of one map have the same numbers of unknowns and equations, and let each unknown of
the one differ from a positive multiple of that of the other by an element of the range.  Then the
equations alone decide whether the second border is a framing if the first one is, and their values
on the kernel give the relative sign.

## Main results

* `FurtherTheory.isFraming_of_kernel`: the border is a framing.
* `FurtherTheory.relSign_mul_sign_det`: the relative sign.
* `FurtherTheory.relSign_mul_sign_det_snoc`: the same if the one border has one unknown and one
  equation more.
-/

open Set SingularInstanton Matrix

noncomputable section

namespace FurtherTheory

/-- Two orders of the rows and the columns of a matrix change the determinant by a sign that does
not depend on the matrix. -/
private theorem exists_det_submatrix {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] {R C : Type*} (e₁ : m ≃ R) (e₂ : m ≃ C) (ρ : k ≃ R) (κ : k ≃ C) :
    ∃ ε : ℤˣ, ∀ F : Matrix R C ℝ,
      (F.submatrix e₁ e₂).det = ((ε : ℤ) : ℝ) * (F.submatrix ρ κ).det := by
  refine ⟨Equiv.Perm.sign ((κ.trans e₂.symm).trans (e₁.trans ρ.symm)), fun F => ?_⟩
  rw [← det_permute, ← det_submatrix_equiv_self (κ.trans e₂.symm)]
  congr 1
  ext i j
  simp

variable {N n : ℕ}

/-- The determinant of a matrix with zeros above the last diagonal entry. -/
theorem det_eq_mul_of_last {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0) :
    A.det = (A.submatrix Fin.castSucc Fin.castSucc).det * A (Fin.last n) (Fin.last n) := by
  rw [det_succ_column A (Fin.last n), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun i _ => by rw [h, mul_zero, zero_mul], zero_add, Fin.succAbove_last,
    Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]

/-- The first row of an ordered matrix stands alone. -/
private theorem det_cases {C : Type*} (F : Matrix (Fin 1 ⊕ Fin n) C ℝ) {c : Fin (1 + n) → C}
    {c' : Fin (n + 1) → C} (h : ∀ j, c (Fin.cast (add_comm n 1) j) = c' j) :
    (F.submatrix finSumFinEquiv.symm c).det =
      ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * F (.inl 0) (c' j) *
        (of fun i k => F (.inr i) (c' (j.succAbove k))).det := by
  refine (det_submatrix_equiv_self (finCongr (add_comm n 1)) _).symm.trans
    ((det_succ_row_zero _).trans (Finset.sum_congr rfl fun j _ => ?_))
  have e0 : finSumFinEquiv.symm (Fin.cast (add_comm n 1) 0) = (Sum.inl 0 : Fin 1 ⊕ Fin n) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp)
  have e1 (i : Fin n) : finSumFinEquiv.symm (Fin.cast (add_comm n 1) i.succ) =
      (Sum.inr i : Fin 1 ⊕ Fin n) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [add_comm])
  refine congrArg₂ (_ * · * ·) (congrArg₂ F e0 (h j)) (congrArg det (Matrix.ext fun i k => ?_))
  exact congrArg₂ F (e1 i) (h _)

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}
  (hD : IsLinearMap ℝ fun u : U0 => D u) {v : Fin n → U} (hv : ∀ j, v j ∈ U0 ∧ D (v j) = 0)
include hD hv

/-- **One unknown and one equation more**: the relative sign is read on the kernel and on the
solution `z` that the unknown gives. -/
theorem relSign_mul_sign_det_snoc {ψ : Fin 1 → T} {ψ' : Fin 0 → T} {z : U} (hz : z ∈ U0)
    (hz' : D z = -ψ 0) {Q : U → Fin (n + 1) → ℝ} {Q' : U → Fin n → ℝ}
    {M' : Matrix (Fin n) (Fin 0) ℝ}
    (h0 : det (of fun i j => Q' (v j) i) ≠ 0)
    (hf : Border.IsFraming (⟨1, n + 1, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨0, n, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 ⟨1, n + 1, ψ, Q, 0⟩ ⟨0, n, ψ', Q', M'⟩ *
        (SignType.sign (det (of fun i j => Q' (v j) i)) : ℤ) =
      SignType.sign (det (of fun i j => Q ((Fin.snoc v z : Fin (n + 1) → U) j) i)) := by
  let A : Matrix (Fin 1) (Fin (n + 1)) ℝ := of fun _ => Fin.snoc 0 (-1)
  have h1 : n + 1 + 1 = 1 + (n + 1) := by omega
  have h2 : n + 1 + 0 = 1 + n := by omega
  have e2 : extendedDet (⟨0, n, ψ', Q', M'⟩ : Border U T) (Fin.snoc v z : Fin (n + 1) → U) A 0 h2 =
      (-1) ^ (n + 1) * det (of fun i j => Q' (v j) i) := by
    refine (det_cases _ (c' := Sum.inl) fun j => ?_).trans ?_
    · simp only [Function.comp_apply]
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by simp)
    · rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => by simp [A], zero_add]
      simp [A, pow_succ, Border.Q]
  have e1 : extendedDet (⟨1, n + 1, ψ, Q, 0⟩ : Border U T) (Fin.snoc v z : Fin (n + 1) → U) A 1 h1 =
      (-1) ^ (n + 1) * det (of fun i j => Q ((Fin.snoc v z : Fin (n + 1) → U) j) i) := by
    refine (det_cases _ (c' := Fin.lastCases (.inr 0) .inl) fun j => ?_).trans ?_
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Function.comp_apply]
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by simp [add_comm])
      · simp only [Function.comp_apply]
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by simp)
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => by simp [A],
        zero_add]
      simp [A, pow_succ, Border.Q]
      refine det_eq_zero_of_column_eq_zero (Fin.last n) fun i => ?_
      have h3 : (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
        simp [Fin.succAbove]
      rw [of_apply, h3, Fin.lastCases_last]
      rfl
  have h := relSign_mul_sign_extendedDet hD hf hg (v := (Fin.snoc v z : Fin (n + 1) → U))
    (w := fun _ : Fin 1 => ψ 0) (A := A) (C := 1) (C' := 0) (fun j => ?_) (fun j => ?_)
    (fun (j : Fin 1) => ?_) (fun j => j.elim0) h1 h2 ?_
  · rw [e1, e2, sign_mul, sign_mul] at h
    rcases neg_one_pow_eq_or ℝ (n + 1) with h3 | h3
    · simpa [h3] using h
    · simpa [h3] using h
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hz
    · simpa using (hv j).1
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [A, hz']
    · simp [A, (hv j).2]
  · rw [Subsingleton.elim j 0]
    exact (by simp : ψ 0 = ∑ i : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i 0 • ψ 0)
  · rw [e2]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0

variable {ψ ψ' : Fin N → T} {Q Q' : U → Fin n → ℝ} {M M' : Matrix (Fin n) (Fin N) ℝ}
  {u : Fin N → U} {r : Fin N → ℝ} (hu : ∀ j, u j ∈ U0 ∧ 0 < r j ∧ D (u j) = ψ j - r j • ψ' j)
  (h0 : det (of fun i j => Q' (v j) i) ≠ 0)
include hu h0

/-- **A border frames the map** if its equations are independent on the kernel. -/
theorem isFraming_of_kernel (hψ : ∀ j, ψ j ∈ T0) (hQ : ∀ i, (fun u => Q u i) ∈ Q0)
    (hadd : ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v)
    (hsmul : ∀ (c : ℝ), ∀ u ∈ U0, Q (c • u) = c • Q u) (h : det (of fun i j => Q (v j) i) ≠ 0)
    (hg : Border.IsFraming (⟨N, n, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0) :
    Border.IsFraming (⟨N, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0 := by
  have hadd' : ∀ u ∈ U0, ∀ v ∈ U0, Q' (u + v) = Q' u + Q' v := hg.2.2.1
  have hsmul' : ∀ (c : ℝ), ∀ u ∈ U0, Q' (c • u) = c • Q' u := hg.2.2.2.1
  refine FarFloer.Taubes.isFraming_of_injective hD hg rfl hψ hQ hadd hsmul ?_
  rintro ⟨z, (k : Fin N → ℝ)⟩ (hz : z ∈ U0) hzk
  have e1 : D z + ∑ j, k j • ψ j = 0 := congrArg Prod.fst hzk
  have e2 : Q z + M.mulVec k = 0 := congrArg Prod.snd hzk
  let L : U0 →ₗ[ℝ] T := hD.mk' _
  let q : U0 →ₗ[ℝ] Fin n → ℝ := ⟨⟨fun u => Q u, fun u v => hadd u u.2 v v.2⟩,
    fun c u => hsmul c u u.2⟩
  let q' : U0 →ₗ[ℝ] Fin n → ℝ := ⟨⟨fun u => Q' u, fun u v => hadd' u u.2 v v.2⟩,
    fun c u => hsmul' c u u.2⟩
  let y (c : Fin n → ℝ) : U0 := ∑ j, c j • ⟨v j, (hv j).1⟩
  let x : U0 := ⟨z, hz⟩ + ∑ j, k j • ⟨u j, (hu j).1⟩
  have hy (c : Fin n → ℝ) : L (y c) = 0 ∧ q (y c) = (of fun i j => Q (v j) i).mulVec c ∧
      q' (y c) = (of fun i j => Q' (v j) i).mulVec c := by
    simp only [y, map_sum, map_smul]
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · show c j • D (v j) = 0
      rw [(hv j).2, smul_zero]
    · simp [q, mulVec, dotProduct, mul_comm]
    · simp [q', mulVec, dotProduct, mul_comm]
  have hx : L x + ∑ j, (k j * r j) • ψ' j = 0 := by
    simp only [x, map_add, map_sum, map_smul]
    show D z + ∑ j, k j • D (u j) + _ = 0
    simp only [(hu _).2.2, smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [← e1]
    abel
  set c := (of fun i j => Q' (v j) i)⁻¹.mulVec (-(q' x + M'.mulVec (k * r))) with hc
  have h1 : q' (y c) = -(q' x + M'.mulVec (k * r)) := by
    rw [(hy c).2.2, hc, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0), one_mulVec]
  have h2 : (((x + y c : U0) : U), k * r) = (0, 0) := by
    refine (hg.2.2.2.2 0 T0.zero_mem 0).unique ⟨(x + y c).2, Prod.ext ?_ ?_⟩
      ⟨U0.zero_mem, Prod.ext ?_ ?_⟩
    · show L (x + y c) + ∑ j, (k j * r j) • ψ' j = 0
      rw [map_add, (hy c).1, add_zero, hx]
    · show q' (x + y c) + M'.mulVec (k * r) = 0
      rw [map_add, h1]
      abel
    · show L 0 + ∑ j, (0 : ℝ) • ψ' j = 0
      simp
    · show q' 0 + M'.mulVec 0 = 0
      simp
  have h3 : k = 0 := funext fun j =>
    (mul_eq_zero.1 (congrFun (congrArg Prod.snd h2) j)).resolve_right (hu j).2.1.ne'
  subst h3
  have h4 : x = ⟨z, hz⟩ := by simp [x]
  have h5 : (⟨z, hz⟩ : U0) + y c = 0 := h4 ▸ Subtype.ext (congrArg Prod.fst h2)
  have h6 : q ⟨z, hz⟩ = 0 := by
    rw [mulVec_zero, add_zero] at e2
    exact e2
  have h7 := congrArg q h5
  rw [map_add, h6, zero_add, (hy c).2.1, map_zero] at h7
  have h8 : c = 0 := eq_zero_of_mulVec_eq_zero h h7
  refine Prod.ext ?_ rfl
  have h9 : y c = 0 := Finset.sum_eq_zero fun j _ => by rw [h8, Pi.zero_apply, zero_smul]
  rw [h9, add_zero] at h5
  exact congrArg Subtype.val h5

/-- **The relative sign** of two framings is the one of their equations on the kernel. -/
theorem relSign_mul_sign_det
    (hf : Border.IsFraming (⟨N, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨N, n, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 ⟨N, n, ψ, Q, M⟩ ⟨N, n, ψ', Q', M'⟩ *
        (SignType.sign (det (of fun i j => Q' (v j) i)) : ℤ) =
      SignType.sign (det (of fun i j => Q (v j) i)) := by
  let s : Fin (N + N) ≃ Fin N ⊕ Fin N := finSumFinEquiv.symm
  let t : Fin (n + N) ≃ Fin n ⊕ Fin N := finSumFinEquiv.symm
  let A : Matrix (Fin (N + N)) (Fin (n + N)) ℝ :=
    (fromBlocks 0 1 0 (-(diagonal r))).submatrix s t
  let w : Fin (N + N) → T := Sum.elim ψ ψ' ∘ s
  let z : Fin (n + N) → U := Sum.elim v u ∘ t
  let C (B B' : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N + N)) (Fin N) ℝ :=
    of fun i j => Sum.elim (fun i => B i j) (fun i => B' i j) (s i)
  have hN : n + N + N = N + N + n := by omega
  let κ : (Fin N ⊕ Fin N) ⊕ Fin n ≃ Fin (n + N) ⊕ Fin N := (Equiv.sumComm _ _).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (t.symm.sumCongr (Equiv.refl _)))
  obtain ⟨ε, hε⟩ := exists_det_submatrix (R := Fin (N + N) ⊕ Fin n) finSumFinEquiv.symm
    ((finCongr hN.symm).trans finSumFinEquiv.symm) (s.symm.sumCongr (Equiv.refl _)) κ
  have hd (B B' : Matrix (Fin N) (Fin N) ℝ) (q : U → Fin n → ℝ) (L : Matrix (Fin n) (Fin N) ℝ) :
      extendedDet (⟨N, n, ψ, q, L⟩ : Border U T) z A (C B B') hN =
        ((ε : ℤ) : ℝ) * ((fromBlocks 1 B (-(diagonal r)) B').det *
          (of fun i j => q (v j) i).det) := by
    refine (hε _).trans ?_
    rw [← det_fromBlocks_zero₁₂ _ (of fun i => Sum.elim (fun j => q (u j) i) (L i))]
    congr 2
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [κ, A, C, z, one_apply, diagonal_apply, Border.Q, Border.M]
  have hr : (fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 1 (-(diagonal r)) 0).det = ∏ j, r j := by
    rw [det_fromBlocks_one₁₁, mul_one, zero_sub, neg_neg, det_diagonal]
  have hr' : (fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 0 (-(diagonal r)) 1).det = 1 := by
    rw [det_fromBlocks_one₁₁, mul_zero, sub_zero, det_one]
  have h := relSign_mul_sign_extendedDet hD hf hg (v := z) (w := w) (A := A) (C := C 1 0)
    (C' := C 0 1) ?_ ?_ ?_ ?_ hN hN ?_
  · erw [hd 1 0 Q M, hd 0 1 Q' M'] at h
    rw [hr, hr', one_mul, sign_mul, sign_mul, sign_mul (∏ j, r j),
      sign_pos (Finset.prod_pos fun j _ => (hu j).2.1), one_mul] at h
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h
    · simpa using h
  · intro j
    obtain ⟨j, rfl⟩ := t.symm.surjective j
    rcases j with j | j
    · simpa [z] using (hv j).1
    · simpa [z] using (hu j).1
  · intro j
    obtain ⟨j, rfl⟩ := t.symm.surjective j
    rw [← s.symm.sum_comp, Fintype.sum_sum_type]
    rcases j with j | j
    · simp [z, A, w, (hv j).2]
    · simp [z, A, w, (hu j).2.2, one_apply, diagonal_apply, sub_eq_add_neg]
  · intro j
    rw [← s.symm.sum_comp, Fintype.sum_sum_type]
    simp [C, w, one_apply, Border.ψ]
  · intro j
    rw [← s.symm.sum_comp, Fintype.sum_sum_type]
    simp [C, w, one_apply, Border.ψ]
  · refine (hd 0 1 Q' M').trans_ne ?_
    rw [hr', one_mul]
    exact mul_ne_zero (by simp) h0

end FurtherTheory
