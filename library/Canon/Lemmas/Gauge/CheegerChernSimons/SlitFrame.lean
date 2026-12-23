/-
A smooth section of the first column of matrices of determinant one, off a slit.
-/
import Canon.Lemmas.Analysis.RayAvoidance
import Canon.Lemmas.Gauge.CheegerChernSimons.Reduction

/-!
# Frames off the slit

Where the first column of a matrix avoids the slit `ℝ≤0 e₀` there is a smooth matrix of
determinant one with the same first column, a product of three triangular factors. The slit
complement is star-shaped around `e₀`, where the frame is one. Finitely many smooth images of low
dimension are moved off the slit by the inverse of such a frame.

## Main definitions

* `Gauge.OffSlit`: the first column avoids the slit.
* `Gauge.slitFrame`: the frame.

## Main results

* `Gauge.exists_offSlit_adjugate_mul`: moving smooth images off the slit.
-/

open scoped ContDiff Matrix.Norms.L2Operator Topology
open Matrix

noncomputable section

namespace Gauge

variable {m : ℕ}

/-- The first column avoids the slit `ℝ≤0 e₀`. -/
def OffSlit (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : Prop :=
  ¬((Y 0 0).im = 0 ∧ (Y 0 0).re ≤ 0 ∧ ∀ i, i ≠ 0 → Y i 0 = 0)

/-- The matrices off the slit form an open set. -/
theorem isOpen_offSlit : IsOpen {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ | OffSlit Y} := by
  have he : ∀ i, Continuous fun Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => Y i 0 := fun i =>
    continuous_iff_continuousAt.2 fun Y => (contDiffAt_entry Y i 0).continuousAt
  have h : IsClosed ({Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ | (Y 0 0).im = 0} ∩
      ({Y | (Y 0 0).re ≤ 0} ∩ ⋂ i, ⋂ _ : i ≠ 0, {Y | Y i 0 = 0})) :=
    (isClosed_eq (Complex.continuous_im.comp (he 0)) continuous_const).inter
      ((isClosed_le (Complex.continuous_re.comp (he 0)) continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (he i) continuous_const))
  have e : {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ | OffSlit Y} =
      ({Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ | (Y 0 0).im = 0} ∩
        ({Y | (Y 0 0).re ≤ 0} ∩ ⋂ i, ⋂ _ : i ≠ 0, {Y | Y i 0 = 0}))ᶜ := by
    ext Y
    simp [OffSlit]
  rw [e]
  exact h.isOpen_compl

/-- The identity is off the slit. -/
theorem offSlit_one : OffSlit (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
  fun h => absurd h.2.1 (by simp)

/-- The complement of the slit is star-shaped around the identity. -/
theorem OffSlit.segment {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (h : OffSlit Y) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : OffSlit ((1 - t) • Y + t • 1) := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht'
  · simpa using offSlit_one
  · rintro ⟨h1, h2, h3⟩
    simp at h1 h2
    refine h ⟨?_, ?_, fun i hi => ?_⟩
    · exact h1.resolve_left (sub_ne_zero.2 ht'.ne')
    · nlinarith [ht.1]
    · have h4 := h3 i hi
      simp [Matrix.one_apply_ne hi] at h4
      exact h4.resolve_left (sub_ne_zero.2 fun e => ht'.ne' (by exact_mod_cast e))

/-- The first entry after the shear. -/
def shearedEntry (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : ℂ := (slitShear Y * Y) 0 0

/-- The inverse of the shear. -/
def slitUnshear (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  firstRowBlock (Fin.cons 1 fun j => -slitShear Y 0 j.succ) 1

theorem slitUnshear_mul_slitShear (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    slitUnshear Y * slitShear Y = 1 := by
  rw [slitUnshear]
  conv_lhs => arg 2; rw [slitShear]
  rw [firstRowBlock_mul, mul_one]
  conv_rhs =>
    rw [← firstRowBlock_eq_self (Y := 1) fun i => Matrix.one_apply_ne (Fin.succ_ne_zero i)]
  rw [Matrix.submatrix_one _ (Fin.succ_injective m)]
  refine congrArg (fun r => firstRowBlock r 1) (funext fun j => ?_)
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp [slitShear, Matrix.one_apply, (Fin.succ_ne_zero j).symm]

/-- The frame of the first column: an upper triangular factor, a lower one and a diagonal. -/
def slitFrame (Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  slitUnshear Y * (firstColumnShear (fun i => (slitShear Y * Y) i.succ 0 / shearedEntry Y) *
    diagonal (Fin.cons (shearedEntry Y) (Fin.cons (shearedEntry Y)⁻¹ fun _ => 1)))

theorem det_slitUnshear (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : (slitUnshear Y).det = 1 := by
  rw [slitUnshear, det_firstRowBlock, Fin.cons_zero, det_one, one_mul]

theorem det_diagonal_shearedEntry {w : ℂ} (hw : w ≠ 0) :
    (diagonal (Fin.cons w (Fin.cons w⁻¹ fun _ => 1)) :
      Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).det = 1 := by
  simp [det_diagonal, Fin.prod_univ_succ, hw]

/-- The frame has determinant one. -/
theorem det_slitFrame {Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (h : OffSlit Y) :
    (slitFrame Y).det = 1 := by
  rw [slitFrame, det_mul, det_mul, det_slitUnshear, det_firstColumnShear,
    det_diagonal_shearedEntry (w := shearedEntry Y) (slitShear_spec h).2, one_mul, one_mul]

/-- The frame has the first column of the matrix. -/
theorem slitFrame_apply_zero {Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (h : OffSlit Y)
    (i : Fin (m + 2)) : slitFrame Y i 0 = Y i 0 := by
  have hL : ∀ j, (firstColumnShear (fun i => (slitShear Y * Y) i.succ 0 / shearedEntry Y) *
      diagonal (Fin.cons (shearedEntry Y) (Fin.cons (shearedEntry Y)⁻¹ fun _ => 1)) :
        Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) j 0 = (slitShear Y * Y) j 0 := fun j => by
    rw [mul_diagonal, Fin.cons_zero]
    induction j using Fin.cases with
    | zero => simp [firstColumnShear, shearedEntry]
    | succ j => simp [firstColumnShear, div_mul_cancel₀ _
        (show shearedEntry Y ≠ 0 from (slitShear_spec h).2)]
  rw [slitFrame, Matrix.mul_apply]
  simp only [hL]
  rw [← Matrix.mul_apply, ← mul_assoc, slitUnshear_mul_slitShear, one_mul]

/-- The frame of the identity is the identity. -/
theorem slitFrame_one : slitFrame (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) = 1 := by
  have hs : slitShear (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) = 1 := by
    conv_rhs => rw [← firstRowBlock_eq_self (Y := 1) fun i =>
      Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    rw [Matrix.submatrix_one _ (Fin.succ_injective _), slitShear]
    refine congrArg (fun r => firstRowBlock r 1) (funext fun j => ?_)
    induction j using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm]
  have hu := slitUnshear_mul_slitShear (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
  rw [hs, mul_one] at hu
  have hd : (Fin.cons 1 (Fin.cons 1 fun _ => 1) : Fin (m + 2) → ℂ) = fun _ => 1 :=
    funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => induction i using Fin.cases <;> rfl
  have hc : firstColumnShear (fun _ : Fin (m + 1) => (0 : ℂ)) = 1 := Matrix.ext fun i j => by
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [firstColumnShear, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  simp [slitFrame, shearedEntry, hs, hu, hd, hc, Fin.succ_ne_zero]

/-- The three triangular factors are smooth off the slit. -/
theorem contDiffAt_slitFrame_factors {Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (h : OffSlit Y) :
    ContDiffAt ℝ ∞ (slitUnshear (m := m + 1)) Y ∧
      ContDiffAt ℝ ∞ (fun Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ =>
        firstColumnShear fun i => (slitShear Z * Z) i.succ 0 / shearedEntry Z) Y ∧
      ContDiffAt ℝ ∞ (fun Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ =>
        (diagonal (Fin.cons (shearedEntry Z) (Fin.cons (shearedEntry Z)⁻¹ fun _ => 1)) :
          Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)) Y := by
  have hS := contDiffAt_slitShear (slitShear_spec h).1.ne'
  have hSY : ∀ i j, ContDiffAt ℝ ∞
      (fun Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ => (slitShear Z * Z) i j) Y := fun i j =>
    (contDiffAt_entry _ i j).comp Y (hS.mul contDiffAt_id)
  have hw : shearedEntry Y ≠ 0 := (slitShear_spec h).2
  refine ⟨contDiffAt_firstRowBlock (fun j => ?_) fun i j => contDiffAt_const,
    contDiffAt_of_entries fun i j => ?_, contDiffAt_of_entries fun i j => ?_⟩
  · induction j using Fin.cases with
    | zero => exact contDiffAt_const
    | succ j => exact ((contDiffAt_entry _ 0 j.succ).comp Y hS).neg
  · induction i using Fin.cases with
    | zero => exact contDiffAt_const
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        show ContDiffAt ℝ ∞ (fun Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ =>
          (slitShear Z * Z) i.succ 0 / shearedEntry Z) Y
        simp only [div_eq_mul_inv]
        exact (hSY _ _).mul ((hSY 0 0).inv hw)
      | succ j => exact contDiffAt_const
  · rcases eq_or_ne i j with rfl | hij
    · simp only [diagonal_apply_eq]
      induction i using Fin.cases with
      | zero => exact hSY 0 0
      | succ i =>
        induction i using Fin.cases with
        | zero => exact (hSY 0 0).inv hw
        | succ i => exact contDiffAt_const
    · simp only [diagonal_apply_ne _ hij]
      exact contDiffAt_const

/-- The frame is smooth off the slit. -/
theorem contDiffAt_slitFrame {Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (h : OffSlit Y) :
    ContDiffAt ℝ ∞ (slitFrame (m := m)) Y :=
  (contDiffAt_slitFrame_factors h).1.mul
    ((contDiffAt_slitFrame_factors h).2.1.mul (contDiffAt_slitFrame_factors h).2.2)

/-- Removing the frame leaves a matrix with first column `e₀`. -/
theorem adjugate_slitFrame_mul_apply_zero {Y : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (h : OffSlit Y) (i : Fin (m + 2)) :
    ((slitFrame Y).adjugate * Y) i 0 = if i = 0 then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [← slitFrame_apply_zero h]
  rw [← Matrix.mul_apply, Matrix.adjugate_mul, det_slitFrame h, one_smul, Matrix.one_apply]

/-- **Moving off the slit.** Finitely many smooth images of invertible matrices of dimension
less than `2 n - 1` are moved off the slit by the inverse of one frame. -/
theorem exists_offSlit_adjugate_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F + 1 < 2 * (m + 2)) {ι : Type*} [Countable ι]
    (s : ι → Set F) (f : ι → F → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (hs : ∀ i, IsOpen (s i))
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (s i)) (hdet : ∀ i, ∀ x ∈ s i, (f i x).det ≠ 0) :
    ∃ Y₀, OffSlit Y₀ ∧ ∀ i, ∀ x ∈ s i, OffSlit ((slitFrame Y₀).adjugate * f i x) := by
  let col : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →L[ℝ] Fin (m + 2) → ℂ :=
    ContinuousLinearMap.pi fun i =>
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i 0)
  obtain ⟨v, hv, hne⟩ := exists_mem_forall_smul_ne s (fun i x => col (f i x)) hs
    (fun i => col.contDiff.comp_contDiffOn (hf i)) (by
      rw [Module.finrank_pi_fintype]
      simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega)
    (O := {v | (v 0).im ≠ 0})
    (isOpen_ne_fun (Complex.continuous_im.comp (continuous_apply 0)) continuous_const)
    ⟨fun _ => Complex.I, by simp⟩
  have hY : OffSlit (Matrix.of fun i _ => v i : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :=
    fun h => hv h.1
  refine ⟨_, hY, fun i x hx h => ?_⟩
  set S := slitFrame (Matrix.of fun i _ => v i : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) with hS
  obtain ⟨h1, h2, h3⟩ := h
  set t : ℝ := ((S.adjugate * f i x) 0 0).re
  have hu : ∀ j, (S.adjugate * f i x) j 0 = if j = 0 then (t : ℂ) else 0 := fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [if_pos rfl]
      exact Complex.ext rfl (by simpa using h1)
    · rw [if_neg hj, h3 j hj]
  have hcol : ∀ j, f i x j 0 = (t : ℂ) * v j := fun j => by
    have e : f i x = S * (S.adjugate * f i x) := by
      rw [← mul_assoc, Matrix.mul_adjugate, det_slitFrame hY, one_smul, one_mul]
    rw [e, Matrix.mul_apply]
    simp only [hu, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hS, slitFrame_apply_zero hY, mul_comm]
    rfl
  have ht : t ≠ 0 := fun h0 => hdet i x hx (Matrix.det_eq_zero_of_column_eq_zero 0 fun j => by
    rw [hcol, h0, Complex.ofReal_zero, zero_mul])
  refine hne i x hx t⁻¹ (funext fun j => ?_)
  show (t⁻¹ : ℝ) • f i x j 0 = v j
  rw [hcol, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ht,
    Complex.ofReal_one, one_mul]

end Gauge

end
