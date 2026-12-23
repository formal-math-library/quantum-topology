/-
Splittings into lines and pairs of transverse flags.
-/
import Canon.Lemmas.FurtherNotions.Anosov.BoundaryFlag

/-!
# Splittings into lines and pairs of flags

Projections to `m` lines that split `ℝᵐ`, in an order, give a flag: its members are the sums of the
first lines.  The reversed order gives a transverse flag, and the two flags determine the lines.
The flags depend continuously on the projections, and the projections on the flags.

## Main definitions

* `FurtherNotions.FlowSpace.IsLineSplitting P`: the matrices `P` project to lines that split `ℝᵐ`.
* `FurtherNotions.FlowSpace.lineFlag P`: the flag of the sums of the first lines.
* `FurtherNotions.FlowSpace.pairLine F G i`: the projection to the `i`-th line of two transverse flags.

## Main results

* `FurtherNotions.FlowSpace.lineFlag_eq_lineFlag_iff`
* `FurtherNotions.FlowSpace.continuous_lineFlag`
* `FurtherNotions.FlowSpace.continuousAt_pairLine`
-/

open Matrix FockGoncharov Topology Filter GarsideBaxter.HigherTeichmuller FurtherNotions.Anosov
open scoped MatrixGroups

namespace FurtherNotions.FlowSpace

variable {m : ℕ} {P P' : Fin m → Matrix (Fin m) (Fin m) ℝ} {F F' G : RealFlag m}

/-- The matrices `P` are the projections to `m` lines that split `ℝᵐ`. -/
structure IsLineSplitting (P : Fin m → Matrix (Fin m) (Fin m) ℝ) : Prop where
  mul_eq : ∀ i j, P i * P j = if i = j then P i else 0
  trace_eq : ∀ i, (P i).trace = 1

/-! ### Frames -/

theorem IsLineSplitting.exists_isLineFrame (hP : IsLineSplitting P) : ∃ f, IsLineFrame P f :=
  Anosov.exists_isLineFrame hP.mul_eq hP.trace_eq

/-- A frame determines the projections. -/
theorem isLineFrame_iff {f : GL (Fin m) ℝ} :
    IsLineFrame P f ↔ ∀ i, P i = f.val * single i i 1 * f⁻¹.val :=
  forall_congr' fun _ => (Units.eq_mul_inv_iff_mul_eq f).symm

theorem isLineSplitting_of_isLineFrame {f : GL (Fin m) ℝ} (h : IsLineFrame P f) :
    IsLineSplitting P := by
  have h := isLineFrame_iff.1 h
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have h1 : P i * P j = f.val * (single i i 1 * single j j 1) * f⁻¹.val := by
      rw [h i, h j]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [h1]
    split_ifs with hij
    · subst hij
      rw [single_mul_single_same, mul_one, h i]
    · rw [single_mul_single_of_ne _ _ _ _ hij, mul_zero, zero_mul]
  · rw [h i, trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, trace_single_eq_same]

theorem IsLineSplitting.sum_eq (hP : IsLineSplitting P) : ∑ i, P i = 1 := by
  obtain ⟨f, hf⟩ := hP.exists_isLineFrame
  simp only [isLineFrame_iff.1 hf]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_one, mul_one, Units.mul_inv]

/-- The matrix carries a frame to a frame of the conjugate projections. -/
theorem _root_.FurtherNotions.Anosov.IsLineFrame.mul {f : GL (Fin m) ℝ} (h : IsLineFrame P f)
    (A : GL (Fin m) ℝ) : IsLineFrame (fun i => A.val * P i * A⁻¹.val) (A * f) := fun i => by
  rw [Units.val_mul, mul_assoc, ← mul_assoc A⁻¹.val, Units.inv_mul, one_mul, mul_assoc, h i,
    mul_assoc]

/-- The reversed frame belongs to the reversed order. -/
theorem _root_.FurtherNotions.Anosov.IsLineFrame.rev {f : GL (Fin m) ℝ} (h : IsLineFrame P f) :
    IsLineFrame (fun i => P i.rev) (f * revFrame) := fun i => by
  rw [Units.val_mul, ← mul_assoc, h i.rev, mul_assoc, mul_assoc, mul_coe_revFrame, coe_revFrame_mul]
  congr 1
  ext a b
  simp [single_apply, Fin.rev_eq_iff]

theorem IsLineSplitting.rev (hP : IsLineSplitting P) : IsLineSplitting fun i => P i.rev :=
  let ⟨_, hf⟩ := hP.exists_isLineFrame
  isLineSplitting_of_isLineFrame hf.rev

/-! ### The flag of a splitting -/

open Classical in
/-- The flag whose members are the sums of the first lines. -/
noncomputable def lineFlag (P : Fin m → Matrix (Fin m) (Fin m) ℝ) : RealFlag m :=
  if h : ∃ f, IsLineFrame P f then h.choose • plusFlag m else plusFlag m

theorem lineFlag_eq {f : GL (Fin m) ℝ} (h : IsLineFrame P f) : lineFlag P = f • plusFlag m := by
  have h' : ∃ f, IsLineFrame P f := ⟨f, h⟩
  rw [lineFlag, dif_pos h', ← inv_smul_eq_iff, smul_smul]
  exact smul_plusFlag_of_isDiag (h.isDiag h'.choose_spec)

theorem lineFlag_rev_eq {f : GL (Fin m) ℝ} (h : IsLineFrame P f) :
    lineFlag (fun i => P i.rev) = f • minusFlag m := by
  rw [lineFlag_eq h.rev, mul_smul, ← minusFlag_eq_smul_plusFlag]

/-- The matrices carry the flag of a splitting to the flag of the conjugate one. -/
theorem lineFlag_conj (hP : IsLineSplitting P) (A : GL (Fin m) ℝ) :
    lineFlag (fun i => A.val * P i * A⁻¹.val) = A • lineFlag P := by
  obtain ⟨f, hf⟩ := hP.exists_isLineFrame
  rw [lineFlag_eq hf, lineFlag_eq (hf.mul A), mul_smul]

/-- Two splittings have one flag when the later lines of the one have no part in the earlier lines
of the other. -/
theorem lineFlag_eq_lineFlag_iff (hP : IsLineSplitting P) (hP' : IsLineSplitting P') :
    lineFlag P = lineFlag P' ↔ ∀ i j, i < j → P' j * P i = 0 := by
  obtain ⟨f, hf⟩ := hP.exists_isLineFrame
  obtain ⟨f', hf'⟩ := hP'.exists_isLineFrame
  rw [lineFlag_eq hf, lineFlag_eq hf', ← inv_smul_eq_iff, smul_smul, smul_plusFlag_eq_self_iff]
  have h1 (i j) : P' j * P i = f'.val * single j i ((f'⁻¹ * f).val j i) * f⁻¹.val := by
    rw [isLineFrame_iff.1 hf, isLineFrame_iff.1 hf']
    have h2 : single j j 1 * (f'⁻¹ * f).val * single i i 1 = single j i ((f'⁻¹ * f).val j i) := by
      rw [single_mul_mul_single, one_mul, mul_one]
    rw [← h2, Units.val_mul]
    simp only [mul_assoc]
  have h2 (i j) : P' j * P i = 0 ↔ (f'⁻¹ * f).val j i = 0 := by
    rw [h1]
    constructor
    · intro h
      have h3 := congrArg (fun M => (f'⁻¹.val * M * f.val) j i) h
      simpa [mul_assoc] using h3
    · intro h
      rw [h, single_zero, mul_zero, zero_mul]
  exact ⟨fun h i j hij => (h2 i j).2 (h hij), fun h j i hij => (h2 i j).1 (h i j hij)⟩

/-- The flag depends continuously on the projections. -/
theorem continuous_lineFlag {X : Type*} [TopologicalSpace X]
    {P : X → Fin m → Matrix (Fin m) (Fin m) ℝ} (hP : ∀ x, IsLineSplitting (P x))
    (hc : ∀ i, Continuous fun x => P x i) : Continuous fun x => lineFlag (P x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨f, hf⟩ := (hP x₀).exists_isLineFrame
  -- the frame over `x₀`, projected to the lines over `x`
  let M (x : X) : Matrix (Fin m) (Fin m) ℝ := ∑ j, P x j * f.val * single j j 1
  have hM : Continuous M := continuous_finsetSum _ fun j _ =>
    ((hc j).mul continuous_const).mul continuous_const
  have hM0 : M x₀ = f.val := by
    have h : ∀ j, P x₀ j * f.val * single j j 1 = f.val * single j j 1 := fun j => by
      rw [hf j, mul_assoc, single_mul_single_same, mul_one]
    simp only [M, h]
    rw [← Finset.mul_sum, sum_single_one, mul_one]
  have hdet : ∀ᶠ x in 𝓝 x₀, (M x).det ≠ 0 := hM.matrix_det.continuousAt.eventually_ne <| by
    rw [hM0]
    exact (f.isUnit.map detMonoidHom).ne_zero
  have hframe : ∀ x (h : (M x).det ≠ 0), IsLineFrame (P x) (GeneralLinearGroup.mkOfDetNeZero _ h) :=
    fun x h i => by
      show P x i * M x = M x * single i i 1
      simp only [M, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, (hP x).mul_eq]
      simp only [mul_assoc, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i), Finset.sum_eq_single i]
      · rw [single_mul_single_same, mul_one]
      · intro j _ hj
        rw [single_mul_single_of_ne _ _ _ _ hj, mul_zero, mul_zero]
      · simp
  classical
  let N (x : X) : GL (Fin m) ℝ :=
    if h : (M x).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1
  have hN : ContinuousAt N x₀ := by
    refine isInducing_coe.continuousAt_iff.2 (hM.continuousAt.congr ?_)
    filter_upwards [hdet] with x hx
    simp only [N, dif_pos hx, Function.comp_apply]
    rfl
  refine (QuotientGroup.continuous_mk.continuousAt.comp hN).congr ?_
  filter_upwards [hdet] with x hx
  simp only [Function.comp_apply, N, dif_pos hx]
  rw [lineFlag_eq (hframe x hx), coe_eq_smul_plusFlag]

/-! ### The lines of two transverse flags -/

open Classical in
/-- The projection to the `i`-th line of two transverse flags: the intersection of a member of the
first flag and a member of the second one, along the other such lines. -/
noncomputable def pairLine (F G : RealFlag m) (i : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  if h : IsTransverse F G then h.choose⁻¹.val * single i i 1 * h.choose.val else 0

theorem isLineFrame_pairLine {g : GL (Fin m) ℝ} (hF : g • F = plusFlag m)
    (hG : g • G = minusFlag m) : IsLineFrame (pairLine F G) g⁻¹ := by
  have h : IsTransverse F G := ⟨g, hF, hG⟩
  intro i
  rw [pairLine, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = g' at h1 h2 ⊢
  have hd : (g' * g⁻¹).val.IsDiag := isDiag_of_smul_eq_self
    (by rw [mul_smul, inv_smul_eq_iff.2 hF.symm, h1])
    (by rw [mul_smul, inv_smul_eq_iff.2 hG.symm, h2])
  have hcomm : single i i 1 * (g' * g⁻¹).val = (g' * g⁻¹).val * single i i 1 := by
    rw [← hd.diagonal_diag]
    ext a b
    simp only [diagonal_mul, mul_diagonal, single_apply]
    split_ifs with hab
    · rw [← hab.1, ← hab.2, mul_comm]
    · simp
  rw [mul_assoc, mul_assoc, ← Units.val_mul, hcomm, Units.val_mul, ← mul_assoc, ← mul_assoc,
    Units.inv_mul, one_mul]

theorem isLineSplitting_pairLine (h : IsTransverse F G) : IsLineSplitting (pairLine F G) :=
  let ⟨_, hF, hG⟩ := h
  isLineSplitting_of_isLineFrame (isLineFrame_pairLine hF hG)

/-- The flags of a splitting are transverse. -/
theorem IsLineSplitting.isTransverse (hP : IsLineSplitting P) :
    IsTransverse (lineFlag P) (lineFlag fun i => P i.rev) := by
  obtain ⟨f, hf⟩ := hP.exists_isLineFrame
  exact ⟨f⁻¹, by rw [lineFlag_eq hf, inv_smul_smul], by rw [lineFlag_rev_eq hf, inv_smul_smul]⟩

/-- A splitting is that of its flags. -/
theorem IsLineSplitting.pairLine_eq (hP : IsLineSplitting P) :
    pairLine (lineFlag P) (lineFlag fun i => P i.rev) = P := by
  obtain ⟨f, hf⟩ := hP.exists_isLineFrame
  have h := isLineFrame_pairLine (F := lineFlag P) (G := lineFlag fun i => P i.rev) (g := f⁻¹)
    (by rw [lineFlag_eq hf, inv_smul_smul]) (by rw [lineFlag_rev_eq hf, inv_smul_smul])
  rw [inv_inv] at h
  exact funext fun i => (isLineFrame_iff.1 h i).trans (isLineFrame_iff.1 hf i).symm

/-- The lines of the translates. -/
theorem pairLine_smul (h : IsTransverse F G) (A : GL (Fin m) ℝ) (i : Fin m) :
    pairLine (A • F) (A • G) i = A.val * pairLine F G i * A⁻¹.val := by
  obtain ⟨g, hF, hG⟩ := h
  have h1 := isLineFrame_pairLine (F := A • F) (G := A • G) (g := g * A⁻¹)
    (by rw [mul_smul, inv_smul_smul, hF]) (by rw [mul_smul, inv_smul_smul, hG])
  have h2 := (isLineFrame_pairLine hF hG).mul A
  rw [_root_.mul_inv_rev, inv_inv] at h1
  exact (isLineFrame_iff.1 h1 i).trans (isLineFrame_iff.1 h2 i).symm

/-- The lines depend continuously on the two flags. -/
theorem continuousAt_pairLine (h : IsTransverse F G) (i : Fin m) :
    ContinuousAt (fun q : RealFlag m × RealFlag m => pairLine q.1 q.2 i) (F, G) := by
  obtain ⟨g, hF, hG⟩ := h
  obtain ⟨N, hN, -, hNq⟩ := exists_normalisation hF hG
  have h1 : ContinuousAt (fun q => (N q)⁻¹.val * single i i 1 * (N q).val) (F, G) :=
    ((Units.continuous_val.continuousAt.comp hN.inv).mul continuousAt_const).mul
      (Units.continuous_val.continuousAt.comp hN)
  refine h1.congr ?_
  filter_upwards [hNq] with q hq
  have h2 := isLineFrame_iff.1 (isLineFrame_pairLine hq.1 hq.2) i
  rw [inv_inv] at h2
  exact h2.symm

end FurtherNotions.FlowSpace
