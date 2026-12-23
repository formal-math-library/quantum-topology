/-
The curvature of the one-form of a moving word.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.OrbitVelocity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The curvature of the transport form

The one-form of a word of root loops with moving coefficients, multiplied from the left by a moving
matrix `P`, has as its differential the difference of two residues: that of the logarithmic
derivatives of `P` and that of the logarithmic derivatives of `P` times the matrix of the word.

## Main results

* `FurtherProofs.LaszloSection.contDiffOn_transportForm`: the form is smooth.
* `FurtherProofs.LaszloSection.fderiv_transportForm_sub`: its differential.
-/

open FarTopology.ConformalBlocks LaszloLoops LaszloRoute Matrix QuantumRep.SUn

namespace FurtherProofs.LaszloSection

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {n m : WithTop ℕ∞} {J : Set T} {N : ℕ}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))}
  {P : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}

/-- The coefficients of the traces of a family are smooth. -/
theorem contDiffOn_coeff_trace {X : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : IsMatrixFamily n J X) (k : ℤ) : ContDiffOn ℝ n (fun s => (X s).trace.coeff k) J := by
  simp only [Matrix.trace, HahnSeries.coeff_sum]
  exact ContDiffOn.sum fun i _ => (hX i i).1 k

/-- The residue with a fixed loop is smooth in the matrix. -/
theorem contDiffOn_conjugationResidue (hP : IsMatrixFamily n J fun s => (P s).1)
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    ContDiffOn ℝ n (fun s => conjugationResidue (P s) X) J :=
  contDiffOn_coeff_trace ((hP.inv.mul hP.euler).mul (isMatrixFamily_const X)) 0

/-- The residue form is antisymmetric. -/
theorem residueForm_antisymm (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    residueForm X Y = -residueForm Y X := by
  have h : (eulerMatrix (X * Y)).trace.coeff 0 = 0 := by
    simp only [Matrix.trace, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change (LaurentSeries.eulerDerivation ℂ ((X * Y) i i)).coeff 0 = 0
    rw [LaurentSeries.coeff_eulerDerivation, Int.cast_zero, zero_mul]
  rw [eulerMatrix_mul, Matrix.trace_add, HahnSeries.coeff_add, Matrix.trace_mul_comm X] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem mul_smul_matrix (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (a : ℂ) :
    X * a • Y = a • (X * Y) := by
  ext1 i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Finset.smul_sum, ← HahnSeries.C_mul_eq_smul,
    mul_left_comm]

private theorem smul_mul_matrix (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (a : ℂ) :
    a • X * Y = a • (X * Y) := by
  ext1 i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Finset.smul_sum, ← HahnSeries.C_mul_eq_smul,
    mul_assoc]

/-- The residue form of two matrices that move along a third one. -/
theorem residueForm_add_smul (X Y F : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (a b : ℂ) :
    residueForm (X + a • F) (Y + b • F) =
      residueForm X Y + b * residueForm X F - a * residueForm Y F := by
  have h1 (X Y Z : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
      residueForm X (Y + Z) = residueForm X Y + residueForm X Z := by
    rw [residueForm, mul_add, Matrix.trace_add, HahnSeries.coeff_add]
    rfl
  have h2 (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (a : ℂ) :
      residueForm X (a • Y) = a * residueForm X Y := by
    rw [residueForm, mul_smul_matrix, Matrix.trace_smul, HahnSeries.coeff_smul]
    rfl
  have h3 : residueForm F F = 0 := self_eq_neg.1 (residueForm_antisymm F F)
  rw [residueForm_antisymm (X + a • F), h1, h2, residueForm_antisymm _ X, residueForm_antisymm _ F,
    h1, h1, h2, h2, h3, residueForm_antisymm F Y]
  ring

private theorem add_mul_eq_of_derivation {R : Type*} [Ring R] {Q A Q' A' : R} (h : Q * A = 1)
    (h' : Q' * A + Q * A' = 0) (Y Y' : R) :
    Q * ((Y' * Q + Y * Q') * A) = -(Q * Y * Q) * A' + Q * Y' := by
  rw [add_mul, mul_assoc, h, mul_one, mul_assoc, eq_neg_of_add_eq_zero_left h']
  noncomm_ring

/-- The derivative of the residue with a fixed loop. -/
theorem hasLineDerivAt_conjugationResidue (hJ : IsOpen J) (hn : n ≠ 0) {t e : T} (ht : t ∈ J)
    (hP : IsMatrixFamily n J fun s => (P s).1) {P' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (h : HasMatrixDerivAt (fun s => (P s).1) P' t e)
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    HasLineDerivAt ℝ (fun s => conjugationResidue (P s) X)
      (residueForm (P' * ((P t)⁻¹).1) ((P t).1 * X * ((P t)⁻¹).1)) t e := by
  have h1 := ((h.inv hJ hn ht hP).mul hP.inv hP.euler h.euler).mul (hP.inv.mul hP.euler)
    (isMatrixFamily_const X) (hasMatrixDerivAt_const X t e)
  refine (congrArg (HasLineDerivAt ℝ _ · t e) ?_).mp (h1.hasLineDerivAt_coeff_trace 0)
  have h2 : ((P t)⁻¹).1 * (P t).1 = 1 := congrArg Subtype.val (inv_mul_cancel (P t))
  have h3 : eulerMatrix (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) = 0 := by
    simpa using eulerMatrix_mul (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) 1
  generalize ((P t)⁻¹).1 = Q at *
  generalize (P t).1 = A at *
  rw [residueForm, mul_zero, add_zero, eulerMatrix_mul, ← mul_assoc, Matrix.trace_mul_comm _ Q,
    ← mul_assoc _ A, ← mul_assoc Q,
    add_mul_eq_of_derivation h2 (by rw [← eulerMatrix_mul, h2, h3])]

/-- The one-form of a moving word with a moving matrix is smooth, also where the matrix is given on
a part `S` of the parameters only. -/
theorem contDiffOn_transportForm {S : Set T} (hJ : IsOpen J) (hS : S ⊆ J) (hm : m + 1 ≤ n)
    (hL : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J) (hP : IsMatrixFamily m S fun s => (P s).1) :
    ContDiffOn ℝ m (fun s => transportForm s L (P s)) S := by
  induction L generalizing P with
  | nil => exact contDiffOn_const
  | cons f L ih =>
    have hf := hL f List.mem_cons_self
    exact ((contDiffOn_conjugationResidue hP _).smul
      ((hf.fderiv_of_isOpen hJ hm).mono hS)).neg.add
        (ih (fun f hf => hL f (List.mem_cons_of_mem _ hf)) (hP.mul
          (isMatrixFamily_transvection f.1.2 ((hf.of_le (le_self_add.trans hm)).mono hS))))

/-- **The curvature of the transport form.** -/
theorem fderiv_transportForm_sub (hJ : IsOpen J) (hn : 2 ≤ n) {t : T} (ht : t ∈ J)
    (hL : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J) (hP : IsMatrixFamily n J fun s => (P s).1) {u v : T}
    {Pu Pv Qu Qv : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hPu : HasMatrixDerivAt (fun s => (P s).1) Pu t u)
    (hPv : HasMatrixDerivAt (fun s => (P s).1) Pv t v)
    (hQu : HasMatrixDerivAt (fun s => (P s * wordSeries (wordAt L s)).1) Qu t u)
    (hQv : HasMatrixDerivAt (fun s => (P s * wordSeries (wordAt L s)).1) Qv t v) :
    fderiv ℝ (fun s => transportForm s L (P s)) t u v -
        fderiv ℝ (fun s => transportForm s L (P s)) t v u =
      residueForm (Pu * ((P t)⁻¹).1) (Pv * ((P t)⁻¹).1) -
        residueForm (Qu * ((P t * wordSeries (wordAt L t))⁻¹).1)
          (Qv * ((P t * wordSeries (wordAt L t))⁻¹).1) := by
  induction L generalizing P Pu Pv with
  | nil =>
    have h1 : ∀ s, (P s * wordSeries (wordAt [] s)) = P s := fun s => mul_one (P s)
    simp only [h1] at hQu hQv ⊢
    rw [hQu.unique hPu, hQv.unique hPv, sub_self]
    simp [transportForm]
  | cons f L ih =>
    have hf := hL f List.mem_cons_self
    have hL' : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J := fun f hf => hL f (List.mem_cons_of_mem _ hf)
    have hn0 : n ≠ 0 := (zero_lt_two.trans_le hn).ne'
    have h11 : (1 : WithTop ℕ∞) + 1 ≤ n := by rwa [one_add_one_eq_two]
    have hd : DifferentiableAt ℝ f.2.2 t :=
      (hf.differentiableOn hn0).differentiableAt (hJ.mem_nhds ht)
    have hdd : DifferentiableAt ℝ (fderiv ℝ f.2.2) t :=
      ((hf.fderiv_of_isOpen hJ h11).differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds ht)
    set X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
      Matrix.single f.1.1.1 f.1.1.2 (HahnSeries.single f.2.1 1)
    set B : T → SpecialLinearGroup (Fin N) (LaurentSeries ℂ) := fun s =>
      SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 s)) with hB
    have hPB : IsMatrixFamily n J fun s => (P s * B s).1 :=
      hP.mul (isMatrixFamily_transvection f.1.2 hf)
    have hc : DifferentiableAt ℝ (fun s => conjugationResidue (P s) X) t :=
      ((contDiffOn_conjugationResidue hP X).differentiableOn hn0).differentiableAt (hJ.mem_nhds ht)
    have hF : DifferentiableAt ℝ (fun s => transportForm s L (P s * B s)) t :=
      ((contDiffOn_transportForm hJ subset_rfl h11 hL' (hPB.mono (one_le_two.trans hn)
        subset_rfl)).differentiableOn one_ne_zero).differentiableAt (hJ.mem_nhds ht)
    have h1 : ∀ e e', fderiv ℝ (fun s => transportForm s (f :: L) (P s)) t e e' =
        -(fderiv ℝ (fun s => conjugationResidue (P s) X) t e * fderiv ℝ f.2.2 t e' +
          conjugationResidue (P t) X * fderiv ℝ (fderiv ℝ f.2.2) t e e') +
            fderiv ℝ (fun s => transportForm s L (P s * B s)) t e e' := fun e e' => by
      have h2 := ((hc.hasFDerivAt.smul hdd.hasFDerivAt).neg.add hF.hasFDerivAt).fderiv
      have h3 := congrArg (fun Y => Y e e') h2
      refine h3.trans ?_
      simp only [_root_.add_apply, _root_.neg_apply, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, smul_eq_mul]
      rw [add_comm (_ * _)]
    have h2 : ∀ {e P'}, HasMatrixDerivAt (fun s => (P s).1) P' t e →
        fderiv ℝ (fun s => conjugationResidue (P s) X) t e =
          residueForm (P' * ((P t)⁻¹).1) ((P t).1 * X * ((P t)⁻¹).1) := fun h => by
      rw [← hc.lineDeriv_eq_fderiv]
      exact (hasLineDerivAt_conjugationResidue hJ hn0 ht hP h X).lineDeriv
    have h3 : fderiv ℝ (fderiv ℝ f.2.2) t u v = fderiv ℝ (fderiv ℝ f.2.2) t v u :=
      ((hf.contDiffAt (hJ.mem_nhds ht)).isSymmSndFDerivAt (by simpa using hn)).eq u v
    have h4 : ∀ {e P'}, HasMatrixDerivAt (fun s => (P s).1) P' t e →
        HasMatrixDerivAt (fun s => (P s * B s).1)
          (P' * (B t).1 + (P t).1 * (fderiv ℝ f.2.2 t e • X)) t e := fun {e P'} h => by
      have h5 := h.mul hP (isMatrixFamily_transvection f.1.2 hf)
        (hasMatrixDerivAt_transvection (m := f.2.1) f.1.2 (hd.hasFDerivAt.hasLineDerivAt e))
      rwa [single_monomial_eq_smul] at h5
    have h5 : ∀ s, P s * B s * wordSeries (wordAt L s) = P s * wordSeries (wordAt (f :: L) s) :=
      fun s => by simp only [wordAt, List.map_cons, wordSeries_cons, mul_assoc, hB]
    have h6 : (fun s => (P s * B s * wordSeries (wordAt L s)).1) = fun s =>
        (P s * wordSeries (wordAt (f :: L) s)).1 := funext fun s => congrArg Subtype.val (h5 s)
    have h7 := ih hL' hPB (h4 hPu) (h4 hPv) (by rw [h6]; exact hQu) (by rw [h6]; exact hQv)
    rw [h5] at h7
    have h8 : ∀ (P' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (a : ℂ),
        (P' * (B t).1 + (P t).1 * (a • X)) * ((P t * B t)⁻¹).1 =
          P' * ((P t)⁻¹).1 + a • ((P t).1 * X * ((P t)⁻¹).1) := fun P' a => by
      have h9 : ((P t * B t)⁻¹).1 = ((B t)⁻¹).1 * ((P t)⁻¹).1 :=
        congrArg Subtype.val (mul_inv_rev (P t) (B t))
      have h10 : (B t).1 * ((B t)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (B t))
      have h11 : X * (B t).1 = X := by
        change _ * (1 + Matrix.single _ _ _) = _
        rw [mul_add, mul_one, single_mul_single_of_ne (h := f.1.2.symm), add_zero]
      have h12 : X * ((B t)⁻¹).1 = X := by
        conv_lhs => rw [← h11, mul_assoc, h10, mul_one]
      rw [h9, add_mul, mul_assoc P', ← mul_assoc (B t).1, h10, one_mul, mul_smul_matrix,
        smul_mul_matrix, ← mul_assoc (_ * X), mul_assoc _ X, h12]
    rw [h8, h8, residueForm_add_smul] at h7
    rw [h1, h1, h2 hPu, h2 hPv, h3]
    linear_combination h7

end FurtherProofs.LaszloSection
