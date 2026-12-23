/-
The vectors of moving words of root loops.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Words
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Canon.Lemmas.FurtherProofs.LaszloSection.MatrixFamily

/-!
# The vectors of moving words

When the coefficients of a word of root loops depend on parameters its vector on the vacuum module
moves with the loop of the logarithmic derivative of its matrix, up to a multiple of itself.  For
every matrix `P` this multiple is a one-form of the parameters, the sum of the residues of the
factors with the logarithmic differentials of the products before them, less the residue of `P`.

## Main definitions

* `FurtherProofs.LaszloSection.wordSeries`: the matrix of a word.
* `FurtherProofs.LaszloSection.wordVelocity`: its logarithmic derivative.
* `FurtherProofs.LaszloSection.transportForm`: the one-form.

## Main result

* `FurtherProofs.LaszloSection.hasWeakLineDerivAt_loopOrbitVector`
-/

open FarTopology.ConformalBlocks LaszloLoops LaszloRoute Matrix QuantumRep.SUn Module.End
open CFT LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FurtherProofs.LaszloSection

section LocExp

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {n : WithTop ℕ∞} {J : Set T}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {D : Module.End ℂ V}

/-- The exponential of a multiple of a locally nilpotent endomorphism as a finite sum. -/
theorem locExp_smul_apply {u : V} {m : ℕ} (hm : (D ^ m) u = 0) (a : ℂ)
    (h : ∀ v, ∃ n, ((a • D) ^ n) v = 0) :
    locExp (a • D) h u = ∑ k ∈ Finset.range m, ((k.factorial : ℂ)⁻¹ * a ^ k) • (D ^ k) u := by
  rw [locExp_apply_eq_truncExp h (N := m) (by rw [smul_pow, LinearMap.smul_apply, hm, smul_zero])
    le_rfl, truncExp_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_pow, LinearMap.smul_apply, smul_smul]

/-- The exponentials of the multiples of a locally nilpotent endomorphism move vectors in families
of finite type. -/
theorem locExp_smul_mem_finiteFamilies (hD : ∀ v, ∃ n, (D ^ n) v = 0) {a : T → ℂ}
    (ha : ContDiffOn ℝ n a J) (h : ∀ s v, ∃ n, ((a s • D) ^ n) v = 0) (u : V) :
    (fun s => locExp (a s • D) (h s) u) ∈ finiteFamilies V n J := by
  obtain ⟨m, hm⟩ := hD u
  have e : (fun s => locExp (a s • D) (h s) u) =
      ∑ k ∈ Finset.range m, fun s => ((k.factorial : ℂ)⁻¹ * a s ^ k) • (D ^ k) u := by
    funext s
    rw [locExp_smul_apply hm, Finset.sum_apply]
  rw [e]
  exact sum_mem fun k _ => smul_mem_finiteFamilies (contDiffOn_const.mul (ha.pow k)) _

/-- The derivative of the exponentials of the multiples of a locally nilpotent endomorphism. -/
theorem hasWeakLineDerivAt_locExp_smul (hD : ∀ v, ∃ n, (D ^ n) v = 0) {a : T → ℂ} {a' : ℂ}
    {t e : T} (ha : HasLineDerivAt ℝ a a' t e) (h : ∀ s v, ∃ n, ((a s • D) ^ n) v = 0) (u : V) :
    HasWeakLineDerivAt (fun s => locExp (a s • D) (h s) u)
      (a' • D (locExp (a t • D) (h t) u)) t e := by
  obtain ⟨m, hm⟩ := hD u
  have hm' : (D ^ (m + 1)) u = 0 := by rw [pow_succ', Module.End.mul_apply, hm, map_zero]
  intro φ
  have e1 : (fun s => φ (locExp (a s • D) (h s) u)) = fun s =>
      ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℂ)⁻¹ * a s ^ k) * φ ((D ^ k) u) := by
    funext s
    rw [locExp_smul_apply hm', map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [e1, locExp_smul_apply hm, map_sum, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  have h1 : ∀ k : ℕ, HasLineDerivAt ℝ (fun s => ((k.factorial : ℂ)⁻¹ * a s ^ k) * φ ((D ^ k) u))
      ((k.factorial : ℂ)⁻¹ * (k * a t ^ (k - 1) * a') * φ ((D ^ k) u)) t e := fun k => by
    have h2 := ((HasDerivAt.fun_pow ha k).const_mul (k.factorial : ℂ)⁻¹).mul_const (φ ((D ^ k) u))
    rwa [zero_smul, add_zero] at h2
  refine (HasDerivAt.fun_sum fun k _ => h1 k).congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h4 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [Nat.factorial_succ, pow_succ', Module.End.mul_apply, Nat.add_sub_cancel]
  push_cast
  field_simp

end LocExp

variable {N : ℕ}

/-- The matrix over the Laurent series of a word of root loops. -/
def wordSeries (w : List (RootFactor N)) : SpecialLinearGroup (Fin N) (LaurentSeries ℂ) :=
  seriesMatrix (w.map monomialFactor)

/-- The matrix of the first factor of a word. -/
theorem wordSeries_cons (f : RootFactor N) (w : List (RootFactor N)) : wordSeries (f :: w) =
    SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 f.2.2) * wordSeries w := by
  rw [wordSeries, wordSeries, List.map_cons, seriesMatrix, List.map_cons, List.prod_cons]
  rfl

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The logarithmic derivative at `t` along `e` of the matrix of a word whose coefficients depend on
parameters. -/
def wordVelocity (t e : T) : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ)) →
    Matrix (Fin N) (Fin N) (LaurentSeries ℂ)
  | [] => 0
  | f :: L => single f.1.1.1 f.1.1.2 (HahnSeries.single f.2.1 (fderiv ℝ f.2.2 t e)) +
      (SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 t))).1 *
        wordVelocity t e L *
        ((SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 t)))⁻¹).1

/-- The one-form of a word whose coefficients depend on parameters, multiplied from the left by a
matrix `P`: the sum over the factors of the differential of the coefficient times the residue of the
root loop with the logarithmic differential of the product before it. -/
def transportForm (t : T) : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ)) →
    SpecialLinearGroup (Fin N) (LaurentSeries ℂ) → T →L[ℝ] ℂ
  | [], _ => 0
  | f :: L, P => -(conjugationResidue P (single f.1.1.1 f.1.1.2 (HahnSeries.single f.2.1 1)) •
      fderiv ℝ f.2.2 t) + transportForm t L
        (P * SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 t)))

variable {n : WithTop ℕ∞} {J : Set T} {i j : Fin N} {m : ℤ}

/-- The transvections with a moving monomial are a family. -/
theorem isMatrixFamily_transvection (hij : i ≠ j) {x : T → ℂ} (hx : ContDiffOn ℝ n x J) :
    IsMatrixFamily n J fun s =>
      (SpecialLinearGroup.transvection hij (HahnSeries.single m (x s))).1 := fun a b => by
  refine IsSeriesFamily.add (IsSeriesFamily.const ((1 : Matrix _ _ (LaurentSeries ℂ)) a b)) ?_
  simp only [single_apply]
  split_ifs
  · refine ⟨fun k => ?_, m, fun t k hk => HahnSeries.coeff_single_of_ne hk.ne⟩
    simp only [HahnSeries.coeff_single]
    split_ifs
    · exact hx
    · exact contDiffOn_const
  · exact IsSeriesFamily.const 0

/-- The derivative of the transvections with a moving monomial. -/
theorem hasMatrixDerivAt_transvection (hij : i ≠ j) {x : T → ℂ} {x' : ℂ} {t e : T}
    (hx : HasLineDerivAt ℝ x x' t e) : HasMatrixDerivAt
      (fun s => (SpecialLinearGroup.transvection hij (HahnSeries.single m (x s))).1)
      (single i j (HahnSeries.single m x')) t e := fun a b k => by
  have h : (fun s => ((SpecialLinearGroup.transvection hij
      (HahnSeries.single m (x s))).1 a b).coeff k) = fun s =>
        ((1 : Matrix _ _ (LaurentSeries ℂ)) a b).coeff k +
          (single i j (HahnSeries.single m (x s)) a b).coeff k := rfl
  rw [h]
  refine HasDerivAt.const_add _ ?_
  simp only [single_apply]
  split_ifs
  · simp only [HahnSeries.coeff_single]
    split_ifs
    · exact hx
    · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

variable {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))}

/-- The matrices of a word whose coefficients depend on parameters are a family. -/
theorem isMatrixFamily_wordSeries (hL : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J) :
    IsMatrixFamily n J fun s => (wordSeries (wordAt L s)).1 := by
  induction L with
  | nil => exact isMatrixFamily_const 1
  | cons f L ih =>
    simp only [wordAt, List.map_cons, wordSeries_cons]
    exact (isMatrixFamily_transvection f.1.2 (hL f List.mem_cons_self)).mul
      (ih fun f hf => hL f (List.mem_cons_of_mem _ hf))

/-- **The derivative of the matrix of a word.** -/
theorem hasMatrixDerivAt_wordSeries (hJ : IsOpen J) (hn : n ≠ 0) {t : T} (ht : t ∈ J)
    (hL : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J) (e : T) :
    HasMatrixDerivAt (fun s => (wordSeries (wordAt L s)).1)
      (wordVelocity t e L * (wordSeries (wordAt L t)).1) t e := by
  induction L with
  | nil =>
    simp only [wordVelocity, zero_mul]
    exact hasMatrixDerivAt_const _ t e
  | cons f L ih =>
    have hf := hL f List.mem_cons_self
    have hL' : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J := fun f hf => hL f (List.mem_cons_of_mem _ hf)
    have hd : HasLineDerivAt ℝ f.2.2 (fderiv ℝ f.2.2 t e) t e :=
      ((hf.differentiableOn hn).differentiableAt (hJ.mem_nhds ht)).hasFDerivAt.hasLineDerivAt e
    have h := (hasMatrixDerivAt_transvection (m := f.2.1) f.1.2 hd).mul
      (isMatrixFamily_transvection f.1.2 hf) (isMatrixFamily_wordSeries hL') (ih hL')
    simp only [wordAt, List.map_cons, wordSeries_cons, wordVelocity]
    refine (congrArg (HasMatrixDerivAt _ · t e) ?_).mp h
    set A := SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 t))
    have h1 : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have h2 : Matrix.single f.1.1.1 f.1.1.2 (HahnSeries.single f.2.1 (fderiv ℝ f.2.2 t e)) * A.1 =
        Matrix.single f.1.1.1 f.1.1.2 (HahnSeries.single f.2.1 (fderiv ℝ f.2.2 t e)) := by
      change _ * (1 + Matrix.single _ _ _) = _
      rw [mul_add, mul_one, single_mul_single_of_ne (h := f.1.2.symm), add_zero]
    change _ = _ * (A.1 * _)
    rw [add_mul, ← mul_assoc (Matrix.single _ _ _), h2]
    congr 1
    rw [mul_assoc (A.1 * _), ← mul_assoc (A⁻¹).1, h1, one_mul, mul_assoc]
    rfl

/-- The logarithmic derivative of a word is traceless. -/
theorem trace_wordVelocity (t e : T) : (wordVelocity t e L).trace = 0 := by
  induction L with
  | nil => exact Matrix.trace_zero _ _
  | cons f L ih =>
    set A := SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 t)) with hA
    have h1 : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    rw [wordVelocity, ← hA, Matrix.trace_add, Matrix.trace_mul_comm, ← mul_assoc, trace_single,
      if_neg f.1.2, zero_add, h1, one_mul, ih]

/-- The residue is additive in the loop. -/
theorem conjugationResidue_add (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ))
    (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    conjugationResidue P (X + Y) = conjugationResidue P X + conjugationResidue P Y := by
  rw [conjugationResidue, mul_add, Matrix.trace_add, HahnSeries.coeff_add]
  rfl

/-- The residue is homogeneous in the loop. -/
theorem conjugationResidue_smul (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) (a : ℂ)
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    conjugationResidue P (a • X) = a * conjugationResidue P X := by
  have h (Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : Y * a • X = a • (Y * X) := by
    ext1 i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Finset.smul_sum, ← HahnSeries.C_mul_eq_smul,
      mul_left_comm]
  rw [conjugationResidue, h, Matrix.trace_smul, HahnSeries.coeff_smul]
  rfl

/-- The residue of a conjugate. -/
theorem conjugationResidue_mul (P A : SpecialLinearGroup (Fin N) (LaurentSeries ℂ))
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : conjugationResidue (P * A) X =
      conjugationResidue P (A.1 * X * (A⁻¹).1) + conjugationResidue A X := by
  have h1 : (P⁻¹).1 * P.1 = 1 := congrArg Subtype.val (inv_mul_cancel P)
  have h2 : ((P * A)⁻¹).1 = (A⁻¹).1 * (P⁻¹).1 := congrArg Subtype.val (mul_inv_rev P A)
  simp only [conjugationResidue, h2, show (P * A).1 = P.1 * A.1 from rfl, eulerMatrix_mul]
  generalize (P⁻¹).1 = Q at *
  generalize (A⁻¹).1 = B at *
  generalize P.1 = P at *
  generalize A.1 = A at *
  rw [mul_add, add_mul, Matrix.trace_add, HahnSeries.coeff_add,
    show B * Q * (P * eulerMatrix A) * X = B * (Q * P) * eulerMatrix A * X by simp only [mul_assoc],
    h1, mul_one, show B * Q * (eulerMatrix P * A) * X = B * (Q * eulerMatrix P * (A * X)) by
      simp only [mul_assoc], Matrix.trace_mul_comm B]
  simp only [mul_assoc]

variable (hN : 2 ≤ N) (K : ℕ)

omit hN K in
/-- A matrix with one monomial entry as a multiple. -/
theorem single_monomial_eq_smul (i j : Fin N) (m : ℤ) (a : ℂ) :
    Matrix.single i j (HahnSeries.single m a) =
      a • Matrix.single i j (HahnSeries.single m (1 : ℂ)) := by
  rw [Matrix.smul_single]
  congr 1
  ext k
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  simp

/-- A multiple of the action of a root loop as the action of a matrix. -/
theorem smul_rootLoop [NeZero N] (hij : i ≠ j) (a : ℂ) :
    a • (vacuumRep hN K).toLieHom (rootLoop _ _ i j hij m) =
      matrixAction (vacuumRep hN K) (Matrix.single i j (HahnSeries.single m a)) := by
  rw [single_monomial_eq_smul, map_smul, matrixAction_single hij]
  rfl

/-- The vectors of a word whose coefficients depend on parameters are a family of finite type. -/
theorem loopOrbitVector_mem_finiteFamilies (hL : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J) :
    (fun s => loopOrbitVector hN K (wordAt L s)) ∈ finiteFamilies (vacuumModule hN K) n J := by
  induction L with
  | nil => exact const_mem_finiteFamilies _
  | cons f L ih =>
    refine operator_mem_finiteFamilies (T := fun s => locExp (f.2.2 s • _) _) (fun v => ?_)
      (ih fun f hf => hL f (List.mem_cons_of_mem _ hf))
    exact locExp_smul_mem_finiteFamilies
      (slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K) _ _ f.1.2 f.2.1)
      (hL f List.mem_cons_self) _ v

/-- **The derivative of the vector of a word**: the action of the logarithmic derivative of its
matrix, up to a multiple of the vector, which for every matrix `P` is the one-form. -/
theorem hasWeakLineDerivAt_loopOrbitVector [NeZero N] (hJ : IsOpen J) (hn : n ≠ 0) {t : T}
    (ht : t ∈ J) (hL : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J) (e : T)
    (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) :
    HasWeakLineDerivAt (fun s => loopOrbitVector hN K (wordAt L s))
      (matrixAction (vacuumRep hN K) (wordVelocity t e L) (loopOrbitVector hN K (wordAt L t)) -
        (K * (transportForm t L P e + conjugationResidue P (wordVelocity t e L))) •
          loopOrbitVector hN K (wordAt L t)) t e := by
  induction L generalizing P with
  | nil =>
    simp only [wordVelocity, transportForm, conjugationResidue, map_zero, LinearMap.zero_apply,
      mul_zero, Matrix.trace_zero, HahnSeries.coeff_zero, _root_.zero_apply, add_zero,
      zero_smul, sub_zero]
    exact hasWeakLineDerivAt_const _ t e
  | cons f L ih =>
    have hf := hL f List.mem_cons_self
    have hL' : ∀ f ∈ L, ContDiffOn ℝ n f.2.2 J := fun f hf => hL f (List.mem_cons_of_mem _ hf)
    have hd : HasLineDerivAt ℝ f.2.2 (fderiv ℝ f.2.2 t e) t e :=
      ((hf.differentiableOn hn).differentiableAt (hJ.mem_nhds ht)).hasFDerivAt.hasLineDerivAt e
    set A := SpecialLinearGroup.transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 t)) with hA
    let D : Module.End ℂ (vacuumModule hN K) :=
      (vacuumRep hN K).toLieHom (rootLoop _ _ f.1.1.1 f.1.1.2 f.1.2 f.2.1)
    have hD : ∀ u, ∃ n, (D ^ n) u = 0 :=
      slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K) _ _ f.1.2 f.2.1
    have hs : ∀ s u, ∃ n, ((f.2.2 s • D) ^ n) u = 0 := fun s u => by
      obtain ⟨n, hn⟩ := hD u
      exact ⟨n, by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]⟩
    have hE := isLoopOperator_transvection f.1.2 (HahnSeries.single f.2.1 (f.2.2 t))
      (exists_vacuumRep_pow_eq_zero hN K f.1.2 _)
    simp only [← matrixAction_single f.1.2, ← smul_rootLoop hN K f.1.2] at hE
    intro φ
    have h := hasLineDerivAt_apply_family hJ hn (φ := fun s => φ ∘ₗ locExp (f.2.2 s • D) (hs s))
      ht (fun v => hasWeakLineDerivAt_locExp_smul hD hd hs v φ)
      (loopOrbitVector_mem_finiteFamilies hN K hL') (ih hL' (P * A))
    have h2 := hE.apply_eq (trace_wordVelocity t e (L := L)) (loopOrbitVector hN K (wordAt L t))
    refine (congrArg (HasLineDerivAt ℝ _ · t e) ?_).mp h
    set u := loopOrbitVector hN K (wordAt L t)
    set v := locExp (f.2.2 t • D) (hs t) u
    have h3 : fderiv ℝ f.2.2 t e • D v = matrixAction (vacuumRep hN K)
        (Matrix.single f.1.1.1 f.1.1.2 (HahnSeries.single f.2.1 (fderiv ℝ f.2.2 t e))) v :=
      LinearMap.congr_fun (smul_rootLoop hN K f.1.2 (fderiv ℝ f.2.2 t e)) v
    have h4 : locExp (f.2.2 t • D) (hs t) (matrixAction (vacuumRep hN K) (wordVelocity t e L) u) =
        matrixAction (vacuumRep hN K) (A.1 * wordVelocity t e L * (A⁻¹).1) v +
          (K * conjugationResidue A (wordVelocity t e L)) • v := h2
    rw [LinearMap.comp_apply, ← map_add, h3, map_sub, map_smul, h4]
    have h5 : transportForm t (f :: L) P e = -(conjugationResidue P (Matrix.single f.1.1.1 f.1.1.2
        (HahnSeries.single f.2.1 1)) * fderiv ℝ f.2.2 t e) + transportForm t L (P * A) e := rfl
    have h6 : conjugationResidue P (wordVelocity t e (f :: L)) =
        fderiv ℝ f.2.2 t e * conjugationResidue P (Matrix.single f.1.1.1 f.1.1.2
          (HahnSeries.single f.2.1 1)) +
            conjugationResidue P (A.1 * wordVelocity t e L * (A⁻¹).1) := by
      rw [← conjugationResidue_smul, ← single_monomial_eq_smul, ← conjugationResidue_add]
      rfl
    rw [h5, h6, conjugationResidue_mul]
    change _ = φ (matrixAction (vacuumRep hN K) (Matrix.single _ _ _ + A.1 * _ * (A⁻¹).1) v - _ • v)
    rw [map_add (matrixAction _), LinearMap.add_apply]
    congr 1
    module

end FurtherProofs.LaszloSection
