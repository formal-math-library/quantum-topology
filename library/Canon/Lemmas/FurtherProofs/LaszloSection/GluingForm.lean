/-
The linear form of a gluing on loops of matrices.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameResidue
import Canon.Lemmas.FurtherProofs.LaszloSection.OrbitVelocity

/-!
# The linear form of a gluing

A bundle on the conjugate of the curve of a point of Teichmüller space is glued by a word of loops,
and `P` is the matrix of the expansions of its frame at the marked point.  The action of the loops
of matrices on the orbit vector, corrected by the residue with the logarithmic derivative of `P`,
gives for every vacuum a linear form.  It vanishes on the matrices of functions regular off the
marked point and on the matrices that are holomorphic at this point in the frame.

## Main definition

* `FurtherProofs.LaszloSection.gluingForm`

## Main results

* `FurtherProofs.LaszloSection.gluingForm_conj_eq_zero`: holomorphic matrices.
* `FurtherProofs.LaszloSection.gluingForm_eq_zero_of_isRegular`: matrices of functions.
* `FurtherProofs.LaszloSection.gluingForm_eq_pow_mul`: two gluings of one bundle.
-/

open FlatConnection LaszloLoops LaszloRoute Matrix QuantumRep.SUn
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
open scoped TensorProduct MatrixGroups

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FurtherProofs.LaszloSection

variable {N : ℕ}

/-- The derivative of the unit matrix. -/
theorem eulerMatrix_one : eulerMatrix (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) = 0 := by
  simpa using eulerMatrix_mul (1 : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) 1

/-- The residue vanishes on scalar matrices. -/
theorem conjugationResidue_scalar (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ))
    (x : LaurentSeries ℂ) : conjugationResidue P (Matrix.scalar (Fin N) x) = 0 := by
  obtain ⟨w, -, rfl⟩ := exists_word_of_forall_mem (F := ⊤) (M := P) fun i j => trivial
  induction w with
  | nil =>
    rw [conjugationResidue, show (seriesMatrix ([] : List (SeriesFactor N))).1 = 1 from rfl,
      eulerMatrix_one]
    simp
  | cons f w ih =>
    have h1 : seriesMatrix (f :: w) =
        SpecialLinearGroup.transvection f.1.2 f.2 * seriesMatrix w := by
      rw [seriesMatrix, List.map_cons, List.prod_cons]
      rfl
    have h2 : (seriesMatrix w).1 * ((seriesMatrix w)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (seriesMatrix w))
    have h3 : (SpecialLinearGroup.transvection f.1.2 f.2).1 =
        1 + Matrix.single f.1.1.1 f.1.1.2 f.2 := rfl
    have h4 : eulerMatrix (Matrix.single f.1.1.1 f.1.1.2 f.2) =
        Matrix.single f.1.1.1 f.1.1.2 (LaurentSeries.eulerDerivation ℂ f.2) := Matrix.map_single ..
    have h5 := Matrix.scalar_commute x (Commute.all x) (seriesMatrix w).1
    rw [h1, conjugationResidue_mul, ih, add_zero, ← h5.eq, mul_assoc, h2, mul_one,
      conjugationResidue, SpecialLinearGroup.transvection_inv, h3, map_add, eulerMatrix_one,
      zero_add, h4, SpecialLinearGroup.transvection_coe, add_mul, one_mul,
      single_mul_single_of_ne (h := f.1.2.symm), add_zero, Matrix.trace,
      Finset.sum_eq_zero fun k _ => ?_, HahnSeries.coeff_zero]
    rw [Matrix.diag_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.single_apply,
      if_neg fun h => f.1.2 (h.1.trans h.2.symm), zero_mul]

/-- Scalar matrices act by zero. -/
theorem matrixAction_scalar [NeZero N] {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) ℓ M)
    (x : LaurentSeries ℂ) : matrixAction ρ (Matrix.scalar (Fin N) x) = 0 := by
  have h1 : slProjection (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := Subtype.ext <| by
    change (1 : Matrix (Fin N) (Fin N) ℂ) - ((N : ℂ)⁻¹ * Matrix.trace 1) • 1 = 0
    rw [Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ (NeZero.ne _), one_smul, sub_self]
  have h : matrixLoop (Matrix.scalar (Fin N) x) = 0 := by
    rw [Matrix.scalar_apply, ← Matrix.sum_single_eq_diagonal, map_sum]
    simp only [matrixLoop_single]
    rw [← TensorProduct.tmul_sum, ← map_sum, Matrix.sum_single_one, h1, TensorProduct.tmul_zero]
  rw [matrixAction, LinearMap.comp_apply, h, map_zero]

/-- Every matrix is the sum of a traceless and a scalar one. -/
theorem exists_add_scalar [NeZero N] (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    ∃ (Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (x : LaurentSeries ℂ), Y.trace = 0 ∧
      X = Y + Matrix.scalar (Fin N) x := by
  have := charZero_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := ℂ))
  refine ⟨X - Matrix.scalar (Fin N) ((N : LaurentSeries ℂ)⁻¹ * X.trace), _, ?_,
    (sub_add_cancel _ _).symm⟩
  rw [Matrix.trace_sub, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N)), one_mul, sub_self]

/-- Conjugates of scalar matrices. -/
theorem mul_scalar_mul (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) (x : LaurentSeries ℂ) :
    P.1 * Matrix.scalar (Fin N) x * (P⁻¹).1 = Matrix.scalar (Fin N) x := by
  rw [← (Matrix.scalar_commute x (Commute.all x) P.1).eq, mul_assoc,
    show P.1 * (P⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel P), mul_one]

/-- An automorphism over a matrix of loops and the action of any matrix. -/
theorem apply_matrixAction [NeZero N] {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) ℓ M}
    {B : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} {T : M ≃ₗ[ℂ] M} (hT : IsLoopOperator ρ B T)
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (u : M) :
    T (matrixAction ρ X u) =
      matrixAction ρ (B.1 * X * (B⁻¹).1) (T u) + (ℓ * conjugationResidue B X) • T u := by
  obtain ⟨Y, x, hY, rfl⟩ := exists_add_scalar X
  rw [map_add, matrixAction_scalar, add_zero, hT.apply_eq hY, mul_add, add_mul, mul_scalar_mul,
    map_add, matrixAction_scalar, add_zero, conjugationResidue_add, conjugationResidue_scalar,
    add_zero]

variable [NeZero N] (hN : 2 ≤ N) {K : ℕ}

/-- **The linear form of a gluing**: the values of the form `φ` at the loops applied to the orbit
vector of the word `w`, less a multiple of its value at this vector, the level times the residue
with the logarithmic derivative of `P`. -/
def gluingForm (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) (w : List (RootFactor N))
    (φ : Module.Dual ℂ (vacuumModule hN K)) :
    Matrix (Fin N) (Fin N) (LaurentSeries ℂ) →ₗ[ℂ] ℂ where
  toFun X := φ (matrixAction (vacuumRep hN K) X (loopOrbitVector hN K w)) -
    K * conjugationResidue P X * φ (loopOrbitVector hN K w)
  map_add' X Y := by
    rw [map_add, LinearMap.add_apply, map_add, conjugationResidue_add]
    ring
  map_smul' a X := by
    rw [map_smul, LinearMap.smul_apply, map_smul, conjugationResidue_smul, RingHom.id_apply,
      smul_eq_mul, smul_eq_mul]
    ring

variable {P M : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} {w w' : List (RootFactor N)}
  {φ : Module.Dual ℂ (vacuumModule hN K)}

/-- Scalar matrices. -/
theorem gluingForm_scalar (x : LaurentSeries ℂ) :
    gluingForm hN P w φ (Matrix.scalar (Fin N) x) = 0 := by
  change φ (matrixAction _ _ _) - K * conjugationResidue P _ * _ = 0
  rw [matrixAction_scalar, conjugationResidue_scalar, LinearMap.zero_apply, map_zero, mul_zero,
    zero_mul, sub_zero]

/-- **Matrices that are holomorphic at the marked point in the frame.** -/
theorem gluingForm_conj_eq_zero (hP : P * wordSeries w ∈ regularLoops N)
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hX : ∀ i j, VanishesBelow 0 (X i j)) :
    gluingForm hN P w φ ((P⁻¹).1 * X * P.1) = 0 := by
  have h0 := vanishesBelow_mul (vanishesBelow_mul (mem_regularLoops_iff.1 (inv_mem hP)) hX)
    (mem_regularLoops_iff.1 hP)
  rw [add_zero, add_zero] at h0
  obtain ⟨Y, hY', hY⟩ : ∃ Y, Y = ((P * wordSeries w)⁻¹).1 * X * (P * wordSeries w).1 ∧
    ∀ i j, VanishesBelow 0 (Y i j) := ⟨_, rfl, h0⟩
  have h1 : (P⁻¹).1 * X * P.1 = (wordSeries w).1 * Y * ((wordSeries w)⁻¹).1 := by
    have h2 : (wordSeries w).1 * ((wordSeries w)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (wordSeries w))
    have h3 : ((P * wordSeries w)⁻¹).1 = ((wordSeries w)⁻¹).1 * (P⁻¹).1 :=
      congrArg Subtype.val (mul_inv_rev P (wordSeries w))
    rw [hY', h3, show (P * wordSeries w).1 = P.1 * (wordSeries w).1 from rfl]
    calc _ = (wordSeries w).1 * ((wordSeries w)⁻¹).1 * ((P⁻¹).1 * X * P.1) *
          ((wordSeries w).1 * ((wordSeries w)⁻¹).1) := by rw [h2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have h2 : (0 : ℂ) = φ (matrixAction (vacuumRep hN K)
      ((wordSeries w).1 * Y * ((wordSeries w)⁻¹).1) (loopOrbitVector hN K w)) +
        K * conjugationResidue (wordSeries w) Y * φ (loopOrbitVector hN K w) := by
    have h := congrArg φ (apply_matrixAction
      (isLoopOperator_seriesOperator hN K (w.map monomialFactor)) Y
        (slHighestVector hN (vacuumWeight hN K)))
    rwa [matrixAction_slHighestVector hN K hY, map_zero, map_zero, ← loopOrbitVector_eq, map_add,
      map_smul, smul_eq_mul] at h
  have h4 := conjugationResidue_mul P (wordSeries w) Y
  rw [conjugationResidue_eq_zero hP hY] at h4
  change φ (matrixAction _ _ _) - K * conjugationResidue P _ * _ = 0
  rw [h1]
  linear_combination -h2 + K * φ (loopOrbitVector hN K w) * h4

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {r r' : ℝ}
  {A B A' B' : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- Vacua vanish on the matrices of functions regular off the marked point. -/
theorem apply_matrixAction_eq_zero (hφ : φ ∈ vacuaFibre hN K h)
    {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ i j, IsRegularOffOrbit h fun z => f z i j)
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : IsMatrixExpansion X fun s => f (Complex.I + s)) (u : vacuumModule hN K) :
    φ (matrixAction (vacuumRep hN K) X u) = 0 := by
  rw [matrixAction, LinearMap.comp_apply, matrixLoop_apply]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.subset_span
      ⟨_, fun z => f z i j, X i j, u, hf i j, hX i j, rfl⟩)

/-- **Matrices of functions regular off the marked point.** -/
theorem gluingForm_eq_zero_of_isRegular (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hAB : IsGluingData (mirrorMarking h) R w r A B)
    (hP : IsMatrixExpansion P.1 fun s => A (Complex.I + s))
    (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h)) {f : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => f z i j)
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : IsMatrixExpansion X fun s => f (Complex.I + s)) : gluingForm hN P w φ X = 0 := by
  change φ (matrixAction _ _ _) - K * conjugationResidue P _ * _ = 0
  rw [apply_matrixAction_eq_zero hN hφ hf hX, conjugationResidue_eq_zero_of_isRegular hg hh hAB hP
    hf hX, mul_zero, zero_mul, sub_zero]

/-- **Two gluings of one bundle** have proportional forms. -/
theorem gluingForm_eq_pow_mul (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hr : 0 < r) (hr' : 0 < r')
    (hAB : IsGluingData (mirrorMarking h) R w r A B)
    (hAB' : IsGluingData (mirrorMarking h) R w' r' A' B')
    (hP : IsMatrixExpansion P.1 fun s => A (Complex.I + s))
    {P' : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    (hP' : IsMatrixExpansion P'.1 fun s => A' (Complex.I + s)) :
    ∃ χ : ℂ, χ ≠ 0 ∧ ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
      φ (loopOrbitVector hN K w') = χ ^ K * φ (loopOrbitVector hN K w) ∧ ∀ X,
        gluingForm hN P' w' φ ((P'⁻¹).1 * X * P'.1) =
          χ ^ K * gluingForm hN P w φ ((P⁻¹).1 * X * P.1) := by
  obtain ⟨M, hM, χ, hχ, hφ⟩ := exists_forall_apply_eq_of_isGluingData hN hg hh hr hr' hAB hAB'
  obtain ⟨_, _, _, Q, _, _, _, hQ⟩ := exists_isUniformisation_mirrorMarking hg hh
  have hPM : P' = P * M := by
    refine Subtype.ext (Matrix.ext fun i j => (hP' i j).eq_series (((hP.mul hM) i j).of_eventuallyEq
      ?_))
    filter_upwards [hQ.eventually_notMem_markedOrbit] with s hs
    have h1 : (A (Complex.I + s)).det = 1 := hAB.det_eq_one ⟨_, hs.1⟩ hs.2
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (h1 ▸ isUnit_one), one_mul]
  refine ⟨χ, hχ, fun K φ hφK => ⟨(hφ K φ hφK).1, fun X => ?_⟩⟩
  obtain ⟨Y, y, hY, hXY⟩ := exists_add_scalar ((P'⁻¹).1 * X * P'.1)
  have h1 : (P⁻¹).1 * X * P.1 = M.1 * Y * (M⁻¹).1 + Matrix.scalar (Fin N) y := by
    have h2 : M.1 * (M⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel M)
    have h3 : (P'⁻¹).1 = (M⁻¹).1 * (P⁻¹).1 := by
      rw [hPM]
      exact congrArg Subtype.val (mul_inv_rev P M)
    rw [← mul_scalar_mul M, ← add_mul, ← mul_add, ← hXY, h3, hPM,
      show (P * M).1 = P.1 * M.1 from rfl]
    calc _ = M.1 * (M⁻¹).1 * ((P⁻¹).1 * X * P.1) * (M.1 * (M⁻¹).1) := by rw [h2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [hXY, h1, map_add, map_add, gluingForm_scalar, gluingForm_scalar, add_zero, add_zero]
  change φ (matrixAction _ _ _) - K * conjugationResidue P' _ * _ =
    χ ^ K * (φ (matrixAction _ _ _) - K * conjugationResidue P _ * _)
  rw [(hφ K φ hφK).2 Y hY, (hφ K φ hφK).1, hPM, conjugationResidue_mul]
  ring

end FurtherProofs.LaszloSection
