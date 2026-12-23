/-
Compounds of idempotent matrices.
-/
import Canon.Lemmas.SUnitEquation.CompoundAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace

/-!
# Compounds of idempotent matrices

The compound of order `r` of an idempotent matrix of trace `r` is an idempotent matrix of rank one,
whose range is the determinant of the range of the matrix.  Its curvature is the trace of that of
the matrix: for the derivatives `X`, `Y` of idempotent matrices at `Q` the trace of `Q [X, Y]` is
that of the corresponding product of compounds.

## Main results

* `FurtherTheory.Faithful.exists_compound_eq_vecMulVec`: the compound has rank one.
* `FurtherTheory.Faithful.fderiv_one_commutator`: the derivative of a smooth multiplicative map at
  the identity respects commutators.
* `FurtherTheory.Faithful.trace_compound_mul_fderiv`: the trace of the derivative of the compound.
* `FurtherTheory.Faithful.trace_compound_commutator`: the curvature of the determinant.
-/

open Matrix SUnitEquation
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-! ### Smooth multiplicative maps -/

section Multiplicative

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedRing B] [NormedAlgebra ℝ B]
  {C : A → B}

theorem fderiv_mul_right (hC : Differentiable ℝ C) (hmul : ∀ M N, C (M * N) = C M * C N)
    (M L : A) : fderiv ℝ C M (M * L) = C M * fderiv ℝ C 1 L := by
  have h1 : HasFDerivAt (fun N => C (M * N))
      ((fderiv ℝ C (M * 1)).comp (ContinuousLinearMap.mul ℝ A M)) 1 :=
    ((hC (M * 1)).hasFDerivAt).comp (1 : A) (ContinuousLinearMap.mul ℝ A M).hasFDerivAt
  have h2 : HasFDerivAt (fun N => C (M * N)) (C M • fderiv ℝ C 1) 1 := by
    simp only [hmul]
    exact (hC 1).hasFDerivAt.const_mul (C M)
  have h := DFunLike.congr_fun (h1.unique h2) L
  rwa [mul_one] at h

theorem fderiv_mul_left (hC : Differentiable ℝ C) (hmul : ∀ M N, C (M * N) = C M * C N)
    (M L : A) : fderiv ℝ C M (L * M) = fderiv ℝ C 1 L * C M := by
  have h1 : HasFDerivAt (fun N => C (N * M))
      ((fderiv ℝ C (1 * M)).comp ((ContinuousLinearMap.mul ℝ A).flip M)) 1 :=
    ((hC (1 * M)).hasFDerivAt).comp (1 : A) ((ContinuousLinearMap.mul ℝ A).flip M).hasFDerivAt
  have h2 : HasFDerivAt (fun N => C (N * M)) (MulOpposite.op (C M) • fderiv ℝ C 1) 1 := by
    simp only [hmul]
    exact (hC 1).hasFDerivAt.mul_const' (C M)
  have h := DFunLike.congr_fun (h1.unique h2) L
  rwa [one_mul] at h

theorem fderiv_one_commutator (hC : ContDiff ℝ ∞ C) (hmul : ∀ M N, C (M * N) = C M * C N)
    (K L : A) : fderiv ℝ C 1 (K * L - L * K) =
      fderiv ℝ C 1 K * fderiv ℝ C 1 L - fderiv ℝ C 1 L * fderiv ℝ C 1 K := by
  have hd : Differentiable ℝ C := hC.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ C) :=
    (hC.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have key : ∀ K L, fderiv ℝ (fderiv ℝ C) 1 K L + fderiv ℝ C 1 (K * L) =
      fderiv ℝ C 1 K * fderiv ℝ C 1 L := fun K L => by
    have h1 : HasFDerivAt (fun M => fderiv ℝ C M (M * L)) _ 1 :=
      (hd2 1).hasFDerivAt.clm_apply (((ContinuousLinearMap.mul ℝ A).flip L).hasFDerivAt (x := 1))
    have h2 : HasFDerivAt (fun M => fderiv ℝ C M (M * L))
        (MulOpposite.op (fderiv ℝ C 1 L) • fderiv ℝ C 1) 1 := by
      simp only [fderiv_mul_right hd hmul]
      exact (hd 1).hasFDerivAt.mul_const' (fderiv ℝ C 1 L)
    have h := DFunLike.congr_fun (h1.unique h2) K
    simp only [one_mul] at h
    rw [add_comm]
    exact h
  have hs := hC.contDiffAt.isSymmSndFDerivAt (x := (1 : A)) (n := ∞)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) K L
  rw [map_sub, ← key, ← key, hs]
  abel

end Multiplicative

/-! ### Smooth families of matrices -/

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (ι) in
/-- Square matrices with the operator norm are the functions of two indices. -/
def matrixCLE : (ι → ι → ℂ) ≃L[ℝ] Matrix ι ι ℂ where
  toFun := Matrix.of
  invFun M := M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

theorem contDiffAt_matrix_iff {f : E → Matrix ι ι ℂ} {x : E} {k : ℕ∞ω} :
    ContDiffAt ℝ k f x ↔ ∀ i j, ContDiffAt ℝ k (fun y => f y i j) x := by
  rw [← (matrixCLE ι).symm.comp_contDiffAt_iff, contDiffAt_pi]
  exact forall_congr' fun i => contDiffAt_pi

end Entries

section Commutator

variable {R : Type*} [Ring R]

theorem commutator_commutator {q x : R} (hq : q * q = q) (hx : x * q + q * x = x) :
    (x * q - q * x) * q - q * (x * q - q * x) = x := by
  have h : q * x * q = 0 := by
    have := congrArg (q * ·) hx
    simp only [mul_add, ← mul_assoc, hq] at this
    exact add_eq_right.1 this
  rw [sub_mul, mul_sub, mul_assoc x, hq, h, ← mul_assoc q q, hq, ← mul_assoc q x q, h]
  simpa using hx

end Commutator

/-! ### Idempotent matrices and their compounds -/

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {r : ℕ}

/-- An idempotent matrix of trace `r` factors through `r` coordinates. -/
theorem exists_mul_eq_mul_eq_one {Q : Matrix κ κ ℂ} (hQ : Q * Q = Q) (hr : Matrix.trace Q = r) :
    ∃ (A : Matrix κ (Fin r) ℂ) (B : Matrix (Fin r) κ ℂ), A * B = Q ∧ B * A = 1 := by
  let f := toLin' Q
  have hf : LinearMap.IsProj (LinearMap.range f) f := by
    refine ⟨fun x => LinearMap.mem_range_self f x, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [f, toLin'_apply, mulVec_mulVec, hQ]
  have h : Module.finrank ℂ (LinearMap.range f) = r := by
    have := hf.trace
    rw [trace_toLin'_eq, hr] at this
    exact_mod_cast this.symm
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range f) h
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℂ κ) (LinearMap.range f).subtype,
    LinearMap.toMatrix (Pi.basisFun ℂ κ) b f.rangeRestrict, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, LinearMap.toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_toLin' Q
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    exact congrArg _ (LinearMap.ext fun x => Subtype.ext (hf.map_id x.1 x.2))

omit [Fintype κ] in
/-- The compound of the adjoint is the adjoint of the compound. -/
theorem compound_star (U : Matrix κ κ ℂ) : compound r (star U) = star (compound r U) := by
  have h : star U = (U.map (starRingEnd ℂ))ᵀ := rfl
  rw [h]
  exact (minors_transpose _).trans (congrArg transpose (minors_map (starRingEnd ℂ) U))

instance : Subsingleton (Sub (Fin r) r) where
  allEq s t := Subtype.ext <| by
    rw [(Finset.card_eq_iff_eq_univ _).1 (s.2.trans (Fintype.card_fin r).symm),
      (Finset.card_eq_iff_eq_univ _).1 (t.2.trans (Fintype.card_fin r).symm)]

/-- The compound of order `r` of an idempotent matrix of trace `r` is an idempotent matrix of rank
one. -/
theorem exists_compound_eq_vecMulVec {Q : Matrix κ κ ℂ} (hQ : Q * Q = Q) (hr : Matrix.trace Q = r) :
    ∃ u w : Sub κ r → ℂ, compound r Q = vecMulVec u w ∧ w ⬝ᵥ u = 1 := by
  obtain ⟨A, B, rfl, hBA⟩ := exists_mul_eq_mul_eq_one hQ hr
  let e : Sub (Fin r) r := ⟨Finset.univ, Finset.card_fin r⟩
  refine ⟨fun s => minors r A s e, minors r B e, ?_, ?_⟩
  · ext s t
    change minors r (A * B) s t = _
    rw [minors_mul, mul_apply, Fintype.sum_subsingleton _ e, vecMulVec_apply]
  · change (minors r B * minors r A) e e = 1
    rw [← minors_mul, hBA, minors_one, one_apply_eq]

theorem contDiff_compound : ContDiff ℝ ∞ (compound r : Matrix κ κ ℂ → _) := by
  refine contDiff_iff_contDiffAt.2 fun M => contDiffAt_matrix_iff.2 fun s t => ?_
  simp only [compound, det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
  exact contDiffAt_matrix_iff.1 contDiffAt_id _ _

theorem hasDerivAt_det_one_add_smul {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    HasDerivAt (fun t : ℝ => det (1 + t • M)) (Matrix.trace M) 0 := by
  have h : HasDerivAt (fun z : ℂ => det (1 + z • M)) (Matrix.trace M) 0 := by
    rw [funext fun z => det_one_add_smul z M]
    refine ((((hasDerivAt_id (0 : ℂ)).const_mul (Matrix.trace M)).const_add 1).add
      ((Polynomial.hasDerivAt _ (0 : ℂ)).mul ((hasDerivAt_id (0 : ℂ)).pow 2))).congr_deriv ?_
    simp
  exact h.comp_ofReal (z := 0)

theorem trace_minors_eq_det (X : Matrix (Fin r) (Fin r) ℂ) : Matrix.trace (minors r X) = det X := by
  let e : Sub (Fin r) r := ⟨Finset.univ, Finset.card_fin r⟩
  have hu : (e.1.orderEmbOfFin e.2 : Fin r → Fin r) = id :=
    (Finset.orderEmbOfFin_unique e.2 (fun i => Finset.mem_univ i) strictMono_id).symm
  rw [Matrix.trace, Fintype.sum_subsingleton _ e, diag_apply, minors, hu, submatrix_id_id]

/-- The derivative of the compound at the identity, traced over an idempotent matrix of trace
`r`. -/
theorem trace_compound_mul_fderiv {Q : Matrix κ κ ℂ} (hQ : Q * Q = Q) (hr : Matrix.trace Q = r)
    (Z : Matrix κ κ ℂ) :
    Matrix.trace (compound r Q * fderiv ℝ (compound r) 1 Z) = Matrix.trace (Q * Z) := by
  obtain ⟨A, B, rfl, hBA⟩ := exists_mul_eq_mul_eq_one hQ hr
  have h1 : HasDerivAt (fun t : ℝ => Matrix.trace (compound r (A * B) * compound r (1 + t • Z)))
      (Matrix.trace (compound r (A * B) * fderiv ℝ (compound r) 1 Z)) 0 := by
    have h : HasDerivAt (fun t : ℝ => 1 + t • Z) Z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Z).const_add 1
    have hc : HasDerivAt (fun t : ℝ => compound r (1 + t • Z)) (fderiv ℝ (compound r) 1 Z) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (contDiff_compound.differentiable (by simp) 1).hasFDerivAt h (by simp)
    exact (LinearMap.toContinuousLinearMap
      (traceLinearMap (Sub κ r) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hc.const_mul (compound r (A * B)))
  have h2 : (fun t : ℝ => Matrix.trace (compound r (A * B) * compound r (1 + t • Z))) =
      fun t : ℝ => det (1 + t • (B * Z * A)) := by
    funext t
    change Matrix.trace (minors r (A * B) * minors r (1 + t • Z)) = _
    rw [minors_mul, Matrix.mul_assoc, trace_mul_comm, ← minors_mul, ← minors_mul,
      trace_minors_eq_det, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hBA]
    simp
  rw [h2] at h1
  rw [h1.unique (hasDerivAt_det_one_add_smul _), trace_mul_comm, ← Matrix.mul_assoc]

/-- The curvature of the determinant of the image of an idempotent matrix is the trace of that of
the image. -/
theorem trace_compound_commutator {Q X Y : Matrix κ κ ℂ} (hQ : Q * Q = Q) (hr : Matrix.trace Q = r)
    (hX : X * Q + Q * X = X) (hY : Y * Q + Q * Y = Y) :
    Matrix.trace (compound r Q * (fderiv ℝ (compound r) Q X * fderiv ℝ (compound r) Q Y -
      fderiv ℝ (compound r) Q Y * fderiv ℝ (compound r) Q X)) =
        Matrix.trace (Q * (X * Y - Y * X)) := by
  have hC := (contDiff_compound (κ := κ) (r := r)).differentiable (by simp)
  have hmul := compound_mul (q := r) (ι := κ) (R := ℂ)
  have key : ∀ {X}, X * Q + Q * X = X → fderiv ℝ (compound r) Q X =
      fderiv ℝ (compound r) 1 (X * Q - Q * X) * compound r Q -
        compound r Q * fderiv ℝ (compound r) 1 (X * Q - Q * X) := fun {X} hX => by
    conv_lhs => rw [← commutator_commutator hQ hX]
    rw [map_sub, fderiv_mul_left hC hmul, fderiv_mul_right hC hmul]
  have alg : ∀ {m : Type _} [Fintype m] (q k l : Matrix m m ℂ), q * q = q →
      Matrix.trace (q * ((k * q - q * k) * (l * q - q * l) - (l * q - q * l) * (k * q - q * k))) =
        -Matrix.trace (q * (k * l - l * k)) := by
    intro m _ q k l hq
    have hq' : ∀ x, x * q * q = x * q := fun x => by rw [mul_assoc, hq]
    have h : ∀ k l, Matrix.trace (q * ((k * q - q * k) * (l * q - q * l))) =
        Matrix.trace (q * k * q * l) - Matrix.trace (q * k * l) := fun k l => by
      simp only [mul_sub, sub_mul, ← mul_assoc, hq, hq', trace_sub, trace_mul_comm _ q]
      ring
    rw [mul_sub, trace_sub, h, h, mul_sub, trace_sub, trace_mul_comm (q * k * q) l]
    simp only [← mul_assoc]
    rw [trace_mul_comm (l * q * k) q, ← mul_assoc, ← mul_assoc]
    ring
  rw [key hX, key hY, alg _ _ _ (by rw [← compound_mul, hQ]),
    ← fderiv_one_commutator contDiff_compound hmul, trace_compound_mul_fderiv hQ hr,
    ← alg _ _ _ hQ, commutator_commutator hQ hX, commutator_commutator hQ hY]

end FurtherTheory.Faithful
