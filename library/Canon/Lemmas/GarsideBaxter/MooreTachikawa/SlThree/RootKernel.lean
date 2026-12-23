/-
The kernel of the differential of the moments on the root cell of the SL₃ pants.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.MomentPair
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RootBracket

/-!
# Tangents of the fibres on the root cell

At a point of the root cell with `m = n = h = 0` the moments are given by the products and the
determinants of the two slices.  A tangent vector killing their differentials is a combination of
motions, tangent to rational curves in the fibre, and of directions of lines in the fibre.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.sum_mul_pderiv_eq_zero_of_rootPair`: such a vector kills
  the functions vanishing on the fibre.
-/

open MvPolynomial Matrix

noncomputable section

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The values of the coordinates of the root cell at `t` and a pair of matrices, the slice of the
cotensor being the transpose of the second. -/
def rootPoint (t : ℂ) (x y : Mat₃) : RootVar → ℂ
  | .t => t
  | .m => 0
  | .n => 0
  | .h => 0
  | .a i j => x i j
  | .b i j => y j i

/-- The values are affine in the pair. -/
theorem rootPoint_add_smul (t u : ℂ) (x y a b : Mat₃) (s : ℂ) :
    rootPoint t x y + s • rootPoint u a b = rootPoint (t + s * u) (x + s • a) (y + s • b) := by
  funext k
  cases k <;> simp [rootPoint]

/-- The derivative at `0` of a product of matrices of polynomials. -/
theorem map_derivative_mul (M N : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) :
    (M * N).map (fun f ↦ f.derivative.eval 0) =
      M.map (fun f ↦ f.derivative.eval 0) * N.map (Polynomial.eval 0) +
        M.map (Polynomial.eval 0) * N.map (fun f ↦ f.derivative.eval 0) := by
  ext i j
  simp [Matrix.mul_apply, Polynomial.eval_finsetSum, Finset.sum_add_distrib]

/-- The line through `1` in the direction of a matrix, as a matrix of polynomials. -/
def unitLine (p : Mat₃) : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
  1 + (Polynomial.X : Polynomial ℂ) • p.map Polynomial.C

/-- The points of the line. -/
theorem unitLine_eval (p : Mat₃) (s : ℂ) :
    (Polynomial.evalRingHom s).mapMatrix (unitLine p) = 1 + s • p := by
  ext i j
  simp [unitLine, one_apply, apply_ite (Polynomial.eval s), mul_comm s]

/-- The derivatives at `0` of the line, of its adjugate and of its determinant. -/
theorem unitLine_derivative (p : Mat₃) :
    (unitLine p).map (fun f ↦ f.derivative.eval 0) = p ∧
      (unitLine p).adjugate.map (fun f ↦ f.derivative.eval 0) = p.trace • 1 - p ∧
      (unitLine p).det.derivative.eval 0 = p.trace := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [unitLine, one_apply, apply_ite Polynomial.derivative]
  · ext i j
    rw [Matrix.map_apply, adjugate_fin_three]
    fin_cases i <;> fin_cases j <;>
      simp [unitLine, one_apply, trace_fin_three] <;> ring
  · simp [unitLine, det_fin_three, one_apply, trace_fin_three]

variable {t : ℂ} {x y : Mat₃} {F : MvPolynomial RootVar ℂ}

/-- The motions that fix both products are tangent to the fibre. -/
theorem sum_mul_pderiv_eq_zero_of_motion (hx : x.det = 0) (hy : y.det = 0) {p q : Mat₃}
    (hp : p * (x * y) = x * y * p) (hq : q * (y * x) = y * x * q)
    (hF : ∀ x' y', x' * y' = x * y → y' * x' = y * x → x'.det = 0 → y'.det = 0 →
      eval (rootPoint t x' y') F = 0) :
    ∑ u, rootPoint 0 (p * x - x * q) (q * y - y * p) u *
      eval (rootPoint t x y) (pderiv u F) = 0 := by
  let P := unitLine p
  let Q := unitLine q
  let den := P.det * Q.det
  let nx : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) := P * x.map Polynomial.C * Q.adjugate
  let ny : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) := Q * y.map Polynomial.C * P.adjugate
  let num : RootVar → Polynomial ℂ
    | .t => Polynomial.C t * den
    | .m => 0
    | .n => 0
    | .h => 0
    | .a i j => P.det * nx i j
    | .b i j => Q.det * ny j i
  have hev : ∀ (z : Mat₃) (p' q' : Mat₃) (s : ℂ),
      (Polynomial.evalRingHom s).mapMatrix
          (unitLine p' * z.map Polynomial.C * (unitLine q').adjugate) =
        (1 + s • p') * z * (1 + s • q').adjugate := fun z p' q' s ↦ by
    rw [map_mul, map_mul, RingHom.map_adjugate, unitLine_eval, unitLine_eval]
    congr 2
    ext i j
    simp
  have hdet : ∀ (p' : Mat₃) (s : ℂ), (unitLine p').det.eval s = (1 + s • p').det := fun p' s ↦ by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, unitLine_eval]
  have hd : ∀ (z p' q' : Mat₃),
      (unitLine p' * z.map Polynomial.C * (unitLine q').adjugate).map
          (fun f ↦ f.derivative.eval 0) = p' * z + z * (q'.trace • 1 - q') := fun z p' q' ↦ by
    have h0 : ∀ M : Matrix (Fin 3) (Fin 3) (Polynomial ℂ),
        M.map (Polynomial.eval 0) = (Polynomial.evalRingHom 0).mapMatrix M := fun M ↦ rfl
    rw [map_derivative_mul, map_derivative_mul, (unitLine_derivative p').1,
      (unitLine_derivative q').2.1]
    simp only [h0, map_mul, RingHom.map_adjugate, unitLine_eval]
    ext i j
    simp [Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
    (sum_mul_pderiv_eq_zero_of_curve (x := rootPoint t x y) num den (by simp [den, P, Q, hdet])
      (fun u ↦ ?_) (f := F) fun s hs ↦ ?_)
  · congr 1
    cases u with
    | t => simp [num, den, P, Q, rootPoint, hdet]
    | m => simp [num, rootPoint]
    | n => simp [num, rootPoint]
    | h => simp [num, rootPoint]
    | a i j =>
      have h := congrFun (congrFun (hev x p q 0) i) j
      have h' := congrFun (congrFun (hd x p q) i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h h'
      simp only [num, den, P, Q, rootPoint, nx, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, hdet, (unitLine_derivative _).2.2, h, h', Matrix.sub_apply]
      simp [Matrix.mul_apply, Fin.sum_univ_three, one_apply]
      fin_cases j <;> simp <;> ring
    | b i j =>
      have h := congrFun (congrFun (hev y q p 0) j) i
      have h' := congrFun (congrFun (hd y q p) j) i
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h h'
      simp only [num, den, P, Q, rootPoint, ny, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, hdet, (unitLine_derivative _).2.2, h, h', Matrix.sub_apply]
      simp [Matrix.mul_apply, Fin.sum_univ_three, one_apply]
      fin_cases i <;> simp <;> ring
  · cases u with
    | t => simp [num, den, P, Q, rootPoint, hdet]
    | m => simp [num, rootPoint]
    | n => simp [num, rootPoint]
    | h => simp [num, rootPoint]
    | a i j =>
      have h := congrFun (congrFun (hev x p q 0) i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h
      simp [num, P, Q, rootPoint, nx, hdet, h]
    | b i j =>
      have h := congrFun (congrFun (hev y q p 0) j) i
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h
      simp [num, P, Q, rootPoint, ny, hdet, h]
  · simp only [den, P, Q, Polynomial.eval_mul, hdet] at hs
    obtain ⟨hP, hQ⟩ := mul_ne_zero_iff.1 hs
    set Pm : Mat₃ := 1 + s • p
    set Qm : Mat₃ := 1 + s • q
    convert hF (Qm.det⁻¹ • (Pm * x * Qm.adjugate)) (Pm.det⁻¹ • (Qm * y * Pm.adjugate))
      ?_ ?_ ?_ ?_ using 3
    · funext u
      cases u with
      | t => simp [num, den, P, Q, rootPoint, hdet, Pm, Qm, hP, hQ]
      | m => simp [num, rootPoint]
      | n => simp [num, rootPoint]
      | h => simp [num, rootPoint]
      | a i j =>
        have h := congrFun (congrFun (hev x p q s) i) j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h
        simp [num, den, P, Q, rootPoint, nx, hdet, h, Pm, Qm]
        exact (mul_div_mul_left _ _ hP).trans (div_eq_inv_mul _ _)
      | b i j =>
        have h := congrFun (congrFun (hev y q p s) j) i
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at h
        simp [num, den, P, Q, rootPoint, ny, hdet, h, Pm, Qm]
        rw [mul_comm (det (1 + s • p))]
        exact (mul_div_mul_left _ _ hQ).trans (div_eq_inv_mul _ _)
    all_goals first
      | (simp only [det_smul, det_mul, hx, hy, mul_zero, zero_mul])
      | skip
    · have hc : Pm * (x * y) = x * y * Pm := by
        simp only [Pm, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hp]
      have h1 : Pm * x * Qm.adjugate * (Qm * y * Pm.adjugate) = (Qm.det * Pm.det) • (x * y) := by
        calc Pm * x * Qm.adjugate * (Qm * y * Pm.adjugate)
            = Pm * x * (Qm.adjugate * Qm) * y * Pm.adjugate := by simp only [Matrix.mul_assoc]
          _ = Qm.det • (Pm * (x * y) * Pm.adjugate) := by
              simp only [adjugate_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
                Matrix.mul_assoc]
          _ = (Qm.det * Pm.det) • (x * y) := by
              rw [hc, Matrix.mul_assoc (x * y) Pm, mul_adjugate, mul_smul_comm, Matrix.mul_one,
                smul_smul]
      rw [smul_mul_assoc, mul_smul_comm, h1, smul_smul, smul_smul]
      field_simp
      rw [one_smul]
    · have hc : Qm * (y * x) = y * x * Qm := by
        simp only [Qm, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hq]
      have h1 : Qm * y * Pm.adjugate * (Pm * x * Qm.adjugate) = (Pm.det * Qm.det) • (y * x) := by
        calc Qm * y * Pm.adjugate * (Pm * x * Qm.adjugate)
            = Qm * y * (Pm.adjugate * Pm) * x * Qm.adjugate := by simp only [Matrix.mul_assoc]
          _ = Pm.det • (Qm * (y * x) * Qm.adjugate) := by
              simp only [adjugate_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
                Matrix.mul_assoc]
          _ = (Pm.det * Qm.det) • (y * x) := by
              rw [hc, Matrix.mul_assoc (y * x) Qm, mul_adjugate, mul_smul_comm, Matrix.mul_one,
                smul_smul]
      rw [smul_mul_assoc, mul_smul_comm, h1, smul_smul, smul_smul]
      field_simp
      rw [one_smul]

/-- A vector killing the differentials of both products and both determinants kills the functions
that vanish on the fibre. -/
theorem sum_mul_pderiv_eq_zero_of_rootPair (hxy : IsNilpotent (x * y)) (hx : x.det = 0)
    (hy : y.det = 0) {a b : Mat₃} (h₁ : a * y + x * b = 0) (h₂ : b * x + y * a = 0)
    (ha : (adjugate x * a).trace = 0) (hb : (adjugate y * b).trace = 0)
    (hF : ∀ x' y', x' * y' = x * y → y' * x' = y * x → x'.det = 0 → y'.det = 0 →
      eval (rootPoint t x' y') F = 0) :
    ∑ u, rootPoint 0 a b u * eval (rootPoint t x y) (pderiv u F) = 0 := by
  have hadd : ∀ a b a' b', rootPoint 0 (a + a') (b + b') = rootPoint 0 a b + rootPoint 0 a' b' :=
    fun a b a' b' ↦ by simpa using (rootPoint_add_smul 0 0 a b a' b' 1).symm
  have hsmul : ∀ (c : ℂ) a b, rootPoint 0 (c • a) (c • b) = c • rootPoint 0 a b := fun c a b ↦ by
    funext k; cases k <;> simp [rootPoint]
  let T : Submodule ℂ (Mat₃ × Mat₃) :=
    { carrier := {w | ∑ u, rootPoint 0 w.1 w.2 u * eval (rootPoint t x y) (pderiv u F) = 0}
      add_mem' := fun {v w} hv hw ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, hadd, Pi.add_apply, add_mul,
          Finset.sum_add_distrib] at hv hw ⊢
        rw [hv, hw, add_zero]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero]
        exact Finset.sum_eq_zero fun u _ ↦ by cases u <;> simp [rootPoint]
      smul_mem' := fun c w hw ↦ by
        simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, hsmul, Pi.smul_apply,
          smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hw ⊢
        rw [hw, mul_zero] }
  refine show (a, b) ∈ T from Submodule.span_le.2 ?_
    (mem_span_motionPairs_linePairs hxy hx hy h₁ h₂ ha hb)
  rintro ⟨a, b⟩ (⟨p, q, hp, hq, h⟩ | ⟨hab, hba, e₁, e₂, hda, hdb⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact sum_mul_pderiv_eq_zero_of_motion hx hy hp hq hF
  · refine sum_mul_pderiv_eq_zero_of_line fun s ↦ ?_
    rw [rootPoint_add_smul, mul_zero, add_zero]
    refine hF _ _ ?_ ?_ ((hda s).trans hx) ((hdb s).trans hy)
    · simp only at hab e₁
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hab, smul_zero, add_zero]
      rw [add_assoc, ← smul_add, e₁, smul_zero, add_zero]
    · simp only at hba e₂
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hba, smul_zero, add_zero]
      rw [add_assoc, ← smul_add, e₂, smul_zero, add_zero]

end GarsideBaxter.MooreTachikawa.SlThree
