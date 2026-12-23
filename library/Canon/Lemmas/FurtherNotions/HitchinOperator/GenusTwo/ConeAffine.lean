/-
The density of homogeneous coordinates in an affine chart.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffineChart
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeRicci

/-!
# The density in an affine chart

In an affine chart of the moduli space for `(2, 2, 0)` the density that the homogeneous coordinates
give is, up to the logarithm of the norm of one coordinate, the negative of the logarithm of the
determinant of the Kähler form.

## Main result

* `FurtherNotions.HitchinOperator.coneDensity_affineChart`
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Disproofs
open scoped Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The determinant of homogeneous coordinates and their derivatives along an affine chart. -/
theorem norm_det_cons_eq {r : ℕ} {j : Fin (r + 1)} {z : Fin (r + 1) → ℂ} (hj : z j ≠ 0)
    {ξ : Fin r → Fin (r + 1) → ℂ} {w : Fin r → ℂ} (hz : ∀ b, z (j.succAbove b) = w b * z j)
    (hξ : ∀ a b, ξ a (j.succAbove b) = w b * ξ a j + (1 : Matrix (Fin r) (Fin r) ℂ) a b * z j) :
    ‖(Matrix.of (Fin.cons z ξ)).det‖ = ‖z j‖ ^ (r + 1) := by
  set B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Matrix.of (Fin.cons z fun a => Pi.single (j.succAbove a) (z j)) with hB
  have h1 : (Matrix.of (Fin.cons z ξ)).det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun a => ξ a j / z j) 0
      (Fin.cons_zero _ _) fun i k => Fin.cases ?_ (fun a => ?_) i
    · simp [hB]
    · obtain rfl | ⟨b, rfl⟩ := j.eq_self_or_eq_succAbove k
      · simp [hB, hj]
      · simp only [hB, of_apply, Fin.cons_succ, Fin.cons_zero, hξ, hz, Matrix.one_apply,
          Pi.single_apply, Fin.succAbove_right_inj, eq_comm (a := a)]
        split_ifs <;> field_simp <;> ring
  have h2 : B.submatrix (Fin.succAbove 0) j.succAbove = z j • 1 := by
    ext a b
    simp [hB, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h1, det_succ_column _ j, Fin.sum_univ_succ, h2]
  simp [hB, pow_succ']

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}

/-- **The density in an affine chart.** -/
theorem coneDensity_affineChart (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ V) {j : Fin 4} {c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin 3 → ℂ)}
    (hc : IsAffineChart Q (C.lift y) (C.isTeichmullerPoint_lift y) (Z y) j c) {p : IrrTotal Q}
    (hp : Z y p.1 j ≠ 0) : letI := Q.charted
    coneDensity Z y (Q.projIrr p) = 4 * Real.log (‖Z y p.1 j‖ ^ 2) -
      Real.log (kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm (c (Q.projIrr p))).det.re := by
  let := Q.charted
  let := Q.isManifold
  have hps : Q.projIrr p ∈ c.source := (hc.mem_source_iff p).2 hp
  have hch := hc.isHolomorphicChart
  have hv : ∀ a : Fin 3, ∃ v, Q.dproj p v = rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm
      (c (Q.projIrr p)) (Pi.single a 1) ∧ Q.θ p v = 0 := fun a => by
    obtain ⟨v, hv⟩ := (bijective_dproj_θ Q p).2 (rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm
      (c (Q.projIrr p)) (Pi.single a 1), 0)
    exact ⟨v, Prod.ext_iff.1 hv⟩
  choose v hvc hv using hv
  have h1 := det_kahlerMatrix_eq hF hy rfl (hch.isHolomorphicParam (c.map_source hps))
    (c.left_inv hps).symm hv hvc
  have h2 : ∀ a b, rawDeriv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, ℂ) (fun p : IrrTotal Q =>
      Z y p.1 (j.succAbove b)) p (v a) = c (Q.projIrr p) b * rawDeriv (𝓡 (moduliDim 2 2 + 1))
        𝓘(ℝ, ℂ) (fun p : IrrTotal Q => Z y p.1 j) p (v a) +
          (1 : Matrix (Fin 3) (Fin 3) ℂ) a b * Z y p.1 j := fun a b => by
    have hZ := fun i => (hF.mem_verlindeFibre y hy i).1.1.mdifferentiable (by simp) p
    have hW := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) b).hasMFDerivAt.comp p
      ((hch.mdifferentiable.mdifferentiableAt hps).hasMFDerivAt.comp p
        (Q.contMDiff_proj.mdifferentiable (by simp) p).hasMFDerivAt)
    have h3 := (hW.mul (hZ j).hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := fun q : IrrTotal Q => Z y q.1 (j.succAbove b)) <| by
        filter_upwards [(hZ j).continuousAt.eventually_ne hp] with q hq
        exact ((eq_div_iff hq).1 (hc.apply_projIrr q b)).symm
    have h4 : rawDeriv (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 3 → ℂ) c (c.symm (c (Q.projIrr p)))
        (Q.dproj p (v a)) = Pi.single a 1 := (congrArg _ (hvc a)).trans
      (congrArg (fun L : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ => L (Pi.single a 1))
        (hch.mdifferentiable.comp_symm_deriv (c.map_source hps)))
    rw [c.left_inv hps] at h4
    have h5 : (1 : Matrix (Fin 3) (Fin 3) ℂ) a b = rawDeriv (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 3 → ℂ) c
        (Q.projIrr p) (Q.dproj p (v a)) b := by
      rw [h4, Matrix.one_apply, Pi.single_apply]
      simp [eq_comm]
    rw [h5, mul_comm _ (Z y p.1 j)]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1)) →L[ℝ] ℂ => L (v a))
      h3.mfderiv
  have h3 := norm_det_cons_eq hp (w := c (Q.projIrr p)) (ξ := fun a b =>
    rawDeriv (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, ℂ) (fun p : IrrTotal Q => Z y p.1 b) p (v a))
    (fun b => by rw [hc.apply_projIrr, div_mul_cancel₀ _ hp]) h2
  have h4 : (kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm (c (Q.projIrr p))).det.re =
      (‖Z y p.1 j‖ ^ 2) ^ 4 * (levi (coneNorm Z y) (Z y p.1)).det.re := by
    rw [h1, h3, Complex.re_ofReal_mul]
    ring
  have h5 := (Complex.pos_iff.1 (det_levi_coneNorm_pos hF hy rfl p)).1
  rw [h4, coneDensity_projIrr hF hy rfl, Real.log_mul (by positivity) h5.ne',
    Real.log_pow _ 4]
  push_cast
  ring

end FurtherNotions.HitchinOperator

end
