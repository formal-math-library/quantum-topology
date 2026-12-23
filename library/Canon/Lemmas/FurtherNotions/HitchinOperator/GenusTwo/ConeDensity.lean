/-
The density that homogeneous coordinates give on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeNorm

/-!
# The density of homogeneous coordinates

The determinant of the Levi form of the norm is constant on the lines of the cone over the moduli
space.  The negative of its logarithm is a function on the moduli space, twice an explicit Ricci
potential.

## Main definitions and results

* `FurtherNotions.HitchinOperator.coneDensity`: the function.
-/

open FurtherTheory.Faithful Function QuantumRep.SUn Disproofs
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

section Scaling

variable {m : ℕ} {f : (Fin m → ℂ) → ℂ} {c a : ℂ} {z : Fin m → ℂ}

/-- The derivatives of a homogeneous function at multiples of a vector. -/
theorem wirtinger_comp_smul (hc : c ≠ 0) (hf : DifferentiableAt ℝ f z)
    (h : ∀ w, f (c • w) = a * f w) (b : ℂ) (e : Fin m → ℂ) :
    wirtinger b (c • e) f (c • z) = a * wirtinger b e f z := by
  have h0 : f = fun w => a * f (c⁻¹ • w) := funext fun w => by
    rw [← h, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hf' : DifferentiableAt ℝ f (c • z) := by
    rw [h0]
    refine (DifferentiableAt.comp (c • z) (g := f) (f := fun w => c⁻¹ • w) ?_
      (differentiableAt_id.const_smul c⁻¹)).const_mul a
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h1 : HasFDerivAt (𝕜 := ℂ) (fun w : Fin m → ℂ => c • w)
      (c • ContinuousLinearMap.id ℂ (Fin m → ℂ)) z := (hasFDerivAt_id z).const_smul c
  have h2 := wirtinger_comp (h := f) (τ := fun w => c • w) hf' h1.differentiableAt b e
  rw [h1.fderiv, funext h] at h2
  exact h2.symm.trans (wirtinger_const_smul a hf)

/-- The Levi form of a function of degree two at multiples of a vector. -/
theorem levi_smul {N : (Fin m → ℂ) → ℝ} (hc : c ≠ 0) (hN : ContDiffAt ℝ ∞ N z)
    (hN' : ContDiffAt ℝ ∞ N (c • z)) (h : ∀ w, N (c • w) = ‖c‖ ^ 2 * N w) :
    levi N (c • z) = levi N z := by
  ext a b
  have h1 := wirtinger_wirtinger_comp (φ := fun w => (N w : ℂ))
    (c • ContinuousLinearMap.id ℂ (Fin m → ℂ)) (contDiffAt_ofReal_comp hN') Complex.I (-Complex.I)
    (Pi.single b 1) (Pi.single a 1)
  have h2 : (fun w => (N ((c • ContinuousLinearMap.id ℂ (Fin m → ℂ)) w) : ℂ)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • fun w => (N w : ℂ) := funext fun w => by
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    exact congrArg _ (h w)
  rw [h2, wirtinger_wirtinger_smul (contDiffAt_ofReal_comp hN)] at h1
  have h3 : dBar (c • Pi.single b 1) (dHol (c • Pi.single a 1) fun w => (N w : ℂ)) (c • z) =
      conj c * (c * levi N (c • z) a b) := by
    rw [dBar_smul, funext (dHol_smul c (Pi.single a 1) fun w => (N w : ℂ)), dBar,
      wirtinger_const_smul c ((contDiffAt_wirtinger (contDiffAt_ofReal_comp hN')
        _ _).differentiableAt (by simp))]
    rfl
  have h4 : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine mul_left_cancel₀ (a := ((‖c‖ ^ 2 : ℝ) : ℂ)) ?_ ?_
  · exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 hc))
  · rw [← h4, mul_assoc, ← h3, h4]
    exact h1.symm

end Scaling

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The negative of the logarithm of the determinant of the Levi form of the norm, as a function on
the moduli space. -/
def coneDensity (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ) (y : EuclideanSpace ℝ (Fin N))
    (x : irreducibleModuli g n d) : ℝ :=
  -Real.log (levi (coneNorm Z y) (Z y (surjInv (surjective_projIrr Q) x).1)).det.re

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

/-- The Levi form of the norm is constant on the lines of the cone. -/
theorem levi_coneNorm_smul (p : IrrTotal Q) {c : ℂ} (hc : c ≠ 0) :
    levi (coneNorm Z y) (c • Z y p.1) = levi (coneNorm Z y) (Z y p.1) :=
  levi_smul hc (eventually_contDiffAt_coneNorm hF hy hm p).self_of_nhds
    (contDiffAt_coneNorm hF hy hm p hc) (coneNorm_smul hF hy hm hc)

/-- The values of the density at the classes of the points of the circle bundle. -/
theorem coneDensity_projIrr (p : IrrTotal Q) : coneDensity Z y (Q.projIrr p) =
    -Real.log (levi (coneNorm Z y) (Z y p.1)).det.re := by
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 (surjInv (surjective_projIrr Q) (Q.projIrr p)).1).1
    (congrArg Subtype.val (surjInv_eq (surjective_projIrr Q) (Q.projIrr p)).symm)
  have h1 : Z y p.1 = (c : ℂ) • Z y (surjInv (surjective_projIrr Q) (Q.projIrr p)).1 :=
    funext fun a => by
      have h2 := (hF.mem_verlindeFibre y hy a).1.2 c p _ hc
      rw [PNat.one_coe, pow_one] at h2
      exact h2.symm.trans (mul_comm _ _)
  rw [coneDensity, h1, levi_coneNorm_smul hF hy hm _ (Circle.coe_ne_zero c)]

/-- The logarithm of the determinant of the Levi form of the norm is smooth. -/
theorem contDiffAt_log_det_coneNorm (p : IrrTotal Q) : ContDiffAt ℝ ∞
    (fun z => Real.log (levi (coneNorm Z y) z).det.re) (Z y p.1) :=
  (Complex.reCLM.contDiff.contDiffAt.comp (Z y p.1) (contDiffAt_det fun a b => contDiffAt_levi
    (eventually_contDiffAt_coneNorm hF hy hm p).self_of_nhds a b)).log
      (Complex.pos_iff.1 (det_levi_coneNorm_pos hF hy hm p)).1.ne'

/-- **The density is smooth.** -/
theorem isSmoothFunction_coneDensity : Q.IsSmoothFunction (coneDensity Z y) := by
  let := Q.charted
  let := Q.isManifold
  intro x
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  obtain ⟨σ, hσp, hσ, hσπ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    Q.contMDiff_proj (Q.surjective_mfderiv_proj p)
  have hσp : σ (Q.projIrr p) = p := hσp
  have h1 : ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin m → ℂ) ∞ (fun x => Z y (σ x).1)
    (Q.projIrr p) := (hF.contMDiff_frame hy _).comp _ hσ.self_of_nhds
  have h2 := (contDiffAt_log_det_coneNorm hF hy hm p).contMDiffAt
  rw [← hσp] at h2
  refine ((h2.comp (Q.projIrr p) h1).neg).congr_of_eventuallyEq (hσπ.mono fun x hx => ?_)
  have hx : Q.projIrr (σ x) = x := hx
  conv_lhs => rw [← hx]
  exact coneDensity_projIrr hF hy hm (σ x)

/-- The derivatives of the density. -/
theorem dFunction_coneDensity (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.dFunction (coneDensity Z y) (Q.projIrr p) (Q.dproj p v) =
      -fderiv ℝ (fun z => Real.log (levi (coneNorm Z y) z).det.re) (Z y p.1)
        (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v) := by
  let := Q.charted
  let := Q.isManifold
  have h1 := ((isSmoothFunction_coneDensity hF hy hm).mdifferentiable (by simp)
    (Q.projIrr p)).hasMFDerivAt.comp p (Q.contMDiff_proj.mdifferentiable (by simp) p).hasMFDerivAt
  have h2 := ((contDiffAt_log_det_coneNorm hF hy hm p).differentiableAt
    (by simp)).hasFDerivAt.neg.hasMFDerivAt.comp p
      ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
  have h3 : coneDensity Z y ∘ Q.projIrr = (fun z => -Real.log (levi (coneNorm Z y) z).det.re) ∘
    fun p : IrrTotal Q => Z y p.1 := funext fun p => coneDensity_projIrr hF hy hm p
  rw [h3] at h1
  exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ => L v)
    (h1.mfderiv.symm.trans h2.mfderiv)

end FurtherNotions.HitchinOperator

end
