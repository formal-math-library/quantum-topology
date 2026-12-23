/-
The density of homogeneous coordinates of the moduli space and the twists.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Lift
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeDensity

/-!
# The density of homogeneous coordinates and the twists

The twists of the moduli space by characters with values in the centre act on homogeneous
coordinates by matrices.  So they change the density of the coordinates by constants, which vanish
as the twists have finite order.

## Main results

* `FurtherNotions.HitchinOperator.coneDensity_twistModuli`: the twists preserve the density.
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The Levi form of a function after a linear map. -/
theorem levi_comp_mulVec {m : ℕ} {N : (Fin m → ℂ) → ℝ} {A : Matrix (Fin m) (Fin m) ℂ}
    {z : Fin m → ℂ} (hN : ∀ᶠ w in 𝓝 (A *ᵥ z), ContDiffAt ℝ ∞ N w) :
    levi (fun w => N (A *ᵥ w)) z = Aᵀ * levi N (A *ᵥ z) * A.map conj := by
  let L : (Fin m → ℂ) →L[ℂ] Fin m → ℂ := A.mulVecLin.toContinuousLinearMap
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hN
  have h := levi_comp_add (τ := L) (φ := N) (ψ := fun w => N (A *ᵥ w)) (G := fun _ => 1)
    (hVo.preimage L.continuous) hzV L.differentiable.differentiableOn hVo
    (fun w hw => (hV w hw).contDiffWithinAt) (fun _ hw => hw) (differentiableOn_const _)
    (fun _ _ => one_ne_zero) (fun _ _ => by simp; rfl)
  have h1 : jacobian L z = A := Matrix.ext fun b a => by
    rw [jacobian, of_apply, L.fderiv]
    exact congrFun (mulVec_single_one A a) b
  rw [h1] at h
  exact h

section Density

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  {y : EuclideanSpace ℝ (Fin N)}

/-- A twist that lifts to the line bundle changes the density by a constant. -/
theorem exists_coneDensity_twistModuli_eq (hF : IsHitchinFrame Q C V Z q) (hy : y ∈ V)
    (hm : moduliDim g n + 2 = 2 * m) {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    ∃ b : ℝ, ∀ x, coneDensity Z y (twistModuli χ x) = coneDensity Z y x + b := by
  obtain ⟨A, hA, -⟩ := hF.exists_twistMatrix χ Ψ
  have hA' : ∀ p : IrrTotal Q, Z y (Ψ.restrict p).1 = A *ᵥ Z y p.1 := fun p => by
    rw [Ψ.restrict_apply]
    exact hA y hy p.1
  refine ⟨2 * Real.log ‖A.det‖, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  have h1 : (fun w => coneNorm Z y (A *ᵥ w)) =ᶠ[𝓝 (Z y p.1)] coneNorm Z y :=
    hF.eventually_frame hy hm (.of_forall fun p' a ha => by
      beta_reduce
      rw [mulVec_smul, ← hA', coneNorm_smul_frame hF hy hm _ ha, coneNorm_smul_frame hF hy hm _ ha])
  have h2 := levi_congr h1
  rw [levi_comp_mulVec (by rw [← hA']; exact eventually_contDiffAt_coneNorm hF hy hm _), ← hA']
    at h2
  have h3 := congrArg det h2
  rw [det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
  have h4 := congrArg Complex.re h3
  rw [Complex.re_ofReal_mul] at h4
  have h5 := (Complex.pos_iff.1 (det_levi_coneNorm_pos hF hy hm p)).1
  have h6 : A.det ≠ 0 := fun h => by
    rw [← h4, h, norm_zero, zero_pow two_ne_zero, zero_mul] at h5
    exact h5.false
  have h7 := (Complex.pos_iff.1 (det_levi_coneNorm_pos hF hy hm (Ψ.restrict p))).1
  rw [← projIrr_twist Ψ, coneDensity_projIrr hF hy hm, coneDensity_projIrr hF hy hm, ← h4,
    Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 h6)) h7.ne', Real.log_pow]
  push_cast
  ring

end Density

/-- **The twists preserve the density** of homogeneous coordinates. -/
theorem coneDensity_twistModuli {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
    {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    {y : EuclideanSpace ℝ (Fin N)} (hF : IsHitchinFrame Q C V Z q) (hy : y ∈ V)
    (χ : Fin 2 × Fin 2 → ZMod 2) (x : irreducibleModuli 2 2 0) :
    coneDensity Z y (twistModuli χ x) = coneDensity Z y x := by
  obtain ⟨Ψ⟩ := nonempty_bundleLift_isTwist_genusTwo (Q := Q) χ
  obtain ⟨b, hb⟩ := exists_coneDensity_twistModuli_eq hF hy rfl Ψ
  have h := hb (twistModuli χ x)
  rw [twistModuli_add, show χ + χ = 0 from funext fun i => CharTwo.add_self_eq_zero _,
    twistModuli_zero, hb] at h
  rw [hb]
  linarith

end FurtherNotions.HitchinOperator

end
