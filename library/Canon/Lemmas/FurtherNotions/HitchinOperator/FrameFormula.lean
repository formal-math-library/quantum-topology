/-
Hitchin's explicit formula written with a Hamiltonian frame.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.FrameTensor
import Canon.Lemmas.FurtherNotions.HitchinOperator.PotentialRotation

/-!
# Hitchin's formula in a Hamiltonian frame

With the fields of a Hamiltonian frame Hitchin's explicit formula for the operator of a tangent
vector of Teichmüller space is the combination of the operators of the coordinate directions.

## Main results

* `FurtherNotions.HitchinOperator.hitchinFormulaValue_frame`
-/

open FurtherTheory.Faithful QuantumRep.SUn Disproofs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N q : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {H : Fin q → irreducibleModuli g n d → ℝ}
  {X Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)

include hF

/-- Along the horizontal lifts of a frame the covariant derivative is the derivative. -/
theorem cov_lift (k : ℕ+) (s : IrrTotal Q → ℂ) (p : IrrTotal Q) (i : Fin q) :
    Q.cov k s p (W i p) = fieldDeriv (W i) s p := by
  let := Q.charted
  let := Q.isManifold
  have h2 : Q.θ p (W i p) = 0 := hF.form_lift i p
  change fieldDeriv (W i) s p + _ = _
  rw [h2]
  simp

/-- The fields of a frame are those of multiples of its functions for the form of the line
bundle. -/
theorem form_dproj_lift (i : Fin q) (p : IrrTotal Q) (Z : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.form (Q.projIrr p) (Q.dproj p (W i p)) Z =
      Q.dFunction (fun m => (2 * Real.pi)⁻¹ * H i m) (Q.projIrr p) Z := by
  let := Q.charted
  let := Q.isManifold
  have h1 : Q.dproj p (W i p) = X i (Q.projIrr p) := hF.proj_lift i p
  have h2 : 2 * Real.pi * Q.form (Q.projIrr p) (X i (Q.projIrr p)) Z =
    rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) (Q.projIrr p) Z := hF.form_hamiltonian i _ Z
  have h3 : Q.dFunction (fun m => (2 * Real.pi)⁻¹ * H i m) (Q.projIrr p) Z =
      (2 * Real.pi)⁻¹ * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) (Q.projIrr p) Z :=
    congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L Z)
      ((ContinuousLinearMap.mul ℝ ℝ (2 * Real.pi)⁻¹).hasMFDerivAt.comp _
        ((hF.contMDiff_function i).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [h1, h3, ← h2, inv_mul_cancel_left₀ (by positivity)]

/-- The coefficients of Hitchin's tensor in a frame are smooth. -/
theorem contMDiff_frameCoeff (hJ : letI := Q.charted; ∀ i j,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
          (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))
    (y : EuclideanSpace ℝ (Fin N)) (v : Fin N → ℂ) (i j : Fin q) : letI := Q.charted
    ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m =>
      ∑ a, v a * hitchinCoeff (curvatureMap Q) Y
        (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y a) i j m := by
  let := Q.charted
  let := Q.isManifold
  refine contMDiff_finsetSum fun a _ => contMDiff_complex_mul contMDiff_const ?_
  have h1 := hF.contMDiff_hitchinCoeff (T := EuclideanSpace ℝ (Fin N))
    (J := fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
    (J' := fun y => coordVariation Q C y a) (contMDiff_curvatureMap_dual hF) hJ
    (contMDiff_coordVariation hF hJ a) i j
  exact h1.comp (f := fun m : irreducibleModuli g n d => (y, m))
    (contMDiff_const.prodMk contMDiff_id)

/-- **Hitchin's formula** in a Hamiltonian frame. -/
theorem hitchinFormulaValue_frame
    (hJ : letI := Q.charted; ∀ i j,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
          (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))
    {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
    {y : EuclideanSpace ℝ (Fin N)} (hφ : Q.IsSmoothFunction (φ y))
    {F : irreducibleModuli g n d → ℝ} (hFφ : ∀ m, 2 * F m = φ y m) {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (v : Fin N → ℝ) {p : IrrTotal Q} {f : ℂ}
    (hf : 4 * f = ∑ a, (v a : ℂ) * ψ y a (Q.projIrr p)) : letI := Q.charted
    hitchinFormulaValue (Q.cov k) k (Nat.gcd n d.val)
      (fun i j q => ∑ a, (2 * Real.pi * v a : ℂ) * hitchinCoeff (curvatureMap Q) Y
        (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y a) i j (Q.projIrr q)) W
      (fun j => (Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) : ℂ)) f s p =
    ∑ a, (v a : ℂ) * moduliOperator Q C X Y W φ ψ k y a s p := by
  let := Q.charted
  let := Q.isManifold
  have hD := differentiable_complexStructure hF hJ
  have hcov : ∀ s q i, Q.cov k s q (W i q) = fieldDeriv (W i) s q := cov_lift hF k
  obtain ⟨A, hA⟩ : ∃ A : Fin N → Fin q → Fin q → irreducibleModuli g n d → ℂ, ∀ a i j m,
      hitchinCoeff (curvatureMap Q) Y
        (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y a) i j m = A a i j m := ⟨_, fun _ _ _ _ => rfl⟩
  have hAs : ∀ a i j, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun q =>
      A a i j (Q.projIrr q) * fieldDeriv (W j) s q := fun a i j => by
    have h1 := contMDiff_moduliCoeff hF hJ y a i j
    simp only [hA] at h1
    exact contMDiff_complex_mul h1 (contMDiff_fieldDeriv hs.1 (hF.contMDiff_lift j))
  have hlin : ∀ {f : Fin N → IrrTotal Q → ℂ},
      (∀ a, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (f a)) → ∀ (b : Fin N → ℂ) i,
        fieldDeriv (W i) (fun q => ∑ a, b a * f a q) p = ∑ a, b a * fieldDeriv (W i) (f a) p :=
    fun hf b i => dComplex_sum_mul hf b p (W i p)
  simp only [hA]
  -- the second order terms
  have h1 : ∀ i j, fieldDeriv (W i) (fun q => (∑ a, (2 * Real.pi * v a : ℂ) *
      A a i j (Q.projIrr q)) * fieldDeriv (W j) s q) p = ∑ a, (2 * Real.pi * v a : ℂ) *
        fieldDeriv (W i) (fun q => A a i j (Q.projIrr q) * fieldDeriv (W j) s q) p := fun i j => by
    rw [← hlin fun a => hAs a i j]
    simp only [Finset.sum_mul, mul_assoc]
  have h2 : ∀ a i, fieldDeriv (W i) (fun q => ∑ j, A a i j (Q.projIrr q) * fieldDeriv (W j) s q) p =
      ∑ j, fieldDeriv (W i) (fun q => A a i j (Q.projIrr q) * fieldDeriv (W j) s q) p := fun a i =>
    fieldDeriv_sum (W i) _ fun j => (hAs a i j).mdifferentiableAt (by simp)
  -- the first order terms
  have h3 : ∀ j, Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) =
      2⁻¹ * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (φ y) (Q.projIrr p) (X j (Q.projIrr p)) := fun j => by
    have h4 : F = fun m => 2⁻¹ * φ y m := funext fun m => by rw [← hFφ]; ring
    have h5 : Q.dproj p (W j p) = X j (Q.projIrr p) := hF.proj_lift j p
    rw [h4, h5]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L (X j (Q.projIrr p)))
      ((ContinuousLinearMap.mul ℝ ℝ 2⁻¹).hasMFDerivAt.comp _
        (hφ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h4 : ∀ a, moduliOperator Q C X Y W φ ψ k y a s p = -(∑ i, ∑ j, fieldDeriv (W i)
      (fun q => A a i j (Q.projIrr q) * fieldDeriv (W j) s q) p +
        ∑ i, ∑ j, A a i j (Q.projIrr p) * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (φ y) (Q.projIrr p)
          (X j (Q.projIrr p)) * fieldDeriv (W i) s p + k * ψ y a (Q.projIrr p) * s p) /
            (4 * (k + Nat.gcd n d.val)) := fun a => by
    have h5 : moduliOperator Q C X Y W φ ψ k y a s p = -(∑ i, fieldDeriv (W i)
      (fun q => ∑ j, A a i j (Q.projIrr q) * fieldDeriv (W j) s q) p +
        ∑ i, (∑ j, A a j i (Q.projIrr p) * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (φ y) (Q.projIrr p)
          (X j (Q.projIrr p))) * fieldDeriv (W i) s p + k * ψ y a (Q.projIrr p) * s p) /
            (4 * (k + Nat.gcd n d.val)) := by
      simp only [← hA]
      rfl
    have h6 : ∀ i j, A a j i (Q.projIrr p) = A a i j (Q.projIrr p) := fun i j => by
      rw [← hA, ← hA, hitchinCoeff_comm hD]
    simp only [h5, h2, h6, Finset.sum_mul]
  have h5 : ∀ (c : ℂ) (a : Fin N → ℂ) (B : Fin N → Fin q → Fin q → ℂ),
      ∑ i, ∑ j, ∑ b, c * a b * B b i j = c * ∑ b, a b * ∑ i, ∑ j, B b i j := fun c a B => by
    simp only [Finset.mul_sum, mul_assoc]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  have h6 : ∀ i j, (∑ a, (2 * Real.pi * v a : ℂ) * A a i j (Q.projIrr p)) *
      (2⁻¹ * rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (φ y) (Q.projIrr p) (X j (Q.projIrr p)) : ℝ) *
        fieldDeriv (W i) s p = ∑ a, (Real.pi * v a : ℂ) * (A a i j (Q.projIrr p) *
          rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (φ y) (Q.projIrr p) (X j (Q.projIrr p)) *
            fieldDeriv (W i) s p) := fun i j => by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  have h7 : ∀ S R : Fin N → ℂ, ∑ a, (v a : ℂ) * (-(S a + R a + k * ψ y a (Q.projIrr p) * s p) /
      (4 * (k + Nat.gcd n d.val))) = -(∑ a, (v a : ℂ) * S a + ∑ a, (v a : ℂ) * R a +
        k * (4 * f) * s p) / (4 * (k + Nat.gcd n d.val)) := fun S R => by
    rw [hf, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hk : (k : ℂ) + Nat.gcd n d.val ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left k.pos _).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [hitchinFormulaValue, hitchinCombination, hcov, h1, h3, h4, h5, h6, h7]
  field_simp
  ring

end FurtherNotions.HitchinOperator

end
