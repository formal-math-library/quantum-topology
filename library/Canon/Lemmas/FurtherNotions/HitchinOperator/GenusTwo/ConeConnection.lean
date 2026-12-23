/-
Hitchin's operators with the density of homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameTensor
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeOperator

/-!
# Hitchin's operators with the density of homogeneous coordinates

With the density of homogeneous coordinates as potential Hitchin's operator is the operator that
gives the connection in these coordinates, up to a number.  Its term of order zero is the divergence
of the velocity of the coordinates.  For two tangent vectors of Teichmüller space, the second of
which is the first one turned by `√-1`, these divergences differ by the factor `√-1` and a constant.

## Main results

* `FurtherNotions.HitchinOperator.moduliOperator_coneDensity`: the operator.
* `FurtherNotions.HitchinOperator.sum_mul_divergence`: the divergences.
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Topology
open scoped Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- **Hitchin's operator with the density of homogeneous coordinates** gives the connection in these
coordinates, up to a number. -/
theorem moduliOperator_coneDensity {r : ℕ} {H : Fin r → irreducibleModuli g n d → ℝ}
    {X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
    (hfr : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
    (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
    (hm : moduliDim g n + 2 = 2 * m) (hm' : m = 2 * Nat.gcd n d.val) {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y)) (i : Fin N) {c : ℂ}
    (hμ : ∀ p : IrrTotal Q, ∃ μ : ℂ, frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 ∧
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = c)
    {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ} {b : ℝ}
    (hφ : ∀ x, φ y x = coneDensity Z y x + b)
    {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ} {κ : ℂ} {p : IrrTotal Q}
    (hψ : ψ y i (Q.projIrr p) =
      2 * ∑ a, dHol (Pi.single a 1) (coneVelocity Z y i a) (Z y p.1) + κ) :
    moduliOperator Q C X Y W φ ψ k y i s p =
      frameOperator Z q k (Nat.gcd n d.val) y i s p -
        k * ((m + k) * c + κ / 4) / (k + Nat.gcd n d.val) * s p := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨P, hP, hsP⟩ := hF.exists_isHomogeneous y hy k s hs
  have h1 := sum_fieldDeriv_frameContraction hfr hF hy hm hP hsP hs.1 i hμ p
  rw [sum_dHol_gradientField hF hy hm hP, Finset.sum_add_distrib] at h1
  have hdφ : ∀ x X, Q.dFunction (φ y) x X = Q.dFunction (coneDensity Z y) x X := fun x X => by
    have h1 := (((hasFDerivAt_id (𝕜 := ℝ) _).add_const b).hasMFDerivAt).comp x
      ((isSmoothFunction_coneDensity hF hy hm).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    rw [funext hφ]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L X) h1.mfderiv
  have h2 : moduliOperator Q C X Y W φ ψ k y i s p =
      -(∑ j, fieldDeriv (W j) (frameContraction Q C Y W y i s j) p +
        ∑ j, (∑ l, hitchinCoeff (curvatureMap Q) Y
          (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
          (coordVariation Q C y i) l j (Q.projIrr p) *
            Q.dFunction (φ y) (Q.projIrr p) (X l (Q.projIrr p))) *
              fieldDeriv (W j) s p + k * ψ y i (Q.projIrr p) * s p) /
        (4 * (k + Nat.gcd n d.val)) := rfl
  have h3 : ∀ (A : Fin r → Fin r → ℂ) (a b : Fin r → ℂ),
      ∑ j, (∑ l, A l j * a l) * b j = ∑ j, (∑ l, A j l * b l) * a j := fun A a b => by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [hdφ] at h2
  rw [h2, h3, hF.frameOperator_eval hy hm _ i hP hsP p, hψ, hsP]
  have h4 : ∑ j, (∑ l, hitchinCoeff (curvatureMap Q) Y
        (fun m => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y i) j l (Q.projIrr p) * fieldDeriv (W l) s p) *
          (Q.dFunction (coneDensity Z y) (Q.projIrr p) (X j (Q.projIrr p)) : ℂ) =
      ∑ j, frameContraction Q C Y W y i s j p *
        Q.dFunction (coneDensity Z y) (Q.projIrr p) (X j (Q.projIrr p)) := rfl
  rw [h4, h1]
  have h5 : (k : ℂ) + Nat.gcd n d.val ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left k.pos _).ne'
  have h6 : (m : ℂ) = 2 * Nat.gcd n d.val := by exact_mod_cast congrArg (Nat.cast (R := ℂ)) hm'
  field_simp
  rw [h6]
  ring

variable (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
  (hm : moduliDim g n + 2 = 2 * m) {v w : Fin N → ℝ}
  (hvw : ∀ x X, ∑ i, w i • coordVariation Q C y i x X =
    Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x
      (∑ i, v i • coordVariation Q C y i x X))
include hF hy hvw

/-- Where one combination of the variations of the complex structure is another one turned by the
complex structure, the tensors differ by the factor `√-1`. -/
theorem sum_mul_tensor_eq_zero {p : IrrTotal Q} {β β' : Fin m → ℂ} (hβ : β ⬝ᵥ Z y p.1 = 0)
    (hβ' : β' ⬝ᵥ Z y p.1 = 0) :
    ∑ i, (w i - Complex.I * v i) * β ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ β' = 0 := by
  obtain ⟨X, hX⟩ := hF.exists_isFrameCovector hy hβ
  obtain ⟨X', hX'⟩ := hF.exists_isFrameCovector hy hβ'
  have hD := differentiable_complexStructure_lift Q C
  have h1 : ∀ (u : Fin N → ℝ) Y, ∑ i, u i * Q.curvatureForm (Q.projIrr p)
      (coordVariation Q C y i (Q.projIrr p) X) Y =
        Q.curvatureForm (Q.projIrr p) (∑ i, u i • coordVariation Q C y i (Q.projIrr p) X) Y :=
    fun u Y => by
      change _ = curvatureMap Q (Q.projIrr p) _ Y
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      rfl
  have h0 : ∀ X Y, Q.curvatureForm (Q.projIrr p) X Y =
      2 * Real.pi * Q.form (Q.projIrr p) X Y := fun _ _ => rfl
  have h2 := h1 w X'
  have h3 := h1 w (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) X')
  rw [hvw, h0 _ X', form_complexStructure_comm, form_swap, mul_neg, ← h0, ← h1] at h2
  rw [hvw, h0 (Q.complexStructure _ _ _ _), form_complexStructure, ← h0, ← h1] at h3
  simp only [hF.sum_tensor_mul hy hD _ hX hX', hitchinTensor]
  obtain ⟨a, ha⟩ : ∃ a : Fin N → ℝ, ∀ i, Q.curvatureForm (Q.projIrr p)
    (coordVariation Q C y i (Q.projIrr p) X) X' = a i := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin N → ℝ, ∀ i, Q.curvatureForm (Q.projIrr p)
    (coordVariation Q C y i (Q.projIrr p) X) (Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) (Q.projIrr p) X') = b i := ⟨_, fun _ => rfl⟩
  simp only [ha, hb] at h2 h3 ⊢
  have h4 := congrArg (fun t : ℝ => (t : ℂ)) h2
  have h5 := congrArg (fun t : ℝ => (t : ℂ)) h3
  push_cast at h4 h5
  have h6 : ∀ i, ((w i : ℂ) - Complex.I * v i) * ((a i + Complex.I * b i) / 2 / 2) =
      4⁻¹ * (w i * a i) + 4⁻¹ * Complex.I * (w i * b i) - 4⁻¹ * Complex.I * (v i * a i) +
        4⁻¹ * (v i * b i) := fun i => by
    linear_combination (-4⁻¹ * v i * b i : ℂ) * Complex.I_mul_I
  simp only [h6, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h4, h5]
  ring

include hm

/-- The combination of the tensors vanishes. -/
theorem sum_smul_tensor_eq_zero [Nonempty (IrrTotal Q)] (a b : Fin m) :
    ∑ i, (w i - Complex.I * v i : ℂ) • q y i a b = 0 := by
  obtain ⟨R, hR⟩ : ∃ R : Fin m → Fin m → MvPolynomial (Fin m) ℂ, ∀ a b,
    ∑ i, (w i - Complex.I * v i : ℂ) • q y i a b = R a b := ⟨_, fun _ _ => rfl⟩
  have h2 : ∀ a b, (R a b).IsHomogeneous 2 := fun a b => by
    rw [← hR]
    exact .sum _ _ _ fun i _ => Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ ℂ 2) _
      (hF.isHomogeneous_tensor y hy i a b)
  have hs : ∀ a b, R a b = R b a := fun a b => by
    simp only [← hR, hF.tensor_symm y hy _ a b]
  have hd : ∀ b, ∑ a, MvPolynomial.pderiv a (R a b) = 0 := fun b => by
    simp only [← hR, map_sum, Derivation.map_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.smul_sum, hF.divergence_tensor y hy i b, smul_zero]
  have hX := fun i => MvPolynomial.isHomogeneous_X ℂ (i : Fin m)
  have h4 : ∀ i k j l, (MvPolynomial.X i * MvPolynomial.X k * R j l).IsHomogeneous 4 :=
    fun i k j l => ((hX i).mul (hX k)).mul (h2 j l)
  have hP : ∀ i j k l, (0 : MvPolynomial (Fin m) ℂ) = MvPolynomial.X i * MvPolynomial.X k * R j l -
      MvPolynomial.X i * MvPolynomial.X l * R j k - MvPolynomial.X j * MvPolynomial.X k * R i l +
        MvPolynomial.X j * MvPolynomial.X l * R i k := fun i j k l => by
    refine (hF.eq_zero_of_eval hy hm ((((h4 i k j l).sub (h4 i l j k)).sub (h4 j k i l)).add
      (h4 j l i k)) fun p => ?_).symm
    have h5 : ∀ i j, (Z y p.1 i • Pi.single j (1 : ℂ) - Z y p.1 j • Pi.single i (1 : ℂ)) ⬝ᵥ
        Z y p.1 = 0 := fun i j => by
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct,
        single_one_dotProduct, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have h6 := sum_mul_tensor_eq_zero hF hy hvw (h5 i j) (h5 k l)
    have h7 : ∀ a b, MvPolynomial.eval (Z y p.1) (R a b) =
        ∑ i, (w i - Complex.I * v i) * evalMatrix (q y i) (Z y p.1) a b := fun a b => by
      simp only [← hR, map_sum, MvPolynomial.smul_eval]
      rfl
    simp only [map_add, map_sub, map_mul, MvPolynomial.eval_X, h7, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h6
    simp only [mulVec_sub, mulVec_smul, mulVec_single_one, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, single_one_dotProduct, smul_eq_mul, col_apply]
    ring
  rw [hR, ← koszulTensor_eq h2 hs hd hP]
  simp [koszulTensor]

/-- The combination of the velocities of the coordinates is a constant multiple of them. -/
theorem sum_smul_frameVelocity [Nonempty (IrrTotal Q)] {c : Fin N → ℂ}
    (hμ : ∀ i, ∀ p : IrrTotal Q, ∃ μ : ℂ, frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 ∧
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = c i)
    (p : IrrTotal Q) : ∑ i, (w i - Complex.I * v i : ℂ) • frameVelocity Z y i p =
      (∑ i, (w i - Complex.I * v i) * c i) • Z y p.1 := by
  choose μ hV hc using fun i => hμ i p
  have h1 : ∑ i, (w i - Complex.I * v i : ℂ) • evalMatrix (q y i) (Z y p.1) = 0 := by
    ext a b
    have h2 := congrArg (MvPolynomial.eval (Z y p.1)) (sum_smul_tensor_eq_zero hF hy hm hvw a b)
    simpa [Matrix.sum_apply, evalMatrix, MvPolynomial.smul_eval] using h2
  have h2 : ∑ i, (w i - Complex.I * v i : ℂ) •
      evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p = 0 := by
    simp only [← smul_mulVec, ← sum_mulVec, h1, zero_mulVec]
  have h3 : ∑ i, (w i - Complex.I * v i : ℂ) * (frameCovector Z y p ⬝ᵥ
      evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p) = 0 := by
    have h3 := congrArg (frameCovector Z y p ⬝ᵥ ·) h2
    simpa only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] using h3
  have h4 : ∑ i, (w i - Complex.I * v i : ℂ) * μ i = ∑ i, (w i - Complex.I * v i) * c i := by
    simp only [← hc, mul_add, Finset.sum_add_distrib, mul_div_assoc', ← Finset.sum_div, h3,
      zero_div, add_zero]
  simp only [hV, smul_add, Finset.sum_add_distrib, h2, zero_add, smul_smul, ← Finset.sum_smul, h4]

/-- The combination of the divergences of the velocities is constant. -/
theorem sum_mul_divergence [Nonempty (IrrTotal Q)] {c : Fin N → ℂ}
    (hμ : ∀ i, ∀ p : IrrTotal Q, ∃ μ : ℂ, frameVelocity Z y i p =
        evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1 ∧
      μ + frameCovector Z y p ⬝ᵥ evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p / 2 = c i)
    (p : IrrTotal Q) : ∑ i, (w i - Complex.I * v i : ℂ) *
        ∑ a, dHol (Pi.single a 1) (coneVelocity Z y i a) (Z y p.1) =
      m * ∑ i, (w i - Complex.I * v i) * c i := by
  have hV := fun i a => differentiableAt_coneVelocity hF hy hm i a p
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∑ i, (w i - Complex.I * v i : ℂ) * c i = κ := ⟨_, rfl⟩
  have h1 : ∀ a, (fun z => ∑ i, (w i - Complex.I * v i : ℂ) • coneVelocity Z y i a z)
      =ᶠ[𝓝 (Z y p.1)] fun z => κ • z a := fun a =>
    hF.eventually_frame hy hm (.of_forall fun p' b hb => by
      have h2 := congrFun (sum_smul_frameVelocity hF hy hm hvw hμ p') a
      simp only [Finset.sum_apply, Pi.smul_apply, hκ, smul_eq_mul] at h2
      simp only [coneVelocity_smul hF hy hm _ _ hb, coneVelocity_frame hF hy hm, Pi.smul_apply,
        smul_eq_mul]
      rw [mul_left_comm, ← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
  have h2 : ∀ a : Fin m, dHol (Pi.single a 1) (fun z : Fin m → ℂ => κ • z a) (Z y p.1) = κ :=
    fun a => by
      have h3 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) a).hasFDerivAt
        (x := Z y p.1)
      refine (dHol_eq_fderiv (h3.const_smul κ).differentiableAt _).trans ?_
      rw [(h3.const_smul κ).fderiv]
      simp
  have h3 : ∀ a, ∑ i, (w i - Complex.I * v i : ℂ) *
      dHol (Pi.single a 1) (coneVelocity Z y i a) (Z y p.1) = κ := fun a => by
    rw [← h2 a, dHol, ← wirtinger_congr (h1 a)]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (wirtinger_sum fun i _ => (hV i a).const_smul (w i - Complex.I * v i : ℂ)).symm
    exact (wirtinger_const_smul _ (hV i a)).symm
  simp only [hκ, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [h3]

end FurtherNotions.HitchinOperator

end
