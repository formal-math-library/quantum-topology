/-
Hitchin's operators in homogeneous coordinates solve the deformation equation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameClauses
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Chart
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FamilyEquation

/-!
# The deformation equation in homogeneous coordinates

A section that is holomorphic near a point is there a holomorphic function of the coordinates.  The
same function of the coordinates for the other complex structures is holomorphic for these, and its
derivative in the parameter is the first order part of Hitchin's operator.

## Main result

* `FurtherTheory.Faithful.IsHitchinFrame.holdsWhereLocally_frameOperator`
-/

open FlatConnection Filter QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups Matrix

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The covariant derivative of a combination of two functions. -/
theorem cov_sub_const_mul {f f' : IrrTotal Q → ℂ} {p : IrrTotal Q}
    (hf : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p)
    (hf' : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f' p) (k : ℕ+) (a : ℂ)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (fun p => f p - a * f' p) p v = Q.cov k f p v - a * Q.cov k f' p v := by
  have h := hf.hasMFDerivAt.sub (((ContinuousLinearMap.mul ℝ ℂ a).hasMFDerivAt
    (x := f' p)).comp p hf'.hasMFDerivAt)
  have h1 : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p => f p - a * f' p) p v) : ℂ) =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p v) : ℂ) -
        a * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f' p v) : ℂ) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v) h.mfderiv
  simp only [QuantumModuli.cov, covDeriv, h1]
  ring

namespace IsHitchinFrame

variable {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {k : ℕ+}
  {s : IrrTotal Q → ℂ} (hm : moduliDim g n + 2 = 2 * m)

include hF hy hm

/-- Near the coordinates of a point where a section is holomorphic its function on the cone is
smooth and holomorphic. -/
theorem eventually_coneFunction (hs : s ∈ Q.smoothSections k) {p : IrrTotal Q}
    (h : ∀ᶠ p in 𝓝 p, Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k s p) :
    ∀ᶠ z in 𝓝 (Z y p.1), ContDiffAt ℝ ∞ (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) z ∧
      DifferentiableAt ℂ (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) z := by
  have hh := hF.isHomogeneousAlong hy hs
  set φ := coneFunction (fun p : IrrTotal Q => Z y p.1) k s
  refine hF.eventually_frame hy hm (h.mono fun p' hp' a ha => ?_)
  have h1 : φ = fun w => a ^ (k : ℕ) * φ (a⁻¹ • w) := funext fun w => by
    rw [← hh.coneFunction_smul_apply ha, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have h2 : a⁻¹ • a • Z y p'.1 = Z y p'.1 := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hl : DifferentiableAt ℂ (fun w : Fin m → ℂ => a⁻¹ • w) (a • Z y p'.1) :=
    differentiableAt_id.const_smul a⁻¹
  rw [h1]
  constructor
  · refine contDiffAt_const.mul (ContDiffAt.comp (a • Z y p'.1) (g := φ) (f := fun w => a⁻¹ • w) ?_
      (contDiffAt_id.const_smul a⁻¹))
    rw [h2]
    exact hF.contDiffAt_coneFunction hy hm hs p'
  · refine (DifferentiableAt.comp (a • Z y p'.1) (g := φ) (f := fun w => a⁻¹ • w) ?_ hl).const_mul _
    rw [h2]
    exact hF.differentiableAt_coneFunction hy hm hs hp'

/-- The second order part of the operators is homogeneous. -/
theorem polynomialOperator_smul_apply (hs : s ∈ Q.smoothSections k) (i : Fin N) (p : IrrTotal Q)
    {a : ℂ} (ha : a ≠ 0)
    (h : ContDiffAt ℝ ∞ (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (a • Z y p.1)) :
    polynomialOperator (q y i) (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (a • Z y p.1) =
      a ^ (k : ℕ) * polynomialOperator (q y i)
        (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (Z y p.1) := by
  have hA : ∀ w : Fin m → ℂ, (a • (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w = a • w :=
    fun w => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 := polynomialOperator_comp (q := q y i) (A := a • 1) (z := Z y p.1) (fun b c => by
    rw [hA, eval_smul_of_isHomogeneous (hF.isHomogeneous_tensor y hy i b c)]
    simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]) (by rw [hA]; exact h)
  rw [hA] at h1
  rw [← h1, ← polynomialOperator_smul (hF.contDiffAt_coneFunction hy hm hs p)]
  congr 1
  funext w
  rw [hA, (hF.isHomogeneousAlong hy hs).coneFunction_smul_apply ha, Pi.smul_apply, smul_eq_mul]

/-- **The operators solve the deformation equation** on the sections that are holomorphic. -/
theorem holdsWhereLocally_frameOperator
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) (l : ℕ) (i : Fin N) :
    HoldsWhereLocally (Q.smoothSections k)
      (Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
          (coordVariation Q C y i (Q.projIrr p)) (Q.cov k s p)
          (Q.cov k (frameOperator Z q k l y i s) p) := by
  intro s hs O hO hol p hp
  have hev := hF.eventually_coneFunction hy hm hs (eventually_of_mem (hO.mem_nhds hp) hol)
  have hh := hF.isHomogeneousAlong hy hs
  have hφ := fun p => hF.contDiffAt_coneFunction hy hm hs p
  set φ := coneFunction (fun p : IrrTotal Q => Z y p.1) k s with hφdef
  have hφs : ∀ p : IrrTotal Q, φ (Z y p.1) = s p := fun p => by
    simpa using hh.coneFunction_apply one_ne_zero p
  let c : ℝ → EuclideanSpace ℝ (Fin N) := fun τ => y + τ • EuclideanSpace.single i 1
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = y := by simp [c]
  -- the path of sections
  let F : ℝ × IrrTotal Q → ℂ := fun x => φ (Z (c x.1) x.2.1)
  have hFs : ContMDiffAt (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞ F (0, p) := by
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) ∞
        (fun x : ℝ × IrrTotal Q => (c x.1, x.2)) (0, p) :=
      ContMDiffAt.prodMk (ContMDiffAt.comp (0, p) (g := c) (f := Prod.fst)
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
        contMDiffAt_fst) contMDiffAt_snd
    refine ContMDiffAt.comp (0, p) (g := φ) (f := fun x : ℝ × IrrTotal Q => Z (c x.1) x.2.1) ?_
      (ContMDiffAt.comp (0, p) (g := fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q => Z x.1 x.2.1)
        (by simp only [hc0]; exact hF.contMDiffAt_frame hy p) h1)
    simp only [hc0]
    exact (hφ p).contMDiffAt
  have hA : ∀ p' : IrrTotal Q, deriv (fun τ => F (τ, p')) 0 =
      fderiv ℝ φ (Z y p'.1) (frameVelocity Z y i p') := fun p' => by
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := φ) (f := fun τ => Z (c τ) p'.1) ?_
      (hasDerivAt_pi.2 fun a => hF.hasDerivAt_frame hy i p' a)).deriv
    simp only [hc0]
    exact ((hφ p').differentiableAt (by simp)).hasFDerivAt
  -- their covariant derivatives
  obtain ⟨π, hπ, hπp⟩ := exists_dprojL Q p
  have hπp' : Q.dproj p = π := funext hπp
  let D : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] ℂ := fun τ =>
    (covDerivL (𝓡 (moduliDim g n + 1)) Q.θ k (fun p => F (τ, p)) p).toLinearMap
  have hDcov : ∀ τ, D τ = Q.cov k (fun p => F (τ, p)) p := fun τ =>
    funext fun v => covDerivL_apply Q.θ k (fun p => F (τ, p)) p v
  have hD' : ∀ v, HasDerivAt (fun τ => D τ v) (Q.cov k (fun p => deriv (fun τ => F (τ, p)) 0) p v)
      0 := fun v => by
    simp only [hDcov, QuantumModuli.cov, covDeriv]
    refine (hasDerivAt_mfderiv_param hFs v).add (HasDerivAt.const_mul _ ?_)
    have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun τ => F (τ, p)) 0 :=
      ContMDiffAt.comp (0 : ℝ) (f := fun τ => (τ, p)) hFs
        (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (h1.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hJ : ∀ X, HasDerivAt (fun τ => Q.complexStructure (C.lift (c τ))
      (C.isTeichmullerPoint_lift (c τ)) (Q.projIrr p) X)
        (coordVariation Q C y i (Q.projIrr p) X) 0 := fun X =>
    DifferentiableAt.hasDerivAt ((hD (Q.projIrr p) X (c 0)).comp (0 : ℝ) (f := c)
      ((differentiableAt_id.smul_const _).const_add y))
  have hlin : ∀ᶠ τ in 𝓝 (0 : ℝ), IsComplexLinearOver π (Q.complexStructure (C.lift (c τ))
      (C.isTeichmullerPoint_lift (c τ)) (Q.projIrr p)) (D τ) := by
    have h1 : Tendsto (fun τ => Z (c τ) p.1) (𝓝 0) (𝓝 (Z y p.1)) := by
      have h := (hasDerivAt_pi.2 fun a => hF.hasDerivAt_frame hy i p a).continuousAt.tendsto
      simpa using h
    filter_upwards [h1.eventually hev, hc.continuousAt.eventually
      (by rw [hc0]; exact hF.isOpen.mem_nhds hy)] with τ hτ hτW
    rw [← hπp', hDcov]
    refine isHolomorphicAt_comp (ζ := fun p : IrrTotal Q => Z (c τ) p.1)
      ((hF.contMDiff_frame hτW).mdifferentiable (by simp) p)
      (fun a => (hF.mem_verlindeFibre _ hτW a).2.1 p) hτ.2 (fderiv_self hτ.2 ?_)
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with a ha
    exact hh.coneFunction_smul_apply ha _
  have hdef := satisfiesDeformationEquation_of_family hπ (D := D)
    (map_zero (Q.J (C.lift (c 0)) (C.isTeichmullerPoint_lift (c 0)) (Q.projIrr p))) hD' hJ hlin
  have hF0 : (fun p => F (0, p)) = s := funext fun p => by
    simp only [F, hc0]
    exact hφs p
  have hJ0 : Q.complexStructure (C.lift (c 0)) (C.isTeichmullerPoint_lift (c 0)) =
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) := by rw [hc0]
  rw [hDcov, hF0] at hdef
  have hdef' : SatisfiesDeformationEquation (Q.dproj p)
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p))
      (coordVariation Q C y i (Q.projIrr p)) (Q.cov k s p)
      (Q.cov k (fun p => deriv (fun τ => F (τ, p)) 0) p) := by
    rw [← hJ0, hπp']
    exact hdef
  -- the second order part is a holomorphic section
  have hψ : DifferentiableAt ℂ (polynomialOperator (q y i) φ) (Z y p.1) :=
    differentiableAt_polynomialOperator (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)
  have hB : Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k
      (fun p => polynomialOperator (q y i) φ (Z y p.1)) p := by
    refine isHolomorphicAt_comp (ζ := fun p : IrrTotal Q => Z y p.1)
      ((hF.contMDiff_frame hy).mdifferentiable (by simp) p)
      (fun a => (hF.mem_verlindeFibre _ hy a).2.1 p) hψ (fderiv_self hψ ?_)
    have h1 : Tendsto (fun a : ℂ => a • Z y p.1) (𝓝 1) (𝓝 (Z y p.1)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)), h1.eventually hev] with a ha ha'
    exact hF.polynomialOperator_smul_apply hy hm hs i p ha ha'.1
  -- the sum of both parts
  have hAd : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
      (fun p => deriv (fun τ => F (τ, p)) 0) p :=
    (ContMDiffAt.comp p (f := fun p => ((0 : ℝ), p)) (contMDiffAt_fderiv_fst hFs 1)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hBd : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
      (fun p => polynomialOperator (q y i) φ (Z y p.1)) p :=
    MDifferentiableAt.comp (f := fun p : IrrTotal Q => Z y p.1) p
      (hψ.restrictScalars ℝ).mdifferentiableAt ((hF.contMDiff_frame hy).mdifferentiable (by simp) p)
  have hU : frameOperator Z q k l y i s = fun p => deriv (fun τ => F (τ, p)) 0 -
      (2 * ((k : ℕ) + l : ℂ))⁻¹ * polynomialOperator (q y i) φ (Z y p.1) := funext fun p => by
    rw [hA, frameOperator]
  intro w w' w'' hw' hw''
  have h1 : Q.cov k _ p w' = Complex.I * Q.cov k _ p w := hB w w' hw'
  rw [hU, cov_sub_const_mul hAd hBd, cov_sub_const_mul hAd hBd, h1]
  linear_combination hdef' w w' w'' hw' hw''

end IsHitchinFrame

end FurtherTheory.Faithful

end
