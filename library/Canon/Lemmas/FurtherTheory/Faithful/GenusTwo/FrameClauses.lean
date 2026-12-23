/-
The properties of Hitchin's operators in homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameSection

/-!
# The properties of Hitchin's operators in homogeneous coordinates

The operators of `frameOperator` are linear, preserve the smooth sections, commute with the twists,
and map the global holomorphic sections to functions that extend continuously over the reducible
points.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.frameOperator_mulVec`: linear changes of the coordinates.
* `FurtherTheory.Faithful.IsHitchinFrame.frameOperator_eval`: the operator on polynomials.
-/

open FlatConnection Filter QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups Matrix

noncomputable section

namespace FurtherTheory.Faithful.IsHitchinFrame

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {k : ℕ+}
  {s s' : IrrTotal Q → ℂ}

include hF hy

/-- The operators at points whose coordinates differ by a constant matrix. -/
theorem frameOperator_mulVec {A : Matrix (Fin m) (Fin m) ℂ} {p p' : IrrTotal Q}
    (h : ∀ y ∈ W, Z y p'.1 = A *ᵥ Z y p.1) {i : Fin N}
    (hq : ∀ a b, MvPolynomial.eval (A *ᵥ Z y p.1) (q y i a b) =
      ∑ a', ∑ b', A a a' * A b b' * MvPolynomial.eval (Z y p.1) (q y i a' b'))
    (hφ : ContDiffAt ℝ ∞ (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (Z y p'.1)) {c : ℂ}
    (hs : coneFunction (fun p : IrrTotal Q => Z y p.1) k s' =ᶠ[𝓝 (Z y p.1)]
      c • fun w => coneFunction (fun p : IrrTotal Q => Z y p.1) k s (A *ᵥ w)) (l : ℕ) :
    frameOperator Z q k l y i s' p = c * frameOperator Z q k l y i s p' := by
  have hφ' := hφ
  rw [h y hy] at hφ'
  have hA : ContDiffAt ℝ ∞ (fun w : Fin m → ℂ => A *ᵥ w) (Z y p.1) :=
    ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).restrictScalars ℝ).contDiff.contDiffAt
  have hc : ContDiffAt ℝ ∞
      (fun w => coneFunction (fun p : IrrTotal Q => Z y p.1) k s (A *ᵥ w)) (Z y p.1) :=
    ContDiffAt.comp (f := fun w : Fin m → ℂ => A *ᵥ w) (Z y p.1) hφ' hA
  rw [frameOperator, frameOperator, polynomialOperator_congr hs, polynomialOperator_smul hc,
    polynomialOperator_comp hq hφ', hs.fderiv_eq, fderiv_const_smul (hc.differentiableAt (by simp)),
    smul_apply, fderiv_comp_mulVec (hφ'.differentiableAt (by simp)), ← h y hy,
    ← hF.frameVelocity_mulVec hy h, smul_eq_mul]
  ring

variable (hm : moduliDim g n + 2 = 2 * m) (l : ℕ) (i : Fin N)

include hm

/-- The operators preserve the smooth sections. -/
theorem frameOperator_mem (hs : s ∈ Q.smoothSections k) :
    frameOperator Z q k l y i s ∈ Q.smoothSections k := by
  refine ⟨fun p => ContMDiffAt.comp (f := fun p => ((y, (0 : ℝ)), p)) p
    (hF.contMDiffAt_frameOperator hy hm (fun _ => hs) (hs.1.comp contMDiff_snd) l i 0 p)
      (contMDiffAt_const.prodMk contMDiffAt_id), fun c p p' h => ?_⟩
  have hc : (c : ℂ) ≠ 0 := Circle.coe_ne_zero c
  have hA : ∀ w : Fin m → ℂ, ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ w = (c : ℂ) • w :=
    fun w => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : frameOperator Z q k l y i s p' =
      ((c : ℂ) ^ (k : ℕ))⁻¹ * frameOperator Z q k l y i s p := by
    refine hF.frameOperator_mulVec hy (A := (c : ℂ) • 1) (fun y hy => ?_) (fun a b => ?_)
      (hF.contDiffAt_coneFunction hy hm hs p) (.of_forall fun w => ?_) l
    · rw [hA, hF.frame_smul hy h]
    · rw [hA, eval_smul_of_isHomogeneous (hF.isHomogeneous_tensor y hy i a b)]
      simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
    · rw [Pi.smul_apply, hA, (hF.isHomogeneousAlong hy hs).coneFunction_smul_apply hc, smul_eq_mul,
        inv_mul_cancel_left₀ (pow_ne_zero _ hc)]
  rw [h1, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero _ hc)]

/-- The operators are additive. -/
theorem frameOperator_add (hs : s ∈ Q.smoothSections k) (hs' : s' ∈ Q.smoothSections k) :
    frameOperator Z q k l y i (s + s') =
      frameOperator Z q k l y i s + frameOperator Z q k l y i s' := funext fun p => by
  have h := hF.contDiffAt_coneFunction hy hm hs p
  have h' := hF.contDiffAt_coneFunction hy hm hs' p
  rw [Pi.add_apply, frameOperator, frameOperator, frameOperator, coneFunction_add,
    polynomialOperator_add h h', fderiv_add (h.differentiableAt (by simp))
      (h'.differentiableAt (by simp)), add_apply]
  ring

/-- The operators are complex linear. -/
theorem frameOperator_smul (a : ℂ) (hs : s ∈ Q.smoothSections k) :
    frameOperator Z q k l y i (a • s) = a • frameOperator Z q k l y i s := funext fun p => by
  have h := hF.contDiffAt_coneFunction hy hm hs p
  rw [Pi.smul_apply, frameOperator, frameOperator, coneFunction_smul, polynomialOperator_smul h,
    fderiv_const_smul (h.differentiableAt (by simp)), smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The operators commute with the twists. -/
theorem commutesWithPullback_frameOperator {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    CommutesWithPullback (Q.smoothSections k) (frameOperator Z q k l y i) Ψ.restrict := by
  intro s hs
  obtain ⟨A, hA, hq⟩ := hF.exists_twistMatrix χ Ψ
  have hA' : ∀ y ∈ W, ∀ p, Z y (Ψ.restrict p).1 = A *ᵥ Z y p.1 := fun y hy p => by
    rw [Ψ.restrict_apply, hA y hy]
  have hs' : IsHomogeneousAlong (fun p : IrrTotal Q => Z y p.1) k (s ∘ Ψ.restrict) :=
    fun p p' a h => hF.isHomogeneousAlong hy hs _ _ a (by
      beta_reduce at h ⊢
      rw [hA' y hy, hA' y hy, h, Matrix.mulVec_smul])
  refine funext fun p => ?_
  rw [hF.frameOperator_mulVec hy (fun y hy => hA' y hy p) (fun a b => hq y hy i a b _)
    (hF.contDiffAt_coneFunction hy hm hs _) (c := 1) ?_ l, one_mul, Function.comp_apply]
  rw [one_smul]
  refine hF.coneFunction_eventuallyEq hy hm hs' (.of_forall fun p' a ha => ?_)
  rw [Matrix.mulVec_smul, ← hA' y hy]
  exact (hF.isHomogeneousAlong hy hs).coneFunction_apply ha _

/-- The operators on the homogeneous polynomials in the coordinates. -/
theorem frameOperator_eval {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k)
    (hs : ∀ p : IrrTotal Q, s p = MvPolynomial.eval (Z y p.1) P) (p : IrrTotal Q) :
    frameOperator Z q k l y i s p =
      ∑ a, MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a P) * frameVelocity Z y i p a -
        (2 * ((k : ℕ) + l : ℂ))⁻¹ * MvPolynomial.eval (Z y p.1)
          (∑ a, ∑ b, q y i a b * MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) := by
  have h1 : coneFunction (fun p : IrrTotal Q => Z y p.1) k s =ᶠ[𝓝 (Z y p.1)]
      fun z => MvPolynomial.eval z P := by
    refine hF.coneFunction_eventuallyEq hy hm (fun p p' a h => ?_) (.of_forall fun p' a _ => ?_)
    · beta_reduce at h
      rw [hs, hs, h, eval_smul_of_isHomogeneous hP]
    · rw [hs, eval_smul_of_isHomogeneous hP]
  have h2 := (hasFDerivAt_eval P (Z y p.1)).restrictScalars ℝ
  rw [frameOperator, polynomialOperator_congr h1, h1.fderiv_eq, h2.fderiv, polynomialOperator_eval]
  simp

/-- The values of the operators on the holomorphic sections extend continuously. -/
theorem hasContinuousExtension_frameOperator
    (hs : s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y)) :
    HasContinuousExtension (fun p : IrrTotal Q => p.1) (frameOperator Z q k l y i s) := by
  obtain ⟨P, hP, hsP⟩ := hF.exists_isHomogeneous y hy k s hs
  choose F hF' hFp using hF.hasContinuousExtension y hy i
  have h := fun P : MvPolynomial (Fin m) ℂ =>
    (MvPolynomial.continuous_eval P).comp (hF.continuous_frame y hy)
  exact ⟨fun x => ∑ a, MvPolynomial.eval (Z y x) (MvPolynomial.pderiv a P) * F a x -
    (2 * ((k : ℕ) + l : ℂ))⁻¹ * MvPolynomial.eval (Z y x)
      (∑ a, ∑ b, q y i a b * MvPolynomial.pderiv a (MvPolynomial.pderiv b P)),
    (continuous_finsetSum _ fun a _ => (h _).mul (hF' a)).sub (continuous_const.mul (h _)),
    fun p => by
      simp only [hFp]
      exact (hF.frameOperator_eval hy hm l i hP hsP p).symm⟩

end FurtherTheory.Faithful.IsHitchinFrame

end
