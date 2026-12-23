/-
The derivatives of homogeneous coordinates in turned directions of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameEquation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Homogeneous
import Canon.Lemmas.FurtherTheory.Faithful.Operator.VariationPairing

/-!
# The velocity of homogeneous coordinates in turned directions

The complex structures of the moduli space depend holomorphically on the point of Teichmüller space:
with a direction there is a turned one, in which the derivative of the complex structure is the
turned derivative.  The derivative of homogeneous coordinates in the turned direction is then the
imaginary unit times their derivative in the given direction, up to a linear map.

## Main results

* `FurtherNotions.HitchinOperator.exists_sum_frameVelocity_eq`
* `FurtherNotions.HitchinOperator.sum_coordVariation_eq_zero`: the complex structure does not change
  where the velocity of the coordinates is linear in the coordinates.
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn

namespace FurtherNotions.HitchinOperator

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The covariant derivative along combinations of vectors. -/
theorem cov_sum_smul {k : ℕ+} (s : IrrTotal Q → ℂ) (p : IrrTotal Q) (a : Fin N → ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k s p (∑ i, a i • u i) = ∑ i, a i * Q.cov k s p (u i) := by
  obtain ⟨L, hL⟩ := exists_linearMap_cov k s p
  simp only [← hL, map_sum, map_smul, Complex.real_smul]

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

/-- The derivative of the equation for holomorphic sections, for combinations of the velocities. -/
theorem sum_cov_frameVelocity (c : Fin N → ℂ) (e : Fin m) {p : IrrTotal Q}
    {w w' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    {u : Fin N → EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hw : Q.dproj p w' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
      (Q.dproj p w))
    (hu : ∀ i, Q.dproj p (u i) = coordVariation Q C y i (Q.projIrr p) (Q.dproj p w)) :
    Q.cov 1 (∑ i, c i • fun p : IrrTotal Q => frameVelocity Z y i p e) p w' =
      Complex.I * Q.cov 1 (∑ i, c i • fun p : IrrTotal Q => frameVelocity Z y i p e) p w -
        ∑ i, c i * Q.cov 1 (fun p : IrrTotal Q => Z y p.1 e) p (u i) := by
  have h := fun i => hF.satisfiesDeformationEquation_frameVelocity hy hm
    (differentiable_complexStructure_lift Q C) i p e w w' (u i) hw (hu i)
  rw [cov_sum _ _ _ (fun i => hF.frameVelocity_mem hy hm i e),
    cov_sum _ _ _ (fun i => hF.frameVelocity_mem hy hm i e), Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination c i * h i

/-- **The velocity of the coordinates in a turned direction.** -/
theorem exists_sum_frameVelocity_eq {a b : Fin N → ℝ}
    (h : ∀ x X, ∑ i, b i • coordVariation Q C y i x X =
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x
        (∑ i, a i • coordVariation Q C y i x X)) :
    ∃ B : Matrix (Fin m) (Fin m) ℂ, ∀ p : IrrTotal Q, ∑ i, b i • frameVelocity Z y i p =
      Complex.I • ∑ i, a i • frameVelocity Z y i p + B *ᵥ Z y p.1 := by
  let S : Fin m → IrrTotal Q → ℂ := fun e =>
    ∑ i, ((b i : ℂ) - Complex.I * a i) • fun p : IrrTotal Q => frameVelocity Z y i p e
  have hS : ∀ e, S e ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) := fun e => by
    refine ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (hF.frameVelocity_mem hy hm i e),
      fun p w w' hw => ?_, ?_⟩
    · obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
      choose u hu using fun i => hD (coordVariation Q C y i (Q.projIrr p) (Q.dproj p w))
      have h1 := sum_cov_frameVelocity hF hy hm (fun i => (b i : ℂ) - Complex.I * a i) e hw
        fun i => (hDp (u i)).trans (hu i)
      have h2 : Q.cov 1 (fun p : IrrTotal Q => Z y p.1 e) p (∑ i, b i • u i) =
          Complex.I * Q.cov 1 (fun p : IrrTotal Q => Z y p.1 e) p (∑ i, a i • u i) := by
        refine (hF.mem_verlindeFibre y hy e).2.1 p _ _ ?_
        simp only [hDp, map_sum, map_smul, hu]
        exact h _ _
      rw [cov_sum_smul, cov_sum_smul, Finset.mul_sum] at h2
      refine h1.trans (sub_eq_self.2 ?_)
      simp only [sub_mul, Finset.sum_sub_distrib, h2, mul_assoc, sub_self]
    · choose F hFc hFv using fun i => hF.hasContinuousExtension y hy i e
      refine ⟨fun x => ∑ i, ((b i : ℂ) - Complex.I * a i) * F i x, by fun_prop, fun p => ?_⟩
      simp only [hFv, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
  choose P hP hPS using fun e => hF.exists_isHomogeneous y hy 1 (S e) (hS e)
  choose B hB using fun e => exists_eq_sum_of_isHomogeneous_one (hP e)
  refine ⟨Matrix.of B, fun p => funext fun e => ?_⟩
  have h1 := (hPS e p).trans (hB e _)
  simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    at h1
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul,
    Finset.mul_sum, mulVec, dotProduct, Matrix.of_apply, ← h1, mul_assoc]
  ring

/-- Coordinates with a velocity that is linear in the coordinates do not move the complex
structure. -/
theorem sum_coordVariation_eq_zero {a : Fin N → ℝ} {B : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ p : IrrTotal Q, ∑ i, a i • frameVelocity Z y i p = B *ᵥ Z y p.1)
    (x : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ∑ i, a i • coordVariation Q C y i x X = 0 := by
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  obtain ⟨w, rfl⟩ := hD X
  obtain ⟨w', hw'⟩ := hD (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)
    (D w))
  choose u hu using fun i => hD (coordVariation Q C y i (Q.projIrr p) (D w))
  have h1 : D (∑ i, a i • u i) = ∑ i, a i • coordVariation Q C y i (Q.projIrr p) (D w) := by
    simp only [map_sum, map_smul, hu]
  rw [← h1, ← hDp]
  rw [← hDp, ← hDp] at hw'
  refine hF.dproj_eq_zero y hy p _ (-(Q.θ p (∑ i, a i • u i) * Complex.I)) (funext fun e => ?_)
  have h2 := sum_cov_frameVelocity hF hy hm (fun i => (a i : ℂ)) e hw'
    fun i => (hDp (u i)).trans ((hu i).trans (by rw [hDp]))
  have h3 : ∑ i, (a i : ℂ) • (fun p : IrrTotal Q => frameVelocity Z y i p e) =
      ∑ j, B e j • fun p : IrrTotal Q => Z y p.1 j := funext fun p => by
    simpa [mulVec, dotProduct] using congrFun (h p) e
  have h4 : ∑ j, B e j • (fun p : IrrTotal Q => Z y p.1 j) ∈
      Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) :=
    sum_mem fun j _ => Submodule.smul_mem _ _ (hF.mem_verlindeFibre y hy j)
  have h5 := h4.2.1 p w w' hw'
  rw [h3] at h2
  have h6 : Q.cov 1 (fun p : IrrTotal Q => Z y p.1 e) p (∑ i, a i • u i) = 0 := by
    rw [cov_sum_smul]
    exact sub_eq_self.1 (h2.symm.trans h5)
  rw [hF.mfderiv_frame_apply hy, Pi.smul_apply, smul_eq_mul, neg_mul]
  simp only [QuantumModuli.cov, covDeriv, PNat.one_coe, Nat.cast_one, one_mul] at h6
  exact eq_neg_of_add_eq_zero_left h6

end FurtherNotions.HitchinOperator
