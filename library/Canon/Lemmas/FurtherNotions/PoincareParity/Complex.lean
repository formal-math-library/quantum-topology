/-
The complex structures on pairs and the extended Hessian in the quaternion frame.
-/
import Canon.Lemmas.FurtherNotions.PoincareGrade.QuotientPairs
import Canon.Lemmas.FurtherNotions.PoincareParity.Flow

/-!
# The quaternion frame and the complex structures on pairs

In the quaternion frame of the three-sphere and of its quotients the extended Hessian of every
connection, plus the reflection `(γ, b) ↦ (-γ, b)`, commutes with two anticommuting complex
structures on pairs: the term of order zero that comes from the brackets of the frame is then a
multiple of the identity.

## Main results

* `FurtherNotions.PoincareParity.extendedHessian_add_reflect_comm`: on a quotient of the sphere.
* `FurtherNotions.PoincareParity.four_dvd_of_isSpectralFlow_quotient`: four divides the spectral flow.
-/

open Set Module InstantonFloer.Closed FarTopology.InstantonClosed GaugeAnalysis Manifold3
  GaugeAnalysis.SphereGrade FurtherNotions.InstantonFloer FurtherNotions.PoincareGrade
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)
open FarTopology.InstantonClosed.Cylinder (isSmoothPair_pairI)

noncomputable section

namespace FurtherNotions.PoincareParity

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The extended Hessian plus the reflection on the three-sphere: the only term of order zero
beside the connection is minus the identity. -/
theorem extendedHessian_add_reflect_sphere (A : Form RoundThree) (v : Pair RoundThree) :
    extendedHessian sphereModel A v + reflect v =
      (fun x => -(∑ a, (sphereModel.deriv a (v.2 a) x + ⁅A a x, v.2 a x⁆)) - v.1 x, fun a x =>
        sphereModel.deriv a v.1 x + ⁅A a x, v.1 x⁆ +
          (sphereModel.deriv (a + 1) (v.2 (a + 2)) x + ⁅A (a + 1) x, v.2 (a + 2) x⁆) -
          (sphereModel.deriv (a + 2) (v.2 (a + 1)) x + ⁅A (a + 2) x, v.2 (a + 1) x⁆) -
          v.2 a x) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · change covAdjoint sphereModel A v.2 x + -v.1 x = _
    simp only [covAdjoint, frameDivergence_sphereModel, zero_smul, add_zero, sub_eq_add_neg]
  · change covDeriv sphereModel A v.1 a x + starCovCurl sphereModel A v.2 a x + v.2 a x = _
    have h := sum_structureFunction_sphere x (fun k => v.2 k x) a
    simp only [covDeriv, starCovCurl, h]
    module

/-- The derivative of a negated function. -/
theorem deriv_neg_sphere (a : Fin 3) {f : RoundThree → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (x : RoundThree) :
    sphereModel.deriv a (-f) x = -sphereModel.deriv a f x := by
  have h := sphereModel.deriv_const_smul a (-1) ((hf x).mdifferentiableAt (by simp))
  simpa using h

/-- **The three-sphere**: the extended Hessian of every connection plus the reflection of pairs
commutes with both complex structures. -/
theorem extendedHessian_add_reflect_comm_sphere (A : Form RoundThree) {v : Pair RoundThree}
    (hv : IsSmoothPair v) {K : Pair RoundThree → Pair RoundThree} (hK : K = pairI ∨ K = pairJ) :
    extendedHessian sphereModel A (K v) + reflect (K v) =
      K (extendedHessian sphereModel A v + reflect v) := by
  have hb := fun a => (hv.2.2 a).1
  have hl : ∀ p q : ℍ[ℝ], ⁅p, -q⁆ = -⁅p, q⁆ := fun p q => by
    simp only [Ring.lie_def, mul_neg, neg_mul, neg_sub]
    abel
  have k0 : (0 : Fin 3) + 1 = 1 ∧ (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧
    (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 := by decide
  have hI : ∀ w : Pair RoundThree, (pairI w).1 = -w.2 0 ∧ (pairI w).2 0 = w.1 ∧
    (pairI w).2 1 = w.2 2 ∧ (pairI w).2 2 = -w.2 1 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hJ : ∀ w : Pair RoundThree, (pairJ w).1 = -w.2 1 ∧ (pairJ w).2 0 = -w.2 2 ∧
    (pairJ w).2 1 = w.1 ∧ (pairJ w).2 2 = w.2 0 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hext : ∀ {w w' : Pair RoundThree}, (∀ x, w.1 x = w'.1 x ∧ w.2 0 x = w'.2 0 x ∧
      w.2 1 x = w'.2 1 x ∧ w.2 2 x = w'.2 2 x) → w = w' := fun {w w'} h =>
    Prod.ext (funext fun x => (h x).1) (funext fun a => funext fun x => by
      fin_cases a
      exacts [(h x).2.1, (h x).2.2.1, (h x).2.2.2])
  rw [extendedHessian_add_reflect_sphere, extendedHessian_add_reflect_sphere]
  rcases hK with rfl | rfl <;> refine hext fun x => ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [hI, hJ, Fin.sum_univ_three, k0, Pi.neg_apply, deriv_neg_sphere _ (hb _), hl] <;>
    abel

variable {G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)} [Finite G]
  {e : OrientedFrame (SphereQuotient.orientation G)}
  (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
    e.toFun a (sphereCover G x))

include he in
/-- **A quotient of the three-sphere**: the extended Hessian of every connection plus the reflection
of pairs commutes with both complex structures. -/
theorem extendedHessian_add_reflect_comm (A : Form (SphereQuotient G))
    {v : Pair (SphereQuotient G)} (hv : IsSmoothPair v) :
    extendedHessian e A (pairI v) + reflect (pairI v) = pairI (extendedHessian e A v + reflect v) ∧
      extendedHessian e A (pairJ v) + reflect (pairJ v) =
        pairJ (extendedHessian e A v + reflect v) := by
  have key : ∀ {K : Pair (SphereQuotient G) → Pair (SphereQuotient G)}
      {L : Pair RoundThree → Pair RoundThree}, (L = pairI ∨ L = pairJ) →
      (∀ w, liftPair (K w) = L (liftPair w)) → IsSmoothPair (K v) →
      extendedHessian e A (K v) + reflect (K v) = K (extendedHessian e A v + reflect v) :=
    fun {K L} hL hKL hK => liftPair_injective <| by
      have h := extendedHessian_add_reflect_comm_sphere (liftForm A) (isSmoothPair_liftPair hv) hL
      rw [← hKL, extendedHessian_liftPair he hK, extendedHessian_liftPair he hv] at h
      rw [hKL]
      exact h
  refine ⟨key (.inl rfl) (fun w => Prod.ext rfl (funext fun a => by fin_cases a <;> rfl))
    (isSmoothPair_pairI hv), key (.inr rfl) (fun w => Prod.ext rfl (funext fun a => by
      fin_cases a <;> rfl)) (isSmoothPair_pairJ hv)⟩

variable [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)]
  (π : (loopFreeFamily e).Element)

include he in
/-- **The flow is divisible by four** along a path of connections of a quotient of the sphere, if at
its two ends `δ` is no eigenvalue of the extended Hessian plus `u` times the reflection. -/
theorem four_dvd_of_isSpectralFlow_quotient {A A' : Form (SphereQuotient G)}
    {B : ℝ → Form (SphereQuotient G)} (hB : IsPath A A' B) {δ : ℝ}
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ C, C = A ∨ C = A' → ∀ v, IsSmoothPair v →
      extendedHessian e C v + u • reflect v = δ • v → v = 0) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian (loopFreeFamily e) π δ (B t)) 0 1 n) : 4 ∣ n := by
  have hH : ∀ A (u : Pair (SphereQuotient G)),
      hessian (loopFreeFamily e) π A u = extendedHessian e A u := fun A u => by
    have hg : (loopFreeFamily e).gradientDeriv π A u.2 = 0 := by
      funext a x
      simp [PerturbationFamily.gradientDeriv, gradient_loopFreeFamily]
    rw [hessian, hg, Prod.mk_zero_zero, add_zero]
  refine four_dvd_of_isSpectralFlow (loopFreeFamily e) π hB (fun t v hv => ?_) (fun t v hv => ?_)
    (fun u hu C hC v hv hv' => hends u hu C hC v hv (hH C v ▸ hv')) h
  · rw [hH, hH, (extendedHessian_add_reflect_comm he _ hv).1]
  · rw [hH, hH, (extendedHessian_add_reflect_comm he _ hv).2]

end FurtherNotions.PoincareParity
