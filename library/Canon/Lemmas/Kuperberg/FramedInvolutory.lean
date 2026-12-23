/-
For involutory Hopf algebras Kuperberg's framed invariant is his invariant of oriented manifolds.
-/
import Canon.Kuperberg.FramedInvariant
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.Phase
import Canon.Lemmas.Hopf.InvolutoryIntegral

/-!
# The framed invariant of an involutory Hopf algebra

Let `H` be a finite-dimensional involutory Hopf algebra whose dimension is not zero in the ground
field. Then `H` and its dual are unimodular, so that the phase element is `1`, the dual phase
element is the counit, all twisted integrals are the integral and the tilt is the identity. The
scalar of a framed Heegaard diagram is then the scalar of the diagram for Kuperberg's rule for
involutory Hopf algebras, which does not see the framing.

## Main results

* `Kuperberg.dualPhase_eq_counit_of_isInvolutory`, `Kuperberg.phaseElement_eq_one_of_isInvolutory`.
* `Kuperberg.framedContraction_eq_codeValue_of_involutory`: the framed contraction as a
  contraction of the rule for involutory Hopf algebras.
* `Kuperberg.IsFramedValue.isValue_of_isInvolutory`: a scalar of a framed Heegaard diagram of a
  manifold is a value of Kuperberg's invariant of the oriented manifold.
-/

open scoped Manifold ContDiff

namespace Kuperberg

open Hopf Coalgebra HopfAlgebra TensorProduct Module

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- For a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
the dual phase element is the counit. -/
theorem dualPhase_eq_counit_of_isInvolutory (P : IntegralPair k H) (hS : Hopf.IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) : dualPhase P = counit := by
  have he := (Hopf.isLeftIntegral_iff_isRightIntegral_of_isInvolutory hS hd P.cointegral).2
    P.isRightIntegral
  refine LinearMap.ext fun x => ?_
  show P.integral (x * P.cointegral) = counit x
  rw [he x, map_smul, P.integral_cointegral, smul_eq_mul, mul_one]

/-- For a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
the phase element is `1`. -/
theorem phaseElement_eq_one_of_isInvolutory (P : IntegralPair k H) (hS : Hopf.IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) : phaseElement P = 1 := by
  have hμ := (Hopf.isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory hS hd P.integral).2
    P.isRightIntegralOn
  unfold phaseElement
  rw [hμ P.cointegral, P.integral_cointegral, one_smul]

/-- For an involutory Hopf algebra whose phase element is `1` and whose dual phase element is
the counit, the framed contraction is a contraction of Kuperberg's rule for involutory Hopf
algebras: every lower circle carries `e`, every upper circle
`μ`, and a crossing carries the identity when its exponent `n` is even and the antipode when it
is odd. -/
theorem framedContraction_eq_codeValue_of_involutory {ι X : Type*} [Fintype ι] [Fintype X]
    [DecidableEq X] (b : Basis ι k H) (P : IntegralPair k H)
    (hS : ∀ x : H, antipode k (antipode k x) = x) (ha : phaseElement P = 1)
    (hα : dualPhase P = counit) (lower upper : List (ℤ × List X)) (n t : X → ℤ) :
    framedContraction b P lower upper n t =
      IsValue.codeValue b P.cointegral P.integral (lower.map Prod.snd)
        (upper.map Prod.snd) (fun p => if Even (n p) then 1 else -1) := by
  unfold framedContraction IsValue.codeValue
  simp only [List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => by simp [twistedCointegral_eq_of_counit hα]
  · exact List.map_congr_left fun c _ => by simp [twistedIntegral_eq_of_one ha]
  · funext p
    rw [crossingMap, tiltPow_eq_id (tilt_eq_id_of_involutory hS hα)
      (tiltInv_eq_id_of_involutory hS hα), antipodeEquiv_zpow_of_involutory hS]
    by_cases h : Even (n p) <;> simp [h]

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- **The framed invariant of an involutory Hopf algebra.** Let `H` be a finite-dimensional
involutory Hopf algebra whose dimension is not zero in the field. A scalar of a framed Heegaard
diagram of the manifold `M`, for any framing, is a value of Kuperberg's invariant of `M` with
its orientation: it is the scalar of the same diagram for the rule for involutory Hopf
algebras. -/
theorem IsFramedValue.isValue_of_isInvolutory {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {z : k} (h : IsFramedValue k H o F H₁ H₂ α β z)
    (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) : IsValue k H o z := by
  obtain ⟨hcpt, hbd, P, m, b, c, lower, upper, n, t, el, mu, hcode, -, -, rfl⟩ := h
  have hα := dualPhase_eq_counit_of_isInvolutory P hS hd
  have ha := phaseElement_eq_one_of_isInvolutory P hS hd
  have hcd := isHeegaardCode_of_isFramedHeegaardCode hcode
  refine ⟨hS, hd, finrank_euclideanSpace_fin, hcpt, hbd, P.cointegral, P.integral,
    (Hopf.isLeftIntegral_iff_isRightIntegral_of_isInvolutory hS hd _).2 P.isRightIntegral,
    (Hopf.isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory hS hd _).2 P.isRightIntegralOn,
    P.integral_cointegral, m, b, g, H₁, H₂, _, β, c, _, _, _, hcd, ?_⟩
  rw [framedContraction_eq_codeValue_of_involutory b P hS ha hα]
  congr 1
  · simp [List.map_ofFn, Function.comp_def]
  · simp [List.map_ofFn, Function.comp_def]
  · funext x
    simp only [Int.even_add_one]
    split_ifs <;> simp

end Kuperberg
