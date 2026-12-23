import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinates about a saddle of index two

In four real coordinates the linear flow with two contracting and two expanding rates is, in pairs
of complex numbers, the flow that contracts the first and expands the second.

## Main definitions

* `FurtherProofs.DInvariant.SmallFacts.saddleFlow`: the flow on pairs.
* `FurtherProofs.DInvariant.SmallFacts.saddleEquiv`: the coordinates.

## Main results

* `FurtherProofs.DInvariant.SmallFacts.linFlow_saddleEquiv`: the flow in the coordinates.
-/

noncomputable section

namespace FurtherProofs.DInvariant.SmallFacts

/-- The flow on pairs of complex numbers that contracts the first and expands the second. -/
def saddleFlow (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (Real.exp (-t) • p.1, Real.exp t • p.2)

/-- The real and imaginary parts of the two numbers, the first turned by `J`. -/
def saddleEquiv (J : ℂ ≃ₗᵢ[ℝ] ℂ) : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv <|
    { toFun := fun p => WithLp.toLp 2 (Fin.append ![(J p.1).re, (J p.1).im] ![p.2.re, p.2.im])
      map_add' := fun p q => by
        ext l
        fin_cases l <;> simp [Fin.append, Fin.addCases]
      map_smul' := fun c p => by
        ext l
        fin_cases l <;> simp [Fin.append, Fin.addCases, Complex.smul_re, Complex.smul_im,
          -Complex.real_smul]
      invFun := fun y => (J.symm ⟨y 0, y 1⟩, ⟨y 2, y 3⟩)
      left_inv := fun p => by
        refine Prod.ext ((LinearIsometryEquiv.symm_apply_eq J).2 (Complex.ext ?_ ?_))
          (Complex.ext ?_ ?_) <;> rfl
      right_inv := fun y => by
        ext l
        fin_cases l <;> simp [Fin.append, Fin.addCases] }

/-- The linear flow in the coordinates. -/
theorem linFlow_saddleEquiv (J : ℂ ≃ₗᵢ[ℝ] ℂ) (t : ℝ) (q : ℂ × ℂ) :
    Canon.linFlow 2 t (saddleEquiv J q) = saddleEquiv J (saddleFlow t q) := by
  ext l
  fin_cases l <;>
    simp [Canon.linFlow, Canon.morseSign, saddleEquiv, saddleFlow, Fin.append, Fin.addCases,
      Complex.smul_re, Complex.smul_im, -Complex.real_smul]

end FurtherProofs.DInvariant.SmallFacts

end
