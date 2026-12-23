/-
The isomorphism of Morton and Samuelson and the actions of `SL₂(ℤ)`, as printed.
-/
import Canon.Homfly.TorusSkein.Proofs

/-!
# The isomorphism of Morton and Samuelson as printed

The HOMFLYPT skein algebra of the torus is the elliptic Hall algebra at `q = t = s⁻²`, and the two
actions of `SL₂(ℤ)` correspond.  The isomorphism sends the generator `u_x` to a non-zero multiple of
`P_x`, the power sum in an annulus of the class `x`.  This holds for every embedding of the annulus:
`P_x` does not depend on it.

## Main results

* `FurtherProofs.exists_algEquiv_slAction`: the printed claim.
-/

open Matrix Homfly Homfly.TorusAlgebra

namespace FurtherProofs

/-- **The elliptic Hall algebra at `q = t = s⁻²` and the skein algebra of the torus** are
isomorphic by a map that sends each `u_x` to a non-zero multiple of `P_x` and respects the actions
of `SL₂(ℤ)`. -/
theorem exists_algEquiv_slAction {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    ∃ Φ : EllipticHall.DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), (∃ P, IsSlopePowerSum v s x P) ∧
        ∃ c : K, c ≠ 0 ∧ ∀ P, IsSlopePowerSum v s x P →
          Φ (EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) = c • P) ∧
      ∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (e : EllipticHall.DiagonalAlgebra s),
        Φ (EllipticHall.DiagonalAlgebra.slAction s γ e) = mappingClassMap _ _ _ γ (Φ e) := by
  obtain ⟨Φ, hu, hγ, -⟩ := exists_algEquiv_slAction_proved s v hs hv
  obtain ⟨⟨Ψ, hΨ⟩, -⟩ := exists_algEquiv_diagonalAlgebra_proved s v hs hv
  refine ⟨Φ, fun x hx => ⟨(hΨ x hx).1, ?_⟩, hγ⟩
  obtain ⟨c, P, hc, hP, h⟩ := hu x hx
  exact ⟨c, hc, fun Q hQ => by
    rw [h, Ψ.injective (((hΨ x hx).2 Q hQ).trans ((hΨ x hx).2 P hP).symm)]⟩

end FurtherProofs
