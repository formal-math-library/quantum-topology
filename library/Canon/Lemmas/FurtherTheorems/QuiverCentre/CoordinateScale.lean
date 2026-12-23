/-
Multiplication of the coordinates of representations of a quiver by a number.
-/
import Canon.QuantumGroup.QuantumQuiver.Framed
import Mathlib.Data.Complex.Basic

/-!
# Multiplication of all coordinates by a number

* `FurtherTheorems.QuiverCentre.exists_coordinateScale`: the injective endomorphism of
  `O(M_fr(Q, d))` that multiplies every coordinate by a number.
-/

namespace FurtherTheorems.QuiverCentre

open QuantumGroup SourceTargetQuiver

variable (Q : SourceTargetQuiver.{0, 0}) (d : Q.I₀ → ℕ)

/-- The **multiplication of all coordinates** by `c ≠ 0` is an injective endomorphism of the
coordinate ring. -/
theorem exists_coordinateScale {c : ℂ} (hc : c ≠ 0) :
    ∃ s : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuiverCoordinateRing ℂ Q d, Function.Injective s ∧
      ∀ x i j, s (QuiverCoordinateRing.gen ℂ Q d x i j) =
        c • QuiverCoordinateRing.gen ℂ Q d x i j := by
  let s (c : ℂ) : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuiverCoordinateRing ℂ Q d :=
    MvPolynomial.aeval (σ := Q.Entry d) (S₁ := QuiverCoordinateRing ℂ Q d) fun e =>
      c • QuiverCoordinateRing.gen ℂ Q d e.1 e.2.1 e.2.2
  have hs (c : ℂ) (x i j) : s c (QuiverCoordinateRing.gen ℂ Q d x i j) =
      c • QuiverCoordinateRing.gen ℂ Q d x i j :=
    MvPolynomial.aeval_X (R := ℂ) (S₁ := QuiverCoordinateRing ℂ Q d) _ _
  refine ⟨s c, Function.LeftInverse.injective (g := s c⁻¹) fun f => ?_, hs c⟩
  have e : (s c⁻¹).comp (s c) = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun x => by
    show s c⁻¹ (s c (QuiverCoordinateRing.gen ℂ Q d x.1 x.2.1 x.2.2)) =
      QuiverCoordinateRing.gen ℂ Q d x.1 x.2.1 x.2.2
    rw [hs, map_smul, hs, smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact DFunLike.congr_fun e f

end FurtherTheorems.QuiverCentre
