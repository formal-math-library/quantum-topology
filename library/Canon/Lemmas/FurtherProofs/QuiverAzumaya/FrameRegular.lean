/-
The element of lowest degree of the fibre over all frames is regular.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameSection
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.LowestMonomial

/-!
# The element of lowest degree

Over a point of the classical fibre of `ξ` the moment matrices of the framed quiver are scalars.  So
the fibre at the origin of the frames is a matrix algebra, and the monomial `t` of lowest degree
satisfies `t b t = t` for some `b`.

* `FurtherProofs.QuiverAzumaya.IsFrameFibre.exists_mul_lowestMonomial_mul`: this element.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya MvPolynomial

namespace FurtherProofs.QuiverAzumaya

/-- Scalar matrices have invertible corners. -/
theorem hasCorners_smul_one {k : Type*} [Field k] {n : ℕ} {c : k} (hc : c ≠ 0) :
    HasCorners (c • (1 : Matrix (Fin n) (Fin n) k)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩, ?_⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, one_mul]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, one_mul]
    · rwa [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
        Matrix.submatrix_one _ (Fin.succ_injective n)]

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B}
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
      MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {ξ : Q.I₀ → ℂˣ}

/-- The element of lowest degree is regular. -/
theorem IsFrameFibre.exists_mul_lowestMonomial_mul [GradedAlgebra 𝒜]
    (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j) (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0) :
    ∃ b, j (lowestMonomial _ (frame d v₀) q ℓ) * b * j (lowestMonomial _ (frame d v₀) q ℓ) =
      j (lowestMonomial _ (frame d v₀) q ℓ) := by
  refine h.isFibre.exists_mul_lowestMonomial_mul h.gen_mem h.X_mem fun v => ?_
  rcases v with v | c
  · have e : (FramedCoordinateRing.momentMap ℂ Q d v).map x = (ξ v : ℂ) ^ ℓ • 1 :=
      Matrix.ext fun i k => by
        rw [Matrix.map_apply, apply_momentMap hx]
        simp [Matrix.one_apply]
    refine (congrArg HasCorners (Matrix.ext fun i k => ?_)).mpr
      (hasCorners_smul_one (pow_ne_zero ℓ (ξ v).ne_zero))
    rw [Matrix.map_apply, h.moment, constantCoeff_C]
    exact congrFun (congrFun e i) k
  · refine (congrArg HasCorners (Matrix.ext fun i k => ?_)).mpr hasCorners_one
    rw [Matrix.map_apply, h.moment_new, map_one, Subsingleton.elim (α := Fin 1) i k,
      Matrix.one_apply_eq]

end FurtherProofs.QuiverAzumaya

end
