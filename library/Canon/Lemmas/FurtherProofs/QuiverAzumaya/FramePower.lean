/-
The powers of the entries of an edge pair with a given moment matrix.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeFactorUnit
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ReflectionSection

/-!
# Powers of the entries of an edge pair

Let `F`, `D` be an edge pair of square matrices at a root of unity.  If the classical matrix of `F`
is scalar and the moment matrix is the one of a scalar, then the classical matrix of `D` is zero.

* `FurtherProofs.QuiverAzumaya.pow_eq_zero_of_isEdgePair`: the statement.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius

namespace FurtherProofs.QuiverAzumaya

variable {q : ℂˣ} {ℓ N : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]

/-- **Powers of an edge pair over the trivial point of the moment map.**  If the `ℓ`-th powers of
the first matrix form a scalar matrix, and those of the moment matrix are the ones of a scalar, then
the entries of the second matrix have vanishing `ℓ`-th powers. -/
theorem pow_eq_zero_of_isEdgePair (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    {F D : Matrix (Fin N) (Fin N) B} (h : IsEdgePair q F D) {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ i j, F i j ^ ℓ = if i = j then algebraMap ℂ B c else 0)
    {f : ReflectionAlgebra q N →ₐ[ℂ] B} {z : ℂ} (hz : z ≠ 0)
    (hf : (reflGen q N).map f * (1 + ((q : ℂ) - ↑q⁻¹) • (F * D)) = z • 1)
    (hf0 : (reflectionCoeff q N ℓ).map f = (z ^ ℓ) • 1) (i j : Fin N) : D i j ^ ℓ = 0 := by
  obtain ⟨g, hg, hg'⟩ := exists_twist ℓ f (inv_mul_cancel₀ hz)
  have hgm : (reflGen q N).map g = z⁻¹ • (reflGen q N).map f := Matrix.ext hg
  have hgm' : (reflectionCoeff q N ℓ).map g = 1 := by
    have : (reflectionCoeff q N ℓ).map g = z⁻¹ ^ ℓ • (reflectionCoeff q N ℓ).map f := Matrix.ext hg'
    rw [this, hf0, smul_smul, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_smul]
  have h₁ : (reflGen q N).map g * (1 + ((q : ℂ) - ↑q⁻¹) • (F * D)) = 1 := by
    rw [hgm, Matrix.smul_mul, hf, smul_smul, inv_mul_cancel₀ hz, one_smul]
  obtain ⟨e₁, e₂⟩ := reflGen_map_mul g
  have h₂ : (1 + ((q : ℂ) - ↑q⁻¹) • (F * D)) * (reflGen q N).map g = 1 := by
    rw [← left_inv_eq_right_inv e₂ h₁, e₂]
  have e := coeff_mul_momentPowers hℓ hℓ1 hq h h₂ h₁
  have hg₀ : reflectionLift _ _ (h.momentFactor_inv_reflection h₂ h₁) h₁ h₂ = g :=
    reflectionAlgHom_ext fun i j => reflectionLift_gen _ _ _ i j
  have hFc : F.map (· ^ ℓ) = c • 1 := Matrix.ext fun i j => by
    rw [Matrix.map_apply, hF, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero,
      Algebra.algebraMap_eq_smul_one]
  rw [hg₀, hgm', Matrix.one_mul, add_eq_left, hFc, Matrix.smul_mul, Matrix.one_mul, smul_smul] at e
  have hq2 : (q : ℂ) - ↑q⁻¹ ≠ 0 := fun h0 => by
    have h2 : (q : ℂ) ^ 2 = 1 := by
      nth_rewrite 1 [sq, sub_eq_zero.1 h0]
      exact q.inv_mul
    obtain rfl : ℓ = 2 := le_antisymm (Nat.le_of_dvd two_pos (hq.dvd_of_pow_eq_one 2 h2)) hℓ1
    exact absurd hℓ (by decide)
  exact (smul_eq_zero_iff_right (mul_ne_zero (pow_ne_zero ℓ hq2) hc)).1 (congrFun (congrFun e i) j)

end FurtherProofs.QuiverAzumaya

end
