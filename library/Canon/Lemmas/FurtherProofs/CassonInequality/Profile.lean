import Canon.Lemmas.FurtherProofs.CassonInequality.BalancedDeformation
import Canon.Lemmas.FurtherProofs.CassonInequality.ComplexShape
import Canon.Lemmas.FurtherProofs.CassonInequality.LaplaceTransform

/-!
# Partition functions that are Laplace transforms

Let the partition functions of the fully balanced shapes of a triangulation be the values of a
Laplace transform at a linear form of the angles, up to phases that are exponentials of a quadratic
polynomial.  Then the Laplace transform is bounded on vertical lines by the weights of the shapes.

## Main definitions

* `FurtherProofs.CassonInequality.Profile`
* `FurtherProofs.CassonInequality.Profile.rate`

## Main results

* `FurtherProofs.CassonInequality.Profile.exists_norm_laplace_le`
-/

noncomputable section

open Complex Filter MeasureTheory QuantumTeichmuller
open QuantumTeichmuller.OrderedTriangulation
open scoped Real Topology

namespace FurtherProofs.CassonInequality

/-- Functions whose Laplace transforms give the partition functions of the fully balanced shapes at
the parameters `b` with `b + b⁻¹ = Q > 0`, with a linear form of the angles as the variable and up
to the exponential of a quadratic polynomial of the angles. -/
structure Profile (X : OrderedTriangulation) where
  /-- The functions. -/
  wave : ℂ → ℝ → ℂ
  /-- The linear form. -/
  form : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ
  /-- The terms of degree two of the polynomial. -/
  quad : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ
  /-- The terms of degree one of the polynomial. -/
  lin : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ
  /-- The constant term of the polynomial. -/
  const : ℝ
  quad_comm : ∀ v w, quad v w = quad w v
  spec : ∀ (b : ℂ) (Q : ℝ), 0 < Q → b + b⁻¹ = (Q : ℂ) → ∀ α : X.Shape, α.IsFullyBalanced →
    LaplaceIntegrable (wave b) Q (form α.angle) ∧
      α.HasPartitionValue b (exp (((quad α.angle α.angle + lin α.angle + const : ℝ) : ℂ) *
        (Q : ℂ) ^ 2 * I) * laplace (wave b) Q (form α.angle))

variable {X : OrderedTriangulation}

namespace Profile

variable (P : Profile X)

/-- The rate at which the modulus of the Laplace transform may change along an imaginary
direction. -/
def rate (α δ : X.Tet → Fin 3 → ℝ) : ℝ :=
  shapeRate X α δ + (2 * P.quad α δ + P.lin δ)

/-- The difference of two rates. -/
theorem rate_add_smul (α δ δ' : X.Tet → Fin 3 → ℝ) (s : ℝ) :
    P.rate (α + s • δ') δ = P.rate α δ + s * (angleForm X δ' δ / (4 * π) + 2 * P.quad δ' δ) := by
  have h : shapeRate X (α + s • δ') δ = shapeRate X α δ + s * (angleForm X δ' δ / (4 * π)) := by
    simp only [shapeRate, angleForm, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := Real.pi_pos
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [rate, rate, h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **The Laplace transform on a vertical line** is bounded by the weights of a shape. -/
theorem exists_norm_laplace_le (hX : X.IsNondegenerate) (hc : X.IsClosed) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Profile X) (b : ℂ) (Q : ℝ), 0 < Q → b + b⁻¹ = (Q : ℂ) →
      ∀ α : X.Shape, α.IsFullyBalanced → ∀ δ ∈ balancedSpace X, ∀ N : X.Tet → ℝ,
        (∀ t, ∀ u x₀ : ℝ, ‖extWeight b Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π) u x₀‖ ≤
          N t * (1 + |u|) ^ (-(X.decayExponent : ℝ))) →
        ∀ σ : ℝ, ‖laplace (P.wave b) Q (P.form α.angle + σ * P.form δ * I)‖ ≤
          C * (∏ t, N t) * (1 + |σ| * Q * ‖δ‖) ^ X.decayExponent *
            Real.exp (Q ^ 2 * (σ * P.rate α.angle δ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_hasPartitionValue hX hc
  refine ⟨C, hC, fun P b Q hQ hb α hα δ hδ N hN σ => ?_⟩
  obtain ⟨r, hr, hline⟩ := exists_isFullyBalanced_add hα hδ
  obtain ⟨p₀, hp₀⟩ : ∃ p, p = P.quad α.angle α.angle + P.lin α.angle + P.const := ⟨_, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p, p = 2 * P.quad α.angle δ + P.lin δ := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, p = P.quad δ δ := ⟨_, rfl⟩
  set G : ℂ → ℂ := fun z => exp ((p₀ + p₁ * z + p₂ * z ^ 2) * (Q : ℂ) ^ 2 * I) *
    laplace (P.wave b) Q (P.form α.angle + z * P.form δ) with hG
  have hGd : DifferentiableOn ℂ G {z | |z.re| < r} := fun z hz => by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul (by fun_prop) ?_)
    rcases eq_or_ne (P.form δ) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨s₁, h1, h2⟩ := exists_between (show |z.re| < r from hz)
      have hs₁ : 0 < s₁ := (abs_nonneg _).trans_lt h1
      obtain ⟨β, hβ, hβe⟩ := hline s₁ (by rwa [abs_of_pos hs₁])
      obtain ⟨γ, hγ, hγe⟩ := hline (-s₁) (by rwa [abs_neg, abs_of_pos hs₁])
      have i1 := (P.spec b Q hQ hb β hβ).1
      have i2 := (P.spec b Q hQ hb γ hγ).1
      rw [hβe, map_add, map_smul, smul_eq_mul] at i1
      rw [hγe, map_add, map_smul, smul_eq_mul] at i2
      obtain ⟨j1, j2⟩ := abs_lt.1 h1
      have hre : (P.form α.angle + z * P.form δ : ℂ).re = P.form α.angle + z.re * P.form δ := by
        simp
      refine DifferentiableAt.comp (g := laplace (P.wave b) Q)
        (f := fun z : ℂ => P.form α.angle + z * P.form δ) z ?_ (by fun_prop)
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · exact differentiableAt_laplace hQ i1 i2 (by rw [hre]; nlinarith) (by rw [hre]; nlinarith)
      · exact differentiableAt_laplace hQ i2 i1 (by rw [hre]; nlinarith) (by rw [hre]; nlinarith)
  have key := h b Q hQ hb α.angle δ r hr G hGd (fun s hs => ?_) N hN σ
  · have e : laplace (P.wave b) Q (P.form α.angle + σ * P.form δ * I) =
        exp (-((p₀ + p₁ * (σ * I) + p₂ * (σ * I) ^ 2) * (Q : ℂ) ^ 2 * I)) * G (σ * I) := by
      rw [hG, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      ring_nf
    rw [e, norm_mul, norm_exp]
    have e2 : (-((p₀ + p₁ * (σ * I) + p₂ * (σ * I) ^ 2) * (Q : ℂ) ^ 2 * I)).re =
        Q ^ 2 * (σ * p₁) := by
      rw [show -((p₀ + p₁ * (σ * I) + p₂ * (σ * I) ^ 2) * (Q : ℂ) ^ 2 * I) =
        ((Q ^ 2 * (σ * p₁) : ℝ) : ℂ) + ((-(p₀ - p₂ * σ ^ 2) * Q ^ 2 : ℝ) : ℂ) * I by
          push_cast
          linear_combination (-(p₁ : ℂ) * σ * Q ^ 2 - p₂ * σ ^ 2 * Q ^ 2 * I) * I_sq]
      simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    rw [e2]
    refine (mul_le_mul_of_nonneg_left key (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [rate, ← hp₁, mul_add σ, mul_add (Q ^ 2), Real.exp_add]
    ring
  · obtain ⟨β, hβ, hβe⟩ := hline s hs
    refine ⟨β, hβe, ?_⟩
    convert (P.spec b Q hQ hb β hβ).2 using 1
    rw [hG, hβe]
    have e1 : P.quad (α.angle + s • δ) (α.angle + s • δ) + P.lin (α.angle + s • δ) + P.const =
        p₀ + p₁ * s + p₂ * s ^ 2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        P.quad_comm δ α.angle, hp₀, hp₁, hp₂]
      ring
    rw [e1]
    simp only [map_add, map_smul, smul_eq_mul]
    push_cast
    rfl

end Profile

end FurtherProofs.CassonInequality

end
