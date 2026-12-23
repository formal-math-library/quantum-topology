/-
Duals of tangent vectors and harmonic Beltrami differentials.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.HarmonicVelocity
import Canon.Lemmas.FurtherNotions.WeilPetersson.TangentVector

/-!
# Duals and harmonic Beltrami differentials

A tangent vector of the Teichmüller space has the dual `ψ` for the Weil–Petersson co-metric exactly
when it is the vector of the harmonic Beltrami differential `(i / 2) y² ψ̄`.

## Main results

* `FurtherNotions.WeilPetersson.isDual_iff_exists_beltrami_eq`: the characterisation of the dual.
-/

open UpperHalfPlane Teichmuller
open scoped MatrixGroups ModularForm ComplexConjugate

namespace FurtherNotions.WeilPetersson

variable {S Sbar V : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {ι : S → Sbar} {g n : ℕ} {X : V → FiniteAreaSpace S} {y v : V} {p : ℍ → S}
  {ψ : QuadraticDifferential p}

omit [TopologicalSpace S] in
/-- A quadratic differential `φ` has the value `⟨φ, ψ⟩` on a field with the Beltrami differential
`(i / 2) y² ψ̄`. -/
theorem pairing_eq_of_beltrami_eq {W : ℍ → ℂ}
    (h : ∀ z, beltrami W z = Complex.I / 2 * z.im ^ 2 * conj (ψ z))
    (φ : QuadraticDifferential p) : pairing p W φ = coMetric p φ ψ := by
  rw [pairing, coMetric, ← MeasureTheory.integral_const_mul]
  refine congrArg (MeasureTheory.integral _) (funext fun z => ?_)
  rw [h]
  linear_combination -φ z * conj (ψ z) * (z.im : ℂ) ^ 2 * Complex.I_mul_I

/-- **The dual of a quadratic differential is its harmonic Beltrami differential**: on a surface
with punctures, `ψ` is dual to the velocity of `X` at `y` along `v` if and only if this velocity is
that of a field `W` with `∂W/∂z̄ = (i / 2) y² ψ̄`. -/
theorem isDual_iff_exists_beltrami_eq (hι : Surface.IsPuncturedSurface ι g n) :
    IsDual X y v p ψ ↔ ∃ W, IsVelocity X y v p W ∧
      ∀ z, beltrami W z = Complex.I / 2 * z.im ^ 2 * conj (ψ z) := by
  refine ⟨fun ⟨W₀, hW₀, h₀⟩ => ?_, fun ⟨W, hW, h⟩ => ⟨W, hW, pairing_eq_of_beltrami_eq h⟩⟩
  obtain ⟨ψ', hψ⟩ : ∃ ψ' : QuadraticDifferential p, ∀ z, ψ' z = -(Complex.I / 2) * ψ z :=
    ⟨-(Complex.I / 2) • ψ, fun _ => rfl⟩
  obtain ⟨C, hC⟩ := exists_bound hW₀.1.choose hι ψ'
  obtain ⟨P, hP⟩ : ∃ P, IsPotential ψ' P := exists_isPotential (mdifferentiable_iff.1 ψ'.holo')
  obtain ⟨K, -, hK⟩ := hP.exists_norm_harmonicField_le hC
  have h (z : ℍ) : beltrami (harmonicField P) z = Complex.I / 2 * z.im ^ 2 * conj (ψ z) := by
    rw [hP.beltrami_harmonicField, hψ, map_mul, map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  refine ⟨harmonicField P, (isVelocity_iff_pairing_eq hι hW₀ hP.contDiffOn_harmonicField
    ⟨max C K, fun z => ⟨?_, ?_⟩⟩ fun γ hγ => hP.exists_slash_sub γ
      (SlashInvariantFormClass.slash_action_eq ψ' _ (Subgroup.mem_map_of_mem _ hγ))).2
    fun φ => (pairing_eq_of_beltrami_eq h φ).trans (h₀ φ).symm, h⟩
  · refine le_max_of_le_left (le_of_eq_of_le ?_ (hC z))
    rw [hP.beltrami_harmonicField, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg z.im_pos.le, mul_comm]
  · exact (hK z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end FurtherNotions.WeilPetersson
