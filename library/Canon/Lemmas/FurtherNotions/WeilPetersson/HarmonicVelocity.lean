import Canon.Lemmas.FurtherNotions.WeilPetersson.HarmonicField

/-!
# Velocities with a harmonic field

The vector field of a potential of a bounded quadratic differential `ψ` is the velocity of every
path in the Teichmüller space along which the lengths of the closed geodesics change by the real
parts of the periods of `ψ`.  Its Beltrami differential is `y² ψ̄`, so a quadratic differential `φ`
takes the value `-2i ⟨φ, ψ⟩` on it.  Hence `ψ` itself is dual to the velocity that belongs to
`-(i / 2) ψ`, which changes the lengths by half the imaginary parts of the periods of `ψ`.

## Main results

* `FurtherNotions.WeilPetersson.exists_isVelocity_of_hasDerivAt_length`: the velocity of `ψ`.
* `FurtherNotions.WeilPetersson.isDual_of_hasDerivAt_length`: the velocity with the dual `ψ`.
-/

open UpperHalfPlane Teichmuller
open scoped MatrixGroups ModularForm ComplexConjugate

namespace FurtherNotions.WeilPetersson

variable {S V : Type*} [TopologicalSpace S] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : V → FiniteAreaSpace S} {y v : V} {p : ℍ → S} {ψ : QuadraticDifferential p} {C : ℝ}

/-- **The velocity of a quadratic differential**: when the lengths of the closed geodesics change
by the real parts of the periods of `ψ`, the velocity is a field on which quadratic differentials
take `-2i` times their products with `ψ` as values. -/
theorem exists_isVelocity_of_hasDerivAt_length
    (hp : ∃ hp : IsFiniteAreaUniformization p, FiniteAreaSpace.mk p hp = X y)
    (hC : ∀ z : ℍ, ‖ψ z‖ * z.im ^ 2 ≤ C)
    (hlen : ∀ (c : C(Circle, S)) (g : SL(2, ℝ)) (L : ℝ), 0 < L →
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        p (g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) →
      HasDerivAt (fun t : ℝ => FiniteAreaSpace.lengthFunction c (X (y + t • v)))
        (∫ s in (0 : ℝ)..L, (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))
          ((⟨Real.exp s, Real.exp_pos s⟩ : {r : ℝ // 0 < r}) • I) *
            (Real.exp s * Complex.I) ^ 2).re 0) :
    ∃ W, IsVelocity X y v p W ∧ ∀ φ, pairing p W φ = -2 * Complex.I * coMetric p φ ψ := by
  obtain ⟨P, hP⟩ : ∃ P, IsPotential ψ P := exists_isPotential (mdifferentiable_iff.1 ψ.holo')
  obtain ⟨K, -, hK⟩ := hP.exists_norm_harmonicField_le hC
  refine ⟨harmonicField P, ⟨hp, hP.contDiffOn_harmonicField, ⟨max C K, fun z => ⟨?_, ?_⟩⟩,
    fun γ hγ => hP.exists_slash_sub γ
      (SlashInvariantFormClass.slash_action_eq ψ _ (Subgroup.mem_map_of_mem _ hγ)),
    fun c g L hL h => hP.alongGeodesic_sub g L ▸ hlen c g L hL h⟩, fun φ => ?_⟩
  · refine le_max_of_le_left (le_of_eq_of_le ?_ (hC z))
    rw [hP.beltrami_harmonicField, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg z.im_pos.le, mul_comm]
  · exact (hK z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · refine congrArg (-2 * Complex.I * ·) (congrArg (MeasureTheory.integral _) (funext fun z => ?_))
    rw [hP.beltrami_harmonicField]
    ring

/-- **Duals of velocities**: a bounded quadratic differential is dual to the velocity along which
the lengths of the closed geodesics change by half the imaginary parts of its periods. -/
theorem isDual_of_hasDerivAt_length
    (hp : ∃ hp : IsFiniteAreaUniformization p, FiniteAreaSpace.mk p hp = X y)
    (hC : ∀ z : ℍ, ‖ψ z‖ * z.im ^ 2 ≤ C)
    (hlen : ∀ (c : C(Circle, S)) (g : SL(2, ℝ)) (L : ℝ), 0 < L →
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        p (g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) →
      HasDerivAt (fun t : ℝ => FiniteAreaSpace.lengthFunction c (X (y + t • v)))
        ((∫ s in (0 : ℝ)..L, (⇑ψ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))
          ((⟨Real.exp s, Real.exp_pos s⟩ : {r : ℝ // 0 < r}) • I) *
            (Real.exp s * Complex.I) ^ 2).im / 2) 0) :
    IsDual X y v p ψ := by
  obtain ⟨ψ', hψ⟩ : ∃ ψ' : QuadraticDifferential p, ∀ z, ψ' z = -(Complex.I / 2) * ψ z :=
    ⟨-(Complex.I / 2) • ψ, fun _ => rfl⟩
  have hC' (z : ℍ) : ‖ψ' z‖ * z.im ^ 2 ≤ 1 / 2 * C := by
    rw [hψ, norm_mul, mul_assoc, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hC z) one_half_pos.le
  obtain ⟨W, hW, h⟩ := exists_isVelocity_of_hasDerivAt_length hp hC' fun c g L hL hc =>
    (hlen c g L hL hc).congr_deriv <| by
      simp only [slash_coe_apply, hψ, mul_assoc, intervalIntegral.integral_const_mul]
      simp
      ring
  refine ⟨W, hW, fun φ => (h φ).trans ?_⟩
  rw [coMetric, ← MeasureTheory.integral_const_mul]
  refine congrArg (MeasureTheory.integral _) (funext fun z => ?_)
  rw [hψ, map_mul, map_neg, map_div₀, Complex.conj_I, map_ofNat]
  linear_combination -φ z * conj (ψ z) * (z.im : ℂ) ^ 2 * Complex.I_mul_I

end FurtherNotions.WeilPetersson
