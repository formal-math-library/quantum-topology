import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirror
import Canon.Lemmas.Analysis.AnalyticMultiIndex
import Canon.Lemmas.TopologicalRecursion.PotentialSeries
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The functions on the mirror curve of a torus-knot brane

The function `V` solves the equation of the mirror curve, and `U` and `V` are monomials in the
functions `X` and `Y` of the brane.  The coordinates of the curve are the inverses of the roots
`X ^ (1 / Q)`.  A function which is holomorphic near the origin has exactly one divisible part.

## Main results

* `GromovWitten.TorusKnotBrane.eq_mirrorV_iff`
* `StatementNotions.TorusKnotMirror.eq_mirrorX_and_eq_mirrorY_iff`
* `GromovWitten.TorusKnotBrane.isMirrorCoordinate_iff_exists_root`
* `GromovWitten.TorusKnotBrane.existsUnique_hasDivisiblePart`
-/

open Filter
open scoped Topology

namespace GromovWitten.TorusKnotBrane

/-- Over a point `U` with `1 + q U ≠ 0`, the only point of the curve `1 + U + V + q U V = 0` is
`V = mirrorV q U`. -/
theorem eq_mirrorV_iff {q U : ℂ} (h : 1 + q * U ≠ 0) (V : ℂ) :
    V = mirrorV q U ↔ 1 + U + V + q * U * V = 0 := by
  rw [mirrorV, eq_div_iff h]
  exact ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩

/-- **Mirror coordinates** are the inverse maps of the roots `η = X ^ (1 / Q)` that are local
coordinates of the curve around the point `(U, V) = (0, -1)`. -/
theorem isMirrorCoordinate_iff_exists_root {P : ℤ} {Q : ℕ} {q : ℂ} {ρ : ℂ → ℂ} :
    IsMirrorCoordinate P Q q ρ ↔ 0 < Q ∧ ∃ η : ℂ → ℂ,
      (AnalyticAt ℂ η 0 ∧ η 0 = 0 ∧ deriv η 0 ≠ 0) ∧
        (∀ᶠ U in 𝓝 0, η U ^ Q = mirrorX P Q q U) ∧ ∀ᶠ U in 𝓝 0, ρ (η U) = U := by
  constructor
  · rintro ⟨hQ, ha, h0, h1, hX⟩
    have hr := ha.hasStrictDerivAt.eventually_right_inverse h1
    have hη := ha.hasStrictDerivAt.to_localInverse h1
    have hη0 : ha.hasStrictDerivAt.localInverse ρ _ 0 h1 (ρ 0) = 0 :=
      HasStrictFDerivAt.localInverse_apply_image ..
    have han := ha.analyticAt_localInverse h1
    rw [h0] at hr hη hη0 han
    have hlim := hη.hasDerivAt.continuousAt.tendsto
    rw [hη0] at hlim
    refine ⟨hQ, _, ⟨han, hη0, ?_⟩, ?_, hr⟩
    · rw [hη.hasDerivAt.deriv]
      exact inv_ne_zero h1
    · filter_upwards [hr, hlim.eventually hX] with U e e'
      rw [← e', e]
  · rintro ⟨hQ, η, ⟨ha, h0, h1⟩, hX, hρ⟩
    have hd := ha.hasStrictDerivAt.to_local_left_inverse h1 hρ
    rw [h0] at hd
    refine ⟨hQ, h0 ▸ (analyticAt_comp_iff_of_deriv_ne_zero ha h1).1 (analyticAt_id.congr ?_), ?_,
      ?_, ?_⟩
    · exact hρ.mono fun U e => e.symm
    · simpa only [h0] using hρ.self_of_nhds
    · rw [hd.hasDerivAt.deriv]
      exact inv_ne_zero h1
    · have hmap := ha.hasStrictDerivAt.map_nhds_eq h1
      rw [h0] at hmap
      rw [← hmap, eventually_map]
      filter_upwards [hX, hρ] with U e e'
      rw [e', e]

/-- A function that is holomorphic near the origin has exactly one part of degrees divisible by
`Q`. -/
theorem existsUnique_hasDivisiblePart {n : ℕ} (Q : ℕ) {W : (Fin n → ℂ) → ℂ}
    (hW : AnalyticAt ℂ W 0) : ∃! a, HasDivisiblePart Q W a := by
  obtain ⟨c, hc⟩ := hW.exists_hasSum_prod_pow
  refine ⟨fun μ => c fun i => Q * μ i, ⟨c, hc, fun μ => rfl⟩, fun a ⟨c', hc', ha⟩ => ?_⟩
  have h := TopologicalRecursion.coeff_eq_zero_of_hasSum (c := fun e => c' e - c e) (by
    filter_upwards [hc, hc'] with η h h'
    simpa [sub_mul] using h'.sub h)
  exact funext fun μ => (ha μ).trans (sub_eq_zero.1 (congrFun h _))

end GromovWitten.TorusKnotBrane

namespace StatementNotions.TorusKnotMirror

open GromovWitten.TorusKnotBrane

private theorem zpow_mul_zpow_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (i j k l m n : ℤ) :
    (a ^ i * b ^ j) ^ k * (a ^ l * b ^ m) ^ n = a ^ (i * k + l * n) * b ^ (j * k + m * n) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    zpow_add₀ ha, zpow_add₀ hb]

/-- The functions `X` and `Y` are coordinates on the torus: `X = U ^ Q V ^ P` and `Y = U ^ γ V ^ δ`
exactly when `U = X ^ δ Y ^ (-P)` and `V = X ^ (-γ) Y ^ Q`. -/
theorem eq_mirrorX_and_eq_mirrorY_iff {P Q γ δ : ℤ} (h : Q * δ - P * γ = 1) {q U X Y : ℂ}
    (hU : U ≠ 0) (hV : mirrorV q U ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) :
    X = mirrorX P Q q U ∧ Y = mirrorY γ δ q U ↔
      U = X ^ δ * Y ^ (-P) ∧ mirrorV q U = X ^ (-γ) * Y ^ Q := by
  simp only [mirrorX, mirrorY]
  constructor
  · rintro ⟨rfl, rfl⟩
    rw [zpow_mul_zpow_mul hU hV, zpow_mul_zpow_mul hU hV,
      show Q * δ + γ * -P = 1 by linear_combination h, show P * δ + δ * -P = 0 by ring,
      show Q * -γ + γ * Q = 0 by ring, show P * -γ + δ * Q = 1 by linear_combination h]
    simp
  · rintro ⟨h1, h2⟩
    rw [h2, h1, zpow_mul_zpow_mul hX hY, zpow_mul_zpow_mul hX hY,
      show δ * Q + -γ * P = 1 by linear_combination h, show -P * Q + Q * P = 0 by ring,
      show δ * γ + -γ * δ = 0 by ring, show -P * γ + Q * δ = 1 by linear_combination h]
    simp

end StatementNotions.TorusKnotMirror
