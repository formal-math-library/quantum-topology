import Canon.Lemmas.Gauge.CheegerChernSimons.Pushforward
import Canon.Published2.GaugeTheory.InducedConnection

/-!
# Connections pushed forward along a representation of `SL(2, ℂ)`

Let `φ` be a differentiable multiplicative map of `2 × 2` matrices to `n × n` matrices, and let `h`
be its restriction to a homomorphism from `SL(2, ℂ)` to `SL(n, ℂ)`.  A connection `A` for `SL(2, ℂ)`
is pushed forward by `Gauge.Connection.pushforward` to the connection given by the derivative of `φ`
at `1`.  This is the only connection induced by `A` and `h` in the sense of
`Published2.GaugeTheory.IsInducedConnection`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Published2.Links.Gauge

open _root_.Gauge GaugeTheory

variable {n : ℕ} {φ : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin n) (Fin n) ℂ}

/-- The derivative at `1` is the differential of the map on one-parameter groups. -/
theorem map_exp_smul (hφ : Differentiable ℝ φ) (X : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    φ (NormedSpace.exp (t • X)) = NormedSpace.exp (t • pushLie φ X) := by
  set Y := pushLie φ X with hY
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (NormedSpace.exp (s • X)))
      (φ (NormedSpace.exp (s • X)) * Y) s := fun s => by
    have h2 := (hφ (NormedSpace.exp (s • X))).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const X s)
    have h3 := fderiv_apply_mul hφ (NormedSpace.exp (s • X)) X 1
    rw [mul_one, mul_one, map_one, mul_one] at h3
    rw [← h3]
    exact h2
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  have h4 : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => φ (NormedSpace.exp (s • X)) * NormedSpace.exp (s • -Y)) 0 s := fun s =>
    ((h1 s).mul (hasDerivAt_exp_smul_const' (-Y) s)).congr_deriv (by
      rw [neg_mul, mul_neg, mul_assoc, add_neg_cancel])
  have h5 := is_const_of_deriv_eq_zero (fun s => (h4 s).differentiableAt)
    (fun s => (h4 s).deriv) t 0
  simp only [zero_smul, NormedSpace.exp_zero, map_one, mul_one] at h5
  have h6 : NormedSpace.exp (t • -Y) * NormedSpace.exp (t • Y) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl Y).neg_left.smul_left t).smul_right t),
      ← smul_add, neg_add_cancel, smul_zero, NormedSpace.exp_zero]
  rw [← mul_one (φ _), ← h6, ← mul_assoc, h5, one_mul]

/-- Two elements with the same one-parameter group are equal. -/
theorem eq_of_exp_smul_eq {X Y : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) : X = Y := by
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  rw [funext h] at h1
  exact h1.unique h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The connection pushed forward** along `φ` is the one induced by the restriction of `φ` to the
special linear groups. -/
theorem isInducedConnection_iff_eq_pushforward (hφ : Differentiable ℝ φ)
    (hmem : ∀ X, X.trace = 0 → pushLie φ X ∈ lieAlgebra (specialLinearMker n))
    (h : specialLinearMker 2 →* specialLinearMker n)
    (hh : ∀ g : specialLinearMker 2, (h g : Matrix (Fin n) (Fin n) ℂ) = φ g)
    (A : Connection I M (specialLinearMker 2)) (A' : Connection I M (specialLinearMker n)) :
    IsInducedConnection h A A' ↔ A' = A.pushforward hmem := by
  have h1 : IsInducedConnection h A (A.pushforward hmem) := fun x v t =>
    (hh _).trans (map_exp_smul hφ _ t)
  refine ⟨fun h2 => ?_, fun e => e ▸ h1⟩
  have key : A'.toFun = (A.pushforward hmem).toFun := funext fun x =>
    ContinuousAlternatingMap.ext fun v => eq_of_exp_smul_eq fun t =>
      (h2 x v t).symm.trans (h1 x v t)
  cases A'
  congr

end Published2.Links.Gauge
