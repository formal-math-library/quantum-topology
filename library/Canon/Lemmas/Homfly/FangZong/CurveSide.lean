/-
The mirror curve of a torus-knot brane as a rescaled curve of a torus knot.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirrorCurve
import Canon.Lemmas.Homfly.TorusKnot.InsertionBase
import Canon.Lemmas.Homfly.TorusKnot.Invariants
import Canon.Lemmas.Homfly.TorusKnot.IsExpansion
import Canon.Lemmas.Homfly.TorusKnot.Recursion
import Canon.Lemmas.TopologicalRecursion.Reparametrise
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The mirror curve and the curve of the torus knot

With `λ = l² = 1 / q` and `s = -q U` the differentials of `log X` and of `-log Y` on the mirror
curve are those of the curve of the torus knot `T(Q, P)` with the exponents `(-γ, δ)`.  So the
ramification points, the conjugations and the invariants are rescaled ones, and a root
`η = X^(1/Q)` is a multiple of one of the torus knot.

## Main results

* `GromovWitten.TorusKnotBrane.logDeriv_mirrorX_eq`, `GromovWitten.TorusKnotBrane.mirrorDy_eq`:
  the differentials.
* `GromovWitten.TorusKnotBrane.exists_mirrorCurve`: ramification points, conjugations,
  coordinate, invariants.
* `GromovWitten.TorusKnotBrane.exists_recursionSetting`: invariants of the mirror curve give
  those of the torus knot, in a setting of its recursion.
* `GromovWitten.TorusKnotBrane.IsMirrorCoordinate.exists_isLocalCoordinate`: the coordinate.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Filter TopologicalRecursion Homfly.TorusKnot
open scoped Topology

variable {P Q : ℕ} {γ δ : ℤ} {l : ℂˣ} {q : ℂ}

/-- The logarithmic derivative of an inverse, at every point. -/
theorem logDeriv_fun_inv_eq_neg (f : ℂ → ℂ) (x : ℂ) :
    logDeriv (fun z => (f z)⁻¹) x = -logDeriv f x := by
  by_cases h : f x = 0
  · simp [logDeriv_apply, h]
  by_cases hd : DifferentiableAt ℂ f x
  · rw [logDeriv_apply, logDeriv_apply, deriv_fun_inv'' hd h]
    field_simp
  · have hi : ¬DifferentiableAt ℂ (fun z => (f z)⁻¹) x := fun hi =>
      hd (by simpa using hi.fun_inv (inv_ne_zero h))
    simp [logDeriv_apply, deriv_zero_of_not_differentiableAt hd,
      deriv_zero_of_not_differentiableAt hi]

/-- The function `V` of the torus knot at `s = -q U`. -/
theorem conifoldV_neg_mul (hq : (l : ℂ) ^ 2 * q = 1) (U : ℂ) :
    conifoldV l (-q * U) = -mirrorV q U := by
  rw [conifoldV, mirrorV, show (l : ℂ) ^ 2 * (-q * U) = -((l : ℂ) ^ 2 * q) * U by ring, hq,
    neg_div, neg_neg]
  congr 1 <;> ring

/-- The constant between the two functions `X` is not zero. -/
theorem mirrorScale_ne_zero (P Q : ℕ) (l : ℂˣ) :
    (-1 : ℂ) ^ (P + Q) * ((l : ℂ) ^ (P + Q))⁻¹ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (inv_ne_zero (pow_ne_zero _ l.ne_zero))

/-- The function `X` of the torus knot at `s = -q U` is a multiple of `U^Q V^P`. -/
theorem spectralX_neg_mul (hq : (l : ℂ) ^ 2 * q = 1) (U : ℂ) :
    spectralX Q P l (-q * U) =
      (-1 : ℂ) ^ (P + Q) * ((l : ℂ) ^ (P + Q))⁻¹ * mirrorX P Q q U := by
  have h : spectralX Q P l (-q * U) =
      (l : ℂ) ^ ((Q : ℤ) - P) * (-q * U) ^ Q * conifoldV l (-q * U) ^ P := spectralX_natCast Q P l _
  have hlQ : (l : ℂ) ^ Q ≠ 0 := pow_ne_zero _ l.ne_zero
  have hlP : (l : ℂ) ^ P ≠ 0 := pow_ne_zero _ l.ne_zero
  have hqQ : (l : ℂ) ^ Q * (l : ℂ) ^ Q * q ^ Q = 1 := by
    rw [← mul_pow, ← mul_pow, ← sq, hq, one_pow]
  rw [h, conifoldV_neg_mul hq, mirrorX, zpow_sub₀ l.ne_zero, zpow_natCast, zpow_natCast,
    neg_pow (mirrorV q U), show -q * U = (-1) * (q * U) by ring, mul_pow (-1 : ℂ), mul_pow q,
    pow_add (-1 : ℂ), pow_add (l : ℂ)]
  field_simp
  simp only [zpow_natCast]
  linear_combination (U ^ Q * mirrorV q U ^ P) * hqQ

/-- **The differential of `log X`** is a rescaled differential of the torus knot. -/
theorem logDeriv_mirrorX_eq (hq : (l : ℂ) ^ 2 * q = 1) :
    logDeriv (mirrorX P Q q) = fun U => -q * spectralDx Q P l (-q * U) := by
  funext U
  have h : (fun u => spectralX Q P l (-q * u)) =
      fun u => (-1 : ℂ) ^ (P + Q) * ((l : ℂ) ^ (P + Q))⁻¹ * mirrorX P Q q u :=
    funext (spectralX_neg_mul hq)
  rw [← logDeriv_const_mul U _ (mirrorScale_ne_zero P Q l), ← h, logDeriv_apply,
    deriv_comp_mul_left (-q) (spectralX Q P l), spectralDx, logDeriv_apply, smul_eq_mul,
    mul_div_assoc]

/-- **The differential of `-log Y`** is a rescaled differential of the torus knot. -/
theorem mirrorDy_eq (hq : (l : ℂ) ^ 2 * q = 1) :
    mirrorDy γ δ q = fun U => -q * spectralDy (-γ) δ l (-q * U) := by
  funext U
  set c := (-q : ℂ) ^ (-γ) * (-1) ^ δ with hc
  have hq0 : q ≠ 0 := right_ne_zero_of_mul_eq_one hq
  have hc0 : c ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 hq0)) (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  set F : ℂ → ℂ := fun t => t ^ (-γ) * (conifoldV l t)⁻¹ ^ δ with hF
  have h : (fun u => F (-q * u)) = fun u => c * (u ^ γ * mirrorV q u ^ δ)⁻¹ := funext fun u => by
    have h2 : (-1 : ℂ) ^ δ * (-1) ^ δ = 1 := by
      rw [← mul_zpow]
      norm_num
    simp only [hF, hc]
    rw [conifoldV_neg_mul hq, mul_zpow, mul_inv, inv_neg,
      show -(mirrorV q u)⁻¹ = (-1) * (mirrorV q u)⁻¹ by ring, mul_zpow (-1 : ℂ),
      inv_zpow (mirrorV q u), zpow_neg u]
    ring
  rw [mirrorDy, ← logDeriv_fun_inv_eq_neg, ← logDeriv_const_mul U c hc0, ← h, logDeriv_apply,
    deriv_comp_mul_left (-q) F, spectralDy, logDeriv_apply, smul_eq_mul, mul_div_assoc]

/-- **The mirror curve**: for `q ≠ 1` and a non-zero discriminant it has two ramification points,
conjugations, a coordinate `η` and invariants. -/
theorem exists_mirrorCurve (hP : 0 < P) (hQ : 0 < Q) (hq : (l : ℂ) ^ 2 * q = 1) (hq1 : q ≠ 1)
    (hD : ((P : ℂ) * (q - 1) - Q * (q + 1)) ^ 2 - 4 * q * (Q : ℂ) ^ 2 ≠ 0)
    (hdet : (Q : ℤ) * δ - P * γ = 1) :
    ∃ R : Finset ℂ, R.card = 2 ∧
      (∀ U, U ∈ R ↔ U ≠ 0 ∧ 1 + U ≠ 0 ∧ 1 + q * U ≠ 0 ∧ logDeriv (mirrorX P Q q) U = 0) ∧
      (∃ σ : ℂ → ℂ → ℂ, ∀ a ∈ R, IsDeckInvolution (logDeriv (mirrorX P Q q)) a (σ a)) ∧
      (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
      ∀ σ : ℂ → ℂ → ℂ, (∀ a ∈ R, IsDeckInvolution (logDeriv (mirrorX P Q q)) a (σ a)) →
        ∃ ω, IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R σ ω := by
  have hq0 : q ≠ 0 := right_ne_zero_of_mul_eq_one hq
  have hk : -q ≠ 0 := neg_ne_zero.2 hq0
  have hl : (l : ℂ) ^ 2 ≠ 1 := fun e => hq1 (by simpa [e] using hq)
  have hcd : (Q : ℤ) * δ + (P : ℤ) * -γ = 1 := by linear_combination hdet
  have hD' : ((P : ℂ) * (1 - (l : ℂ) ^ 2) - Q * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (Q : ℂ) ^ 2 ≠ 0 := fun e => hD <| by
    linear_combination q ^ 2 * e +
      (((P + Q : ℂ)) * (2 * ((P : ℂ) - Q) * q - (P + Q) * ((l : ℂ) ^ 2 * q + 1)) +
        4 * q * (Q : ℂ) ^ 2) * hq
  obtain ⟨R, hcard, hmem, hder⟩ := exists_ramificationPoints hQ hP hl hD'
  obtain ⟨σ, hσ⟩ := exists_spectralDeckInvolution hmem hder
  obtain ⟨ω, hω⟩ := exists_isGenusZeroInvariants hmem hQ hP hl hcd hσ
  have h := hω.rescale hk one_ne_zero 0
  simp only [one_zpow, mul_one, one_mul, zero_mul, add_zero] at h
  rw [← logDeriv_mirrorX_eq hq, ← mirrorDy_eq hq] at h
  obtain ⟨⟨hR', hy', hi⟩, hσ', -⟩ := id h
  set e := (Equiv.divRight₀ (-q) hk).toEmbedding
  have hmap : ∀ a, a ∈ R.map e ↔ -q * a ∈ R := fun a => by
    rw [Finset.mem_map_equiv, Equiv.divRight₀_symm_apply, mul_comm]
  refine ⟨R.map e, by rw [Finset.card_map, hcard], fun a => ?_, ⟨_, hσ'⟩, ?_, fun σ' hσ'' =>
    ⟨_, isGenusZeroInvariants_pointInvariant (fun a ha => ((hR' a).1 ha).1)
      (fun a ha => (hy' a ha).1) hσ'' hR' (fun a ha => (hy' a ha).2) hi⟩⟩
  · have e1 : -q * a = 1 ↔ 1 + q * a = 0 :=
      ⟨fun e => by linear_combination -e, fun e => by linear_combination -e⟩
    have e2 : (l : ℂ) ^ 2 * (-q * a) = 1 ↔ 1 + a = 0 :=
      ⟨fun e => by linear_combination -e - a * hq, fun e => by linear_combination -e - a * hq⟩
    rw [hmap, hmem, logDeriv_mirrorX_eq hq]
    simp only [ne_eq, e1, e2, mul_eq_zero, hk, false_or]
    tauto
  · obtain ⟨S, -, hSa, hS0, hS1, hSX⟩ := exists_isLocalCoordinate (P := Q) (Q := P) (l := l) hQ
    obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq
      ((-1 : ℂ) ^ (P + Q) * ((l : ℂ) ^ (P + Q))⁻¹) hQ
    have hκ0 : κ ≠ 0 := fun e => mirrorScale_ne_zero P Q l (by rw [← hκ, e, zero_pow hQ.ne'])
    have hlim : Tendsto (fun η => κ * η) (𝓝 0) (𝓝 (0 : ℂ)) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
    refine ⟨fun η => S (κ * η) / -q, hQ, AnalyticAt.div_const (AnalyticAt.fun_comp
      (by rwa [id_eq, mul_zero]) (analyticAt_const.fun_mul analyticAt_id)), by simp [hS0], ?_, ?_⟩
    · rw [deriv_div_const, deriv_comp_mul_left κ S, mul_zero, smul_eq_mul]
      exact div_ne_zero (mul_ne_zero hκ0 hS1) hk
    · filter_upwards [hlim.eventually hSX] with η hη
      refine mul_left_cancel₀ (mirrorScale_ne_zero P Q l) ?_
      rw [← spectralX_neg_mul hq, mul_div_cancel₀ _ hk, hη, mul_pow, hκ]

/-- **Invariants of the mirror curve** give those of the torus knot, in a setting of its
recursion. -/
theorem exists_recursionSetting (hP : 0 < P) (hQ : 0 < Q) (hq : (l : ℂ) ^ 2 * q = 1)
    (hq1 : q ≠ 1) (hdet : (Q : ℤ) * δ - P * γ = 1) {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (hω : IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R σ ω) :
    ∃ (R' : Finset ℂ) (σ' : ℂ → ℂ → ℂ),
      RecursionSetting Q P l (-γ) δ R' σ' (expansionCoeff ((P : ℂ) / Q) l ((l : ℂ) ^ 2))
        (insertionCoeff ((P : ℂ) / Q) l ((l : ℂ) ^ 2)) ∧
      IsGenusZeroInvariants (spectralDx Q P l) (spectralDy (-γ) δ l) R' σ'
        (fun g m p => (-q)⁻¹ ^ m * ω g m fun i => (-q)⁻¹ * p i) := by
  classical
  have hk : -q ≠ 0 := neg_ne_zero.2 (right_ne_zero_of_mul_eq_one hq)
  have hl : (l : ℂ) ^ 2 ≠ 1 := fun e => hq1 (by simpa [e] using hq)
  have h := hω.rescale (inv_ne_zero hk) one_ne_zero 0
  simp only [one_zpow, mul_one, one_mul, zero_mul, add_zero, logDeriv_mirrorX_eq hq, mirrorDy_eq hq,
    mul_inv_cancel_left₀ hk, inv_mul_cancel_left₀ hk] at h
  obtain ⟨⟨hR, -⟩, hσ, -⟩ := id h
  set R' := R.map (Equiv.divRight₀ (-q)⁻¹ (inv_ne_zero hk)).toEmbedding
  have hf : (P : ℂ) / Q ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 hP.ne') (Nat.cast_ne_zero.2 hQ.ne')
  refine ⟨R', _, ⟨hQ, hP, by linear_combination hdet, hl, fun s => ?_,
    fun a ha => (hσ a ha).2.2.2.2.2.2, hσ, isExpansion (isInsertionBase hf) hf l _⟩, h⟩
  have hmem : ∀ t, t ∈ R'.filter (fun t => t ≠ 0 ∧ t ≠ 1 ∧ (l : ℂ) ^ 2 * t ≠ 1) ↔
      t ≠ 0 ∧ t ≠ 1 ∧ (l : ℂ) ^ 2 * t ≠ 1 ∧ spectralDx Q P l t = 0 := fun t => by
    rw [Finset.mem_filter, hR]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, h.1.2⟩, fun h =>
      ⟨⟨analyticAt_spectralDx h.1 h.2.1 h.2.2.1, h.2.2.2⟩, h.1, h.2.1, h.2.2.1⟩⟩
  rw [← hmem, mem_iff_analyticAt_spectralDx hmem hQ hP hl, hR]

/-- A coordinate `η` gives one of the torus knot, `ξ = η / κ` with
`κ^Q = (-1)^(P+Q) λ^((P+Q)/2)`. -/
theorem IsMirrorCoordinate.exists_isLocalCoordinate {ρ : ℂ → ℂ}
    (hρ : IsMirrorCoordinate P Q q ρ) (hq : (l : ℂ) ^ 2 * q = 1) :
    ∃ κ : ℂ, κ ≠ 0 ∧ κ ^ Q = (-1 : ℂ) ^ (P + Q) * (l : ℂ) ^ (P + Q) ∧
      IsLocalCoordinate Q P l fun ξ => -q * ρ (κ * ξ) := by
  obtain ⟨hQ, hρa, hρ0, hρ1, hρX⟩ := hρ
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((-1 : ℂ) ^ (P + Q) * (l : ℂ) ^ (P + Q)) hQ
  have hne : (-1 : ℂ) ^ (P + Q) * (l : ℂ) ^ (P + Q) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (pow_ne_zero _ l.ne_zero)
  have hκ0 : κ ≠ 0 := fun e => hne (by rw [← hκ, e, zero_pow hQ.ne'])
  have hk : -q ≠ 0 := neg_ne_zero.2 (right_ne_zero_of_mul_eq_one hq)
  have hlim : Tendsto (fun η => κ * η) (𝓝 0) (𝓝 (0 : ℂ)) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
  refine ⟨κ, hκ0, hκ, hQ, analyticAt_const.fun_mul (AnalyticAt.fun_comp (by rwa [mul_zero])
    (analyticAt_const.fun_mul analyticAt_id)), by simp [hρ0], ?_, ?_⟩
  · rw [deriv_const_mul_field, deriv_comp_mul_left κ ρ, mul_zero, smul_eq_mul]
    exact mul_ne_zero hk (mul_ne_zero hκ0 hρ1)
  · filter_upwards [hlim.eventually hρX] with ξ hξ
    rw [spectralX_neg_mul hq, hξ, mul_pow, hκ]
    field_simp
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

end GromovWitten.TorusKnotBrane
