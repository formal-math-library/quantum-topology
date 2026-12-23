/-
The coefficients of a compatible identification of residual fields on one component.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamTensor

/-!
# The rows of an identification

A compatible identification of the residual fields of a glued manifold with fields of the pieces
does not mix the components.  Its coefficients on one component keep the degree, are dual and are
closed for the differential of the seam.

## Main definitions

* `FurtherTheorems.BVBFVGluing.identificationRow`: the coefficients.

## Main results

* `FurtherTheorems.BVBFVGluing.identificationMatrix_eq_row`: the components do not mix.
* `FurtherTheorems.BVBFVGluing.sum_identificationRow_mul`: the rows are dual.
* `FurtherTheorems.BVBFVGluing.sum_identificationRow_chiDifferential`: they are closed.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂) (c : ResidualBases gf)
  (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)

/-- The coefficients of an identification on one component. -/
def identificationRow (k : Bool) (t : c.gaugeData.Res)
    (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) : ℝ :=
  identificationMatrix c₁ c₂ c Unit Φ (k, (), t) (k, (), r)

/-- **The components do not mix.** -/
theorem identificationMatrix_eq_row (ι : Type) :
    identificationMatrix c₁ c₂ c ι Φ = componentMatrix ι (identificationRow c₁ c₂ c Φ) := by
  funext x y
  obtain ⟨k, i, p, a⟩ := x
  obtain ⟨k', i', ⟨p', a'⟩ | ⟨p', a'⟩⟩ := y <;> cases k <;> cases k' <;>
    by_cases hi : i = i' <;> by_cases hp : p' = p <;>
      simp [identificationMatrix, componentMatrix, identificationRow, hi, hp]

/-- The coefficients keep the degree. -/
theorem identificationRow_eq_zero {k : Bool} {t : c.gaugeData.Res}
    {r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res} (h : joinedDegree c₁ c₂ r ≠ c.gaugeData.deg t) :
    identificationRow c₁ c₂ c Φ k t r = 0 := by
  obtain ⟨p, a⟩ := t
  obtain ⟨p', a'⟩ | ⟨p', a'⟩ := r <;> cases k <;>
    exact dif_neg fun e => h (congrArg (fun q : Fin (n + 2) => (q : ℕ)) e.2)

variable {c₁ c₂ c Φ} {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- **The rows are dual.** -/
theorem sum_identificationRow_mul (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (t t' : c.gaugeData.Res) :
    ∑ r, identificationRow c₁ c₂ c Φ true t r * identificationRow c₁ c₂ c Φ false t' r =
      if t = t' then 1 else 0 := by
  have h := GluedState.coordinatePairing_identificationMatrix (c₁ := c₁) (c₂ := c₂) (c := c)
    (ι := Unit) G hb₁ hb₂ hb hΦ (true, (), t') (true, (), t)
  rw [identificationMatrix_eq_row, componentMatrix_eq, componentMatrix_eq,
    show Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg = joinedDegree c₁ c₂ from rfl,
    coordinatePairing_componentVector, sum_pairingSign_mul fun r hr =>
      identificationRow_eq_zero c₁ c₂ c Φ hr] at h
  simp only [Bool.not_true, ne_eq, Bool.true_eq_false, not_false_eq_true, and_self, if_true,
    Prod.mk.injEq, true_and] at h
  refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one
    (pairingSign_mul_self n (c.gaugeData.deg t))) (h.trans ?_)
  by_cases ht : t = t'
  · subst ht
    rw [if_pos rfl, if_pos rfl, mul_one]
    rfl
  · rw [if_neg ht, if_neg ht, mul_zero]

/-- **The rows are closed for the differential of the seam.** -/
theorem sum_identificationRow_chiDifferential (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (t : c.gaugeData.Res) (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    ∑ s, identificationRow c₁ c₂ c Φ true t s * chiDifferential G c₁ c₂ s r = 0 ∧
      ∑ s, chiDifferential G c₁ c₂ r s * identificationRow c₁ c₂ c Φ false t s = 0 := by
  have h₁ := (sum_seamMatrix_identificationMatrix (c₁ := c₁) (c₂ := c₂) (c := c) (ι := Unit) G hb₁
    hb₂ hΦ (true, (), t) (false, (), r)).2
  have h₂ := (sum_seamMatrix_identificationMatrix (c₁ := c₁) (c₂ := c₂) (c := c) (ι := Unit) G hb₁
    hb₂ hΦ (false, (), t) (true, (), r)).1
  rw [identificationMatrix_eq_row, componentMatrix_eq, sum_componentVector_mul] at h₁ h₂
  simp only [seamMatrix_false_true, if_true] at h₁ h₂
  have hs : ∀ p, actionSign n p ≠ 0 := fun p => left_ne_zero_of_mul_eq_one (actionSign_mul_self n p)
  constructor
  · refine (mul_eq_zero.1 (Eq.trans ?_ h₁)).resolve_left (hs (c.gaugeData.deg t))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : joinedDegree c₁ c₂ s = c.gaugeData.deg t
    · rw [h]; ring
    · rw [identificationRow_eq_zero c₁ c₂ c Φ h]; ring
  · refine (mul_eq_zero.1 (Eq.trans ?_ h₂)).resolve_left (hs (joinedDegree c₁ c₂ r))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

end FurtherTheorems.BVBFVGluing
