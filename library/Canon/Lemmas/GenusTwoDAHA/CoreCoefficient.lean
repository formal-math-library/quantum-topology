/-
The coefficient of the third core forced by the commutation of two meridians.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The coefficient of the third core

Two operators `a`, `a'` commute, act by given values on a vector and on one core, satisfy the cubic
relation with the cores they cross, and send two cores to a multiple of them plus a multiple of
the third.  Then the two multiples of the third core are equal, and their square is given.

## Main results

* `GenusTwoDAHA.coreCoefficient_eq`, `GenusTwoDAHA.coreCoefficient_sq`
-/

namespace GenusTwoDAHA

/-- The data of two meridians and three cores `p`, `m`, `q` at a vector: `a` misses `p` and `a'`
misses `q`. -/
structure CorePair (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The first meridian. -/
  a : Module.End K V
  /-- The second meridian. -/
  a' : Module.End K V
  /-- The core that the first meridian misses. -/
  p : Module.End K V
  /-- The core that both cross. -/
  m : Module.End K V
  /-- The core that the second meridian misses. -/
  q : Module.End K V
  /-- The vector. -/
  v : V
  /-- The value at the vector. -/
  l₀ : K
  /-- The value on a core. -/
  l₁ : K
  /-- The sum of the deformation parameter and its inverse. -/
  σ : K
  /-- The square of their difference. -/
  δ : K
  /-- The coefficient for the first meridian. -/
  κ : K
  /-- The coefficient for the second meridian. -/
  κ' : K
  invariant : σ * l₀ * l₁ - l₀ ^ 2 - l₁ ^ 2 = δ
  comm_a : ∀ w, a (a' w) = a' (a w)
  comm_pm : ∀ w, p (m w) = m (p w)
  comm_pq : ∀ w, p (q w) = q (p w)
  comm_mq : ∀ w, m (q w) = q (m w)
  comm_ap : ∀ w, a (p w) = p (a w)
  comm_aq : ∀ w, a' (q w) = q (a' w)
  serre_aq : ∀ w, a (q (q w)) = σ • q (a (q w)) - q (q (a w)) - δ • a w
  serre_am : ∀ w, a (m (m w)) = σ • m (a (m w)) - m (m (a w)) - δ • a w
  serre_ap : ∀ w, a' (p (p w)) = σ • p (a' (p w)) - p (p (a' w)) - δ • a' w
  serre_am' : ∀ w, a' (m (m w)) = σ • m (a' (m w)) - m (m (a' w)) - δ • a' w
  value : a v = l₀ • v
  value' : a' v = l₀ • v
  value_q : a (q v) = l₁ • q v
  value_m : a (m v) = l₁ • m v
  value_p : a' (p v) = l₁ • p v
  value_m' : a' (m v) = l₁ • m v
  two_cores : a (m (q v)) = (σ * l₁ - l₀) • m (q v) + κ • p v
  two_cores' : a' (p (m v)) = (σ * l₁ - l₀) • p (m v) + κ' • q v

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (D : CorePair K V)

namespace CorePair

/-- A meridian on the square of a core. -/
private theorem apply_qq : D.a (D.q (D.q D.v)) =
    (D.σ * D.l₁ - D.l₀) • D.q (D.q D.v) - (D.δ * D.l₀) • D.v := by
  rw [D.serre_aq, D.value_q, D.value]
  simp only [map_smul]
  module

/-- The second meridian sends the square of a core at the vector to a combination of it and the
vector. -/
private theorem apply_pp : D.a' (D.p (D.p D.v)) =
    (D.σ * D.l₁ - D.l₀) • D.p (D.p D.v) - (D.δ * D.l₀) • D.v := by
  rw [D.serre_ap, D.value_p, D.value']
  simp only [map_smul]
  module

/-- **The two coefficients are equal.** -/
theorem coreCoefficient_eq (hδ : D.δ ≠ 0) (h₀ : D.l₀ ≠ 0) (hv : D.v ≠ 0) : D.κ = D.κ' := by
  have hX : D.a (D.p (D.m (D.q D.v))) =
      (D.σ * D.l₁ - D.l₀) • D.p (D.m (D.q D.v)) + D.κ • D.p (D.p D.v) := by
    rw [D.comm_ap, D.two_cores]
    simp only [map_add, map_smul]
  have hX' : D.a' (D.p (D.m (D.q D.v))) =
      (D.σ * D.l₁ - D.l₀) • D.p (D.m (D.q D.v)) + D.κ' • D.q (D.q D.v) := by
    rw [D.comm_mq, D.comm_pq, D.comm_aq, D.two_cores']
    simp only [map_add, map_smul]
  have h := D.comm_a (D.p (D.m (D.q D.v)))
  simp only [hX, hX', map_add, map_smul, apply_qq, apply_pp] at h
  have h0 : ((D.κ - D.κ') * (D.δ * D.l₀)) • D.v = 0 := by
    linear_combination (norm := module) h
  exact sub_eq_zero.1 ((mul_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hv)).resolve_right
    (mul_ne_zero hδ h₀))

/-- **The square of the coefficient.** -/
theorem coreCoefficient_sq (hκ : D.κ = D.κ') :
    ((D.δ ^ 2 - D.κ ^ 2) * D.σ) • (D.δ • D.p D.v + D.p (D.q (D.q D.v))) = 0 := by
  set l₂ := D.σ * D.l₁ - D.l₀ with hl₂
  set l₃ := D.σ * l₂ - D.l₁ with hl₃
  set l₄ := D.σ * l₃ - l₂ with hl₄
  -- the meridians on the products
  have hmqq : D.a (D.m (D.q (D.q D.v))) = l₃ • D.m (D.q (D.q D.v)) -
      (D.δ * D.l₁) • D.m D.v + (D.σ * D.κ) • D.p (D.q D.v) := by
    rw [D.comm_mq, D.comm_mq, D.serre_aq, ← D.comm_mq, D.two_cores, D.value_m]
    simp only [map_add, map_smul, hl₃, hl₂, D.comm_pq, D.comm_mq]
    module
  have hmmqq : D.a (D.m (D.m (D.q (D.q D.v)))) = (D.δ ^ 2 * D.l₀) • D.v -
      (D.δ * l₂) • D.q (D.q D.v) - (D.δ * l₂) • D.m (D.m D.v) +
      l₄ • D.m (D.m (D.q (D.q D.v))) + (D.σ ^ 2 * D.κ) • D.p (D.m (D.q D.v)) := by
    rw [D.serre_am, hmqq, apply_qq]
    simp only [map_add, map_sub, map_smul, hl₄, hl₃, hl₂, D.comm_pm]
    module
  have hpmm : D.a' (D.p (D.m (D.m D.v))) = l₃ • D.p (D.m (D.m D.v)) -
      (D.δ * D.l₁) • D.p D.v + (D.σ * D.κ) • D.m (D.q D.v) := by
    rw [D.comm_pm, D.comm_pm, D.serre_am', ← D.comm_pm, D.two_cores', D.value_p, hκ]
    simp only [map_add, map_smul, hl₃, hl₂, D.comm_pm]
    module
  have hppm : D.a' (D.p (D.p (D.m D.v))) = l₃ • D.p (D.p (D.m D.v)) -
      (D.δ * D.l₁) • D.m D.v + (D.σ * D.κ) • D.p (D.q D.v) := by
    rw [D.serre_ap, D.two_cores', D.value_m', hκ]
    simp only [map_add, map_smul, hl₃, hl₂]
    module
  have hX : D.a (D.p (D.m (D.m (D.q (D.q D.v))))) = (D.δ ^ 2 * D.l₀) • D.p D.v -
      (D.δ * l₂) • D.p (D.q (D.q D.v)) - (D.δ * l₂) • D.p (D.m (D.m D.v)) +
      l₄ • D.p (D.m (D.m (D.q (D.q D.v)))) + (D.σ ^ 2 * D.κ) • D.p (D.p (D.m (D.q D.v))) := by
    rw [D.comm_ap, hmmqq]
    simp only [map_add, map_sub, map_smul]
  have hX' : D.a' (D.p (D.m (D.m (D.q (D.q D.v))))) = l₃ • D.p (D.m (D.m (D.q (D.q D.v)))) -
      (D.δ * D.l₁) • D.p (D.q (D.q D.v)) + (D.σ * D.κ) • D.m (D.q (D.q (D.q D.v))) := by
    simp only [D.comm_mq, D.comm_pq, D.comm_aq, hpmm]
    simp only [map_add, map_sub, map_smul]
  have hpqq : D.a' (D.p (D.q (D.q D.v))) = D.l₁ • D.p (D.q (D.q D.v)) := by
    simp only [D.comm_pq, D.comm_aq, D.value_p, map_smul]
  have hppmq : D.a' (D.p (D.p (D.m (D.q D.v)))) = l₃ • D.p (D.p (D.m (D.q D.v))) -
      (D.δ * D.l₁) • D.m (D.q D.v) + (D.σ * D.κ) • D.p (D.q (D.q D.v)) := by
    simp only [D.comm_mq, D.comm_pq, D.comm_aq, hppm]
    simp only [map_add, map_sub, map_smul]
  have hpqq' : D.a (D.p (D.q (D.q D.v))) =
      l₂ • D.p (D.q (D.q D.v)) - (D.δ * D.l₀) • D.p D.v := by
    rw [D.comm_ap, apply_qq]
    simp only [map_sub, map_smul, hl₂]
  have hmqqq : D.a (D.m (D.q (D.q (D.q D.v)))) = l₄ • D.m (D.q (D.q (D.q D.v))) -
      (D.δ * (l₂ + D.σ * D.l₁)) • D.m (D.q D.v) - (D.δ * D.κ) • D.p D.v +
      ((D.σ ^ 2 - 1) * D.κ) • D.p (D.q (D.q D.v)) := by
    conv_lhs => rw [D.comm_mq, D.comm_mq, D.serre_aq, ← D.comm_mq (D.q D.v)]
    rw [hmqq, D.two_cores]
    simp only [map_add, map_sub, map_smul, hl₄, hl₃, hl₂, D.comm_pq, D.comm_mq]
    module
  have h := D.comm_a (D.p (D.m (D.m (D.q (D.q D.v)))))
  rw [hX', hX] at h
  simp only [map_add, map_sub, map_smul, hX, hX', hpqq, hpqq', hppmq, hpmm, hmqqq, D.value_p] at h
  rw [hl₄, hl₃, hl₂, ← D.invariant] at h
  rw [← D.invariant]
  linear_combination (norm := module) h

end CorePair

end GenusTwoDAHA
