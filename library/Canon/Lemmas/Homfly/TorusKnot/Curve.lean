/-
The ramification points and the coordinate of the spectral curve of a torus knot.
-/
import Canon.Homfly.TorusKnotCurve
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The spectral curve of a torus knot

With `λ = l²` one has `dx s · s (1 - s) (1 - λ s) = N s` for the quadratic
`N = P + (Q (1 - λ) - P (1 + λ)) s + P λ s²`.  For `λ ≠ 1` and a non-zero discriminant the roots
of `N` are two simple zeros of `dx` away from `0, 1, λ⁻¹`, and there `Q · dy` is the inverse of
the point, so not zero.

## Main results

* `Homfly.TorusKnot.exists_ramificationPoints`: the two ramification points.
* `Homfly.TorusKnot.mul_spectralDy_of_spectralDx_eq_zero`: `Q · dy` at a ramification point.
* `Homfly.TorusKnot.exists_spectralDeckInvolution`: the conjugations at them.
* `Homfly.TorusKnot.exists_isLocalCoordinate`: the coordinate `ξ` with `ξ ^ P = X`.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

variable {P Q : ℕ} {l : ℂˣ} {s : ℂ}

/-- The function `X` at natural exponents, written out. -/
theorem spectralX_natCast (P Q : ℕ) (l : ℂˣ) (s : ℂ) : spectralX P Q l s =
    (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * ((1 - (l : ℂ) ^ 2 * s) / (1 - s)) ^ Q := by
  rw [spectralX, zpow_natCast, zpow_natCast, conifoldV]

/-- Away from `0`, `1` and `λ⁻¹` the differential `dy` is `c / s + d (log V)'`. -/
theorem spectralDy_eq {c d : ℤ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    spectralDy c d l s =
      c / s + d * (-1 / (1 - s) + (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s)) := by
  have e1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e2 : (1 : ℂ) - (l : ℂ) ^ 2 * s ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  have hd : HasDerivAt (conifoldV l)
      ((-(l : ℂ) ^ 2 * (1 - s) - (1 - (l : ℂ) ^ 2 * s) * (-1)) / (1 - s) ^ 2) s := by
    unfold conifoldV
    simpa using (((hasDerivAt_id s).const_mul ((l : ℂ) ^ 2)).const_sub 1).fun_div
      ((hasDerivAt_id s).const_sub 1) e1
  have hV : conifoldV l s ≠ 0 := div_ne_zero e2 e1
  simp only [spectralDy, inv_zpow']
  rw [logDeriv_mul (f := fun t => t ^ c) (g := fun t => conifoldV l t ^ (-d)) s
    (zpow_ne_zero _ h0) (zpow_ne_zero _ hV) (differentiableAt_zpow.2 (Or.inl h0))
    (hd.differentiableAt.zpow (Or.inl hV)), logDeriv_zpow, logDeriv_fun_zpow hd.differentiableAt,
    logDeriv_apply (conifoldV l), hd.deriv, conifoldV]
  have e3 : 1 - s * (l : ℂ) ^ 2 ≠ 0 := by rwa [mul_comm]
  push_cast
  field_simp
  ring

/-- The differential `dx` is that of the exponents `P` and `-Q` of `dy`. -/
theorem spectralDx_eq_spectralDy (P Q : ℤ) (l : ℂˣ) : spectralDx P Q l = spectralDy P (-Q) l := by
  have h : spectralX P Q l = fun t => (l : ℂ) ^ (P - Q) * (t ^ P * (conifoldV l t)⁻¹ ^ (-Q)) :=
    funext fun t => by rw [spectralX, inv_zpow', neg_neg, mul_assoc]
  funext s
  rw [spectralDx, h, logDeriv_const_mul s _ (zpow_ne_zero _ l.ne_zero), spectralDy]

/-- Away from `0`, `1` and `λ⁻¹` the differential `dx` is
`P / s + Q / (1 - s) - Q λ / (1 - λ s)`. -/
theorem spectralDx_eq (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    spectralDx P Q l s =
      P / s + Q / (1 - s) - Q * (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s) := by
  rw [spectralDx_eq_spectralDy, spectralDy_eq h0 h1 h2]
  push_cast
  ring

/-- The numerator of `dx`. -/
theorem spectralDx_eq_div (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    spectralDx P Q l s =
      ((P : ℂ) * (l : ℂ) ^ 2 * (s * s) +
          ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) * s + P) /
        (s * (1 - s) * (1 - (l : ℂ) ^ 2 * s)) := by
  have e1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e2 : (1 : ℂ) - (l : ℂ) ^ 2 * s ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  rw [spectralDx_eq h0 h1 h2, div_add_div _ _ h0 e1, div_sub_div _ _ (mul_ne_zero h0 e1) e2]
  congr 1
  ring

/-- Away from `0`, `1` and `λ⁻¹` the differential `dx` is analytic. -/
theorem analyticAt_spectralDx (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    AnalyticAt ℂ (spectralDx P Q l) s := by
  have h : spectralDx P Q l =ᶠ[𝓝 s] fun t =>
      P / t + Q / (1 - t) - Q * (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * t) := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1,
      (continuousAt_const.mul continuousAt_id).eventually_ne h2] with t t0 t1 t2
    exact spectralDx_eq t0 t1 t2
  refine AnalyticAt.congr ?_ h.symm
  fun_prop (disch := simp [sub_ne_zero, Ne.symm h1, Ne.symm h2])

/-- Away from `0`, `1` and `λ⁻¹` the differential `dy` is analytic. -/
theorem analyticAt_spectralDy {c d : ℤ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    AnalyticAt ℂ (spectralDy c d l) s := by
  have h : spectralDy c d l =ᶠ[𝓝 s] fun t =>
      c / t + d * (-1 / (1 - t) + (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * t)) := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1,
      (continuousAt_const.mul continuousAt_id).eventually_ne h2] with t t0 t1 t2
    exact spectralDy_eq t0 t1 t2
  refine AnalyticAt.congr ?_ h.symm
  fun_prop (disch := simp [sub_ne_zero, Ne.symm h1, Ne.symm h2])

/-- **The ramification points**: for `λ ≠ 1` and a non-zero discriminant `dx` has exactly two
zeros away from `0`, `1` and `λ⁻¹`, both simple. -/
theorem exists_ramificationPoints (hP : 0 < P) (hQ : 0 < Q) (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) :
    ∃ R : Finset ℂ, R.card = 2 ∧
      (∀ s, s ∈ R ↔ s ≠ 0 ∧ s ≠ 1 ∧ (l : ℂ) ^ 2 * s ≠ 1 ∧ spectralDx P Q l s = 0) ∧
      ∀ a ∈ R, deriv (spectralDx P Q l) a ≠ 0 := by
  set b : ℂ := (Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2) with hb
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
  have ha : (P : ℂ) * (l : ℂ) ^ 2 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 2 l.ne_zero)
  obtain ⟨δ, hδ⟩ := Complex.isSquare (discrim ((P : ℂ) * (l : ℂ) ^ 2) b P)
  have hδ0 : δ ≠ 0 := fun h => hD (by
    rw [h, mul_zero, discrim] at hδ
    linear_combination hδ)
  have hroot : ∀ s, (P : ℂ) * (l : ℂ) ^ 2 * (s * s) + b * s + P = 0 ↔
      s = (-b + δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2)) ∨
        s = (-b - δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2)) := quadratic_eq_zero_iff ha hδ
  have hout : ∀ s, (P : ℂ) * (l : ℂ) ^ 2 * (s * s) + b * s + P = 0 →
      s ≠ 0 ∧ s ≠ 1 ∧ (l : ℂ) ^ 2 * s ≠ 1 := by
    intro s hs
    refine ⟨fun h => hP0 (by simpa [h] using hs), fun h => ?_, fun h => ?_⟩
    · refine mul_ne_zero hQ0 (sub_ne_zero.2 (Ne.symm hl)) ?_
      rw [h, hb] at hs
      linear_combination hs
    · refine mul_ne_zero hQ0 (sub_ne_zero.2 (Ne.symm hl)) ?_
      rw [hb] at hs
      linear_combination (l : ℂ) ^ 2 * hs -
        ((P : ℂ) * ((l : ℂ) ^ 2 * s + 1) +
          ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2))) * h
  refine ⟨{(-b + δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2)), (-b - δ) / (2 * ((P : ℂ) * (l : ℂ) ^ 2))},
    Finset.card_pair fun h => hδ0 ?_, fun s => ⟨fun hs => ?_, fun hs => ?_⟩, fun a hmem => ?_⟩
  · field_simp at h
    linear_combination h / 2
  · rw [Finset.mem_insert, Finset.mem_singleton, ← hroot] at hs
    obtain ⟨e0, e1, e2⟩ := hout s hs
    exact ⟨e0, e1, e2, by rw [spectralDx_eq_div e0 e1 e2, ← hb, hs, zero_div]⟩
  · obtain ⟨e0, e1, e2, hs⟩ := hs
    rw [spectralDx_eq_div e0 e1 e2, ← hb, div_eq_zero_iff] at hs
    rw [Finset.mem_insert, Finset.mem_singleton, ← hroot]
    exact hs.resolve_right (by simp [sub_ne_zero, e0, Ne.symm e1, Ne.symm e2])
  · rw [Finset.mem_insert, Finset.mem_singleton, ← hroot] at hmem
    obtain ⟨e0, e1, e2⟩ := hout a hmem
    have hden : a * (1 - a) * (1 - (l : ℂ) ^ 2 * a) ≠ 0 := by
      simp [sub_ne_zero, e0, Ne.symm e1, Ne.symm e2]
    have hev : spectralDx P Q l =ᶠ[𝓝 a] fun s =>
        ((P : ℂ) * (l : ℂ) ^ 2 * (s * s) + b * s + P) / (s * (1 - s) * (1 - (l : ℂ) ^ 2 * s)) := by
      filter_upwards [(Continuous.continuousAt (by fun_prop) :
        ContinuousAt (fun s : ℂ => s * (1 - s) * (1 - (l : ℂ) ^ 2 * s)) a).eventually_ne hden]
        with s hs
      simp only [ne_eq, mul_eq_zero, not_or, sub_eq_zero] at hs
      exact spectralDx_eq_div hs.1.1 (Ne.symm hs.1.2) (Ne.symm hs.2)
    have hN : HasDerivAt (fun s => (P : ℂ) * (l : ℂ) ^ 2 * (s * s) + b * s + P)
        ((P : ℂ) * (l : ℂ) ^ 2 * (1 * a + a * 1) + b * 1) a :=
      ((((hasDerivAt_id a).mul (hasDerivAt_id a)).const_mul _).add
        ((hasDerivAt_id a).const_mul b)).add_const _
    have hdd : DifferentiableAt ℂ (fun s : ℂ => s * (1 - s) * (1 - (l : ℂ) ^ 2 * s)) a := by
      fun_prop
    rw [((hN.div hdd.hasDerivAt hden).congr_of_eventuallyEq hev).deriv, hmem, zero_mul, sub_zero]
    refine div_ne_zero (mul_ne_zero ?_ hden) (pow_ne_zero 2 hden)
    intro h
    apply hD
    linear_combination ((P : ℂ) * (l : ℂ) ^ 2 * (1 * a + a * 1) + b * 1) * h -
      4 * (P : ℂ) * (l : ℂ) ^ 2 * hmem

/-- At a zero of `dx` the differential `Q · dy` is the inverse of the point. -/
theorem mul_spectralDy_of_spectralDx_eq_zero {c d : ℤ} (hcd : (P : ℤ) * d + (Q : ℤ) * c = 1)
    (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : (l : ℂ) ^ 2 * s ≠ 1) (hs : spectralDx P Q l s = 0) :
    (Q : ℂ) * spectralDy c d l s = 1 / s := by
  have h : (P : ℂ) * d + (Q : ℂ) * c = 1 := by exact_mod_cast hcd
  rw [spectralDx_eq h0 h1 h2] at hs
  rw [spectralDy_eq h0 h1 h2]
  linear_combination -(d : ℂ) * hs + h / s

/-- The conjugations of the sheets at the ramification points exist. -/
theorem exists_spectralDeckInvolution {R : Finset ℂ}
    (hR : ∀ s, s ∈ R ↔ s ≠ 0 ∧ s ≠ 1 ∧ (l : ℂ) ^ 2 * s ≠ 1 ∧ spectralDx P Q l s = 0)
    (hR' : ∀ a ∈ R, deriv (spectralDx P Q l) a ≠ 0) :
    ∃ σ : ℂ → ℂ → ℂ, ∀ a ∈ R, IsDeckInvolution (spectralDx P Q l) a (σ a) := by
  classical
  have h : ∀ a : ℂ, ∃ σ, a ∈ R → IsDeckInvolution (spectralDx P Q l) a σ := fun a => by
    by_cases ha : a ∈ R
    · obtain ⟨h0, h1, h2, h3⟩ := (hR a).1 ha
      obtain ⟨σ, hσ⟩ := exists_isDeckInvolution (analyticAt_spectralDx h0 h1 h2) h3 (hR' a ha)
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose σ hσ using h
  exact ⟨σ, hσ⟩

/-- There is a coordinate `ξ` at `s = 0` with `ξ ^ P = X`. -/
theorem exists_isLocalCoordinate {Q : ℤ} (hP : 0 < P) : ∃ S, IsLocalCoordinate P Q l S := by
  have hV : AnalyticAt ℂ (conifoldV l) 0 := by unfold conifoldV; fun_prop (disch := simp)
  have hv : AnalyticAt ℂ (fun s => (l : ℂ) ^ ((P : ℤ) - Q) * conifoldV l s ^ Q) 0 :=
    analyticAt_const.fun_mul (hV.fun_zpow (by simp [conifoldV]))
  obtain ⟨r, hr, hr0, hrP⟩ := exists_analyticAt_root hv (by simp [conifoldV, zpow_ne_zero]) hP.ne'
  have hξ : HasDerivAt (fun s => s * r s) (1 * r 0 + 0 * deriv r 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).fun_mul hr.differentiableAt.hasDerivAt
  obtain ⟨S, hS, hS0, hS1, -, hSr⟩ := exists_localInverse (τ := fun s => s * r s)
    (analyticAt_id.mul hr) (by simpa [hξ.deriv] using hr0)
  simp only [zero_mul] at hS hS0 hS1 hSr
  refine ⟨S, hP, hS, hS0, by simpa [hS1, hξ.deriv] using hr0, ?_⟩
  filter_upwards [hSr] with z hz
  rw [spectralX, mul_comm ((l : ℂ) ^ ((P : ℤ) - Q)), mul_assoc, ← hrP (S z), zpow_natCast,
    ← mul_pow, hz]

end Homfly.TorusKnot
