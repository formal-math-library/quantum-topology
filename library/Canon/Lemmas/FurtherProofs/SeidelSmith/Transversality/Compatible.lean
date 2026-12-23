/-
Complex structures compatible with a form, and their conjugates by exponentials.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Complex structures compatible with a form

Let `β` be a non-degenerate skew form on a real vector space.  A complex structure `j` is compatible
with `β` when it preserves `β` and `β v (j v)` is positive.  Endomorphisms `S` that are
antisymmetric for `β` have exponentials that preserve `β`, so the conjugates of `j` by them are
compatible; their velocities are the commutators `[S, j]`, and at a vector that is not zero these
take every value.

## Main definitions and results

* `SeidelSmith.IsCompatible β j`: compatible complex structures, with the limits of positive ones,
  which are positive when `β` is non-degenerate.
* `SeidelSmith.IsCompatible.exp_conj`: their conjugates by exponentials.
* `SeidelSmith.hasDerivAt_exp_conj`: the velocity of the conjugates.
* `SeidelSmith.exists_commutator_eq`: the values of commutators.
-/

open NormedSpace (exp)

noncomputable section

namespace SeidelSmith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {β : V →L[ℝ] V →L[ℝ] ℝ}

section Exponential

variable [CompleteSpace V] (S : V →L[ℝ] V)

/-- The exponential of a conjugate is the conjugate of the exponential. -/
theorem exp_units_conj (u : (V →L[ℝ] V)ˣ) : exp (u * S * ↑u⁻¹) = u * exp S * ↑u⁻¹ := by
  let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_units_conj u S

/-- The exponentials of opposite endomorphisms are inverse to each other. -/
theorem exp_neg_apply_exp (v : V) : exp (-S) (exp S v) = v := by
  let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  have h : exp (-S) * exp S = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl S).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  exact DFunLike.congr_fun h v

/-- The velocity of the conjugates by the exponentials of `r S` is the commutator. -/
theorem hasDerivAt_exp_conj (j : V →L[ℝ] V) :
    HasDerivAt (fun r : ℝ => (exp (r • S)).comp (j.comp (exp (-(r • S))))) (S.comp j - j.comp S)
      0 := by
  have h1 := hasDerivAt_exp_smul_const' S (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const' (-S) (0 : ℝ)
  simp only [smul_neg] at h2
  refine (h1.clm_comp ((hasDerivAt_const (0 : ℝ) j).clm_comp h2)).congr_deriv ?_
  ext v
  simp [sub_eq_add_neg]

variable {S}

/-- The exponential of an endomorphism that is antisymmetric for a form preserves the form. -/
theorem form_exp (hS : ∀ v w, β (S v) w = -β v (S w)) (v w : V) :
    β (exp S v) (exp S w) = β v w := by
  have hd : ∀ (u : V) (r : ℝ), HasDerivAt (fun r : ℝ => exp (r • S) u) (S (exp (r • S) u)) r :=
    fun u r => ((hasDerivAt_exp_smul_const' S r).clm_apply (hasDerivAt_const r u)).congr_deriv
      (by simp)
  have h : ∀ r : ℝ, HasDerivAt (fun r : ℝ => β (exp (r • S) v) (exp (r • S) w)) 0 r := fun r =>
    ((β.hasFDerivAt.comp_hasDerivAt r (hd v r)).clm_apply (hd w r)).congr_deriv (by simp [hS])
  have := is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) 1 0
  simpa using this

end Exponential

/-- The complex structure `j` preserves the form `β`, and `β v (j v)` is not negative. -/
structure IsCompatible (β : V →L[ℝ] V →L[ℝ] ℝ) (j : V →L[ℝ] V) : Prop where
  sq : ∀ v, j (j v) = -v
  form_map : ∀ v w, β (j v) (j w) = β v w
  nonneg : ∀ v, 0 ≤ β v (j v)

variable {j : V →L[ℝ] V}

/-- For a non-degenerate form a compatible complex structure is positive. -/
theorem IsCompatible.pos (h : IsCompatible β j) (hskew : ∀ v w, β v w = -β w v)
    (hnd : ∀ v, (∀ w, β v w = 0) → v = 0) {v : V} (hv : v ≠ 0) : 0 < β v (j v) := by
  refine lt_of_le_of_ne (h.nonneg v) fun h0 => hv (hnd v fun w => ?_)
  have hsymm : ∀ v w, β v (j w) = β w (j v) := fun v w => by
    rw [← h.form_map v (j w), h.sq, map_neg, hskew, neg_neg]
  suffices h' : ∀ w, β v (j w) = 0 by simpa [h.sq] using h' (-j w)
  intro w
  by_contra hne
  set b := β v (j w)
  set c := β w (j w)
  have hc : 0 ≤ c := h.nonneg w
  have h' := h.nonneg (w - ((c + 1) / (2 * b)) • v)
  have he : β (w - ((c + 1) / (2 * b)) • v) (j (w - ((c + 1) / (2 * b)) • v)) =
      c - 2 * ((c + 1) / (2 * b)) * b := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ← h0, hsymm w v]
    ring
  rw [he, mul_assoc, div_mul_eq_mul_div, mul_comm 2 b] at h'
  field_simp at h'
  linarith

/-- The conjugates of a compatible complex structure by the exponentials of antisymmetric
endomorphisms are compatible. -/
theorem IsCompatible.exp_conj [CompleteSpace V] (h : IsCompatible β j) {S : V →L[ℝ] V}
    (hS : ∀ v w, β (S v) w = -β v (S w)) :
    IsCompatible β ((exp S).comp (j.comp (exp (-S)))) := by
  have hS' : ∀ v w, β ((-S) v) w = -β v ((-S) w) := fun v w => by simp [hS]
  have he : ∀ v, exp S (exp (-S) v) = v := fun v => by simpa using exp_neg_apply_exp (-S) v
  refine ⟨fun v => ?_, fun v w => ?_, fun v => ?_⟩ <;> simp only [ContinuousLinearMap.comp_apply]
  · rw [exp_neg_apply_exp, h.sq, map_neg, he]
  · rw [form_exp hS, h.form_map, form_exp hS']
  · have h' := h.nonneg (exp (-S) v)
    rwa [← form_exp hS, he] at h'

/-- At a vector with `0 < β v (j v)` the commutators of `j` with the antisymmetric endomorphisms
`β a · b + β b · a` take every value. -/
theorem exists_commutator_eq (hskew : ∀ v w, β v w = -β w v) {v : V} (hv : 0 < β v (j v)) (w : V) :
    ∃ a b : V, (β a (j v) • b + β b (j v) • a) - j (β a v • b + β b v • a) = w := by
  have hself : ∀ v, β v v = 0 := fun v => by linarith [hskew v v]
  set m := β v (j v) with hm
  set p := β w (j v) with hp
  set q := β w v with hq
  refine ⟨v, m⁻¹ • w - (p / (2 * m ^ 2)) • v + (q / (2 * m ^ 2)) • j v, ?_⟩
  have h1 : β (j v) v = -m := by rw [hskew]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hself, h1,
    ← hm, ← hp, ← hq, zero_smul, zero_add]
  have h2 : m ≠ 0 := hv.ne'
  match_scalars <;> field_simp <;> ring

end SeidelSmith
