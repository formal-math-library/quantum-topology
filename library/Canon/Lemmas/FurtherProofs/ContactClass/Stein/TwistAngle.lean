/-
A smooth angle for a twist.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth angle for a twist

The argument is not a smooth function at the origin.  If a twist is added to it on one side of the
origin, it has a smooth extension.

## Main results

* `FurtherProofs.ContactClass.exists_twistAngle`
-/

open scoped Manifold ContDiff Topology
open Set Complex

namespace FurtherProofs.ContactClass

/-- If a twist by a full turn is added to the argument on the right half plane, there is a smooth
function that agrees with it up to periods. -/
theorem exists_twistAngle {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℂ → ℝ, ContDiff ℝ ∞ Λ ∧
    (∀ ζ, ζ.re ≤ -ε → ∃ k : ℤ, Λ ζ = ζ.arg + k * (2 * Real.pi)) ∧
    ∀ ζ, ε ≤ ζ.re ∨ 1 / 2 ≤ |ζ.im| →
      Λ ζ = ζ.arg + 2 * Real.pi * Real.smoothTransition (1 / 2 - ζ.im) := by
  set β : ℂ → ℝ := fun ζ => ζ.arg + 2 * Real.pi * Real.smoothTransition (1 / 2 - ζ.im) with hβ
  let t : ℂ → Set ℝ := fun ζ => {y | (ζ.re ≤ -ε → y = Real.pi + (-ζ).arg) ∧
    (ε ≤ ζ.re ∨ 1 / 2 ≤ |ζ.im| → y = β ζ)}
  have hb : ∀ ζ : ℂ, 1 / 2 ≤ |ζ.im| → Real.pi + (-ζ).arg = β ζ := by
    intro ζ h
    rcases le_abs.1 h with h | h
    · rw [arg_neg_eq_arg_sub_pi_of_im_pos (by linarith), hβ]
      simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [arg_neg_eq_arg_add_pi_of_im_neg (by linarith), hβ]
      simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ 1 / 2 - ζ.im by linarith)]
      ring
  have hconv : ∀ ζ, Convex ℝ (t ζ) := by
    rintro ζ y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b - - hab
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hy h, hz h, ← add_smul, hab, one_smul]
    · rw [hy' h, hz' h, ← add_smul, hab, one_smul]
  have hloc : ∀ ζ : ℂ, ∃ U ∈ 𝓝 ζ, ∃ g : ℂ → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g U ∧
      ∀ y ∈ U, g y ∈ t y := by
    intro ζ
    rcases lt_or_ge ζ.re 0 with h | h
    · refine ⟨{z | z.re < 0}, (isOpen_lt continuous_re continuous_const).mem_nhds h,
        fun z => Real.pi + (-z).arg, fun z hz => ?_, fun z hz => ⟨fun _ => rfl, ?_⟩⟩
      · have hz' : -z ∈ slitPlane := Or.inl (by simpa using hz)
        exact (contDiffAt_const.add
          ((Manifold.contDiffAt_arg hz').comp z contDiffAt_id.neg)).contMDiffAt.contMDiffWithinAt
      · rintro (h' | h')
        · exact absurd (hε.trans_le h') (not_lt_of_ge (le_of_lt hz))
        · exact hb z h'
    · by_cases h0 : ζ = 0
      · refine ⟨{z | |z.re| < ε ∧ |z.im| < 1 / 2},
          ((isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
            (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)).mem_nhds
              (by simp [h0, hε]), fun _ => 0, contMDiffOn_const, fun z hz => ⟨fun h' => ?_, ?_⟩⟩
        · exact absurd hz.1 (not_lt_of_ge (by linarith [neg_le_abs z.re]))
        · rintro (h' | h')
          · exact absurd hz.1 (not_lt_of_ge (h'.trans (le_abs_self _)))
          · exact absurd hz.2 (not_lt_of_ge h')
      · have hs : ζ ∈ slitPlane := by
          rcases h.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr fun h' => h0 (Complex.ext h.symm h')
        refine ⟨slitPlane ∩ {z | -ε < z.re}, (isOpen_slitPlane.inter
          (isOpen_lt continuous_const continuous_re)).mem_nhds ⟨hs, by
            show -ε < ζ.re
            linarith⟩, β, fun z hz => ?_,
          fun z hz => ⟨fun h' => absurd hz.2 (not_lt_of_ge h'), fun _ => rfl⟩⟩
        exact ((Manifold.contDiffAt_arg hz.1).add (contDiffAt_const.mul
          ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z
            (contDiffAt_const.sub imCLM.contDiff.contDiffAt)))).contMDiffAt.contMDiffWithinAt
  obtain ⟨Λ, hΛ⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ) hconv hloc
  refine ⟨Λ, Λ.contMDiff.contDiff, fun ζ hζ => ?_, fun ζ => (hΛ ζ).2⟩
  rw [(hΛ ζ).1 hζ]
  rcases lt_trichotomy ζ.im 0 with h | h | h
  · exact ⟨1, by rw [arg_neg_eq_arg_add_pi_of_im_neg h]; push_cast; ring⟩
  · refine ⟨0, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, ζ = x := ⟨ζ.re, Complex.ext rfl h⟩
    have hx : x < 0 := by
      have : x ≤ -ε := hζ
      linarith
    rw [arg_ofReal_of_neg hx, ← ofReal_neg, arg_ofReal_of_nonneg (by linarith)]
    simp
  · exact ⟨0, by rw [arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring⟩

end FurtherProofs.ContactClass
