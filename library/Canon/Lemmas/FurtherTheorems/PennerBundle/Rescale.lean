/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.HorocycleScaling
import Canon.Teichmuller.LambdaLength
import Mathlib.Algebra.Order.Positive.Field

/-!
# The fibre action in lambda lengths

The positive functions on the punctures act on decorated Teichmüller space by changing the
horocycles: `f` divides the length of the horocycle at the puncture `q` by `f q ^ 2`.  The lambda
length of an arc with ends `q₀` and `q₁` is then multiplied by `f q₀ * f q₁`.

## Main results

* `FurtherTheorems.PennerBundle.rescale f x`: the decorated point with the changed horocycles.
* `FurtherTheorems.PennerBundle.lambdaLength_rescale`: its lambda lengths.
* `FurtherTheorems.PennerBundle.map_rescale`: a homeomorphism carries the action along.
-/

open Topology Filter Teichmuller

namespace FurtherTheorems.PennerBundle

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The decorated point with the metric of `x` whose horocycle at the puncture `q` has the length
of that of `x` divided by `f q ^ 2`. -/
noncomputable def rescale (f : Puncture ι → {r : ℝ // 0 < r}) (x : DecoratedSpace ι) :
    DecoratedSpace ι :=
  ⟨x.forget, fun q => x.horocycleLength q / f q ^ 2⟩

/-- **The fibre action in lambda lengths**: an arc with ends `q₀` and `q₁` has its lambda length
multiplied by `f q₀ * f q₁`. -/
theorem lambdaLength_rescale (hS : Surface.IsPuncturedSurface ι g n)
    (f : Puncture ι → {r : ℝ // 0 < r}) {x : DecoratedSpace ι} {a : C(ℝ, S)} (ha : IsEmbedding a)
    {q₀ q₁ : Puncture ι} (h₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 q₀.1))
    (h₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 q₁.1)) {δ : ℝ}
    (hδ : x.HasSignedLength (Set.range a) δ) :
    (rescale f x).lambdaLength (Set.range a) = f q₀ * f q₁ * x.lambdaLength (Set.range a) := by
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨b, p₀, p₁, hb, hba, hp₀, hp₁, hchange⟩ := hδ.exists_change
  have hf : (f p₀ : ℝ) * f p₁ = f q₀ * f q₁ := by
    rcases DecoratedSpace.eq_or_swap_of_ends ha hb hba h₀ h₁ hp₀ hp₁ with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [Subtype.ext h, Subtype.ext h']
    · rw [Subtype.ext h, Subtype.ext h', mul_comm]
  have hlog : ∀ q, Real.log ((rescale f x).horocycleLength q : ℝ) =
      Real.log (x.horocycleLength q : ℝ) - 2 * Real.log (f q : ℝ) := fun q => by
    have : ((rescale f x).horocycleLength q : ℝ) = x.horocycleLength q / (f q : ℝ) ^ 2 := by
      simp [rescale, div_eq_mul_inv]
    rw [this, Real.log_div (x.horocycleLength q).2.ne' (pow_pos (f q).2 2).ne', Real.log_pow]
    norm_num
  have h := hchange (rescale f x) rfl
  rw [hlog, hlog] at h
  rw [DecoratedSpace.lambdaLength, DecoratedSpace.lambdaLength, h.signedLength_eq hS,
    hδ.signedLength_eq hS, ← hf]
  have : ∀ u v a b : ℝ, (δ + u + v - (u - 2 * a) - (v - 2 * b)) / 2 = a + b + δ / 2 :=
    fun u v a b => by ring
  rw [this, Real.exp_add, Real.exp_add, Real.exp_log (f p₀).2, Real.exp_log (f p₁).2]
  ring

/-- A homeomorphism carries the fibre action along, with the functions of the punctures. -/
theorem map_rescale (m : S ≃ₜ S) (f : Puncture ι → {r : ℝ // 0 < r}) (x : DecoratedSpace ι) :
    DecoratedSpace.map m (rescale f x) =
      rescale (fun q => f (DecoratedSpace.punctureMap ι m.symm q)) (DecoratedSpace.map m x) :=
  rfl

end FurtherTheorems.PennerBundle
