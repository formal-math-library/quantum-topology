/-
Invariant functions that separate tuples of quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopVariation

/-!
# Invariant functions that separate tuples of quaternions

Conjugation by a unit quaternion keeps the real parts of the components of a tuple.  So a smooth
function of these real parts is invariant, and such functions tell tuples apart.

## Main result

* `FurtherProofs.InstantonKnot.exists_invariant_separating`
-/

open scoped ContDiff Quaternion Topology
open Filter

namespace FurtherProofs.InstantonKnot

/-- A function of finitely many quaternions, invariant under conjugation, that is zero near `a` and
one near each `b k` whose component `k` has another real part than that of `a`. -/
theorem exists_invariant_separating {ι : Type*} [Fintype ι] (a : ι → ℍ[ℝ]) (b : ι → ι → ℍ[ℝ])
    (hab : ∀ k, (b k k).re ≠ (a k).re) :
    ∃ h : (ι → ℍ[ℝ]) → ℝ, ContDiff ℝ ∞ h ∧
      (∀ (q : ℍ[ℝ]) (v : ι → ℍ[ℝ]), ‖q‖ = 1 → h (fun j => q * v j * star q) = h v) ∧
      (∀ᶠ v in 𝓝 a, h v = 0) ∧ ∀ k, ∀ᶠ v in 𝓝 (b k), h v = 1 := by
  have hd : ∀ k, 0 < dist (b k k).re (a k).re := fun k => dist_pos.2 (hab k)
  let β : ∀ k, ContDiffBump (a k).re := fun k => ⟨dist (b k k).re (a k).re / 3,
    dist (b k k).re (a k).re / 2, by linarith [hd k], by linarith [hd k]⟩
  have hre : ∀ k, Continuous fun v : ι → ℍ[ℝ] => (v k).re := fun k =>
    Quaternion.continuous_re.comp (continuous_apply k)
  refine ⟨fun v => 1 - ∏ k, β k (v k).re, contDiff_const.sub (contDiff_prod fun k _ =>
    (β k).contDiff.comp ?_), fun q v hq => ?_, ?_, fun k => ?_⟩
  · have h : ContDiff ℝ ∞ fun v : ι → ℍ[ℝ] => inner ℝ (v k) 1 :=
      (contDiff_apply ℝ ℍ[ℝ] k).inner ℝ contDiff_const
    simpa [Quaternion.inner_def] using h
  · simp only [re_conj_unit hq]
  · have h : ∀ᶠ v in 𝓝 a, ∀ k, β k (v k).re = 1 := eventually_all.2 fun k =>
      ((hre k).tendsto a).eventually (β k).eventuallyEq_one
    filter_upwards [h] with v hv
    simp [hv]
  · have h : ∀ᶠ v in 𝓝 (b k), (β k).rOut < dist (v k).re (a k).re :=
      continuousAt_const.eventually_lt ((hre k).dist continuous_const).continuousAt
        (half_lt_self (hd k))
    filter_upwards [h] with v hv
    rw [Finset.prod_eq_zero (Finset.mem_univ k) ((β k).zero_of_le_dist hv.le), sub_zero]

end FurtherProofs.InstantonKnot
