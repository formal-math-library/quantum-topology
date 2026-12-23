/-
A chord between two closed sets that meets them only at its ends, and transversely.
-/
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A chord between two closed sets

Two closed sets of a Euclidean space are touched from outside by one round ball.  The
chord between two such points lies in the open ball except for its ends, and it is not tangent to
the sets if they are zero sets of independent functions.

## Main results

* `HandleCalculus.Gompf.exists_touching_ball`: the ball.
* `HandleCalculus.Gompf.apply_sub_ne_zero_of_ball`: the chord is not tangent to the sets.
-/

open Set Metric Function
open scoped RealInnerProductSpace

namespace HandleCalculus.Gompf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two nonempty closed sets are touched from outside by one round ball. -/
theorem exists_touching_ball [FiniteDimensional ℝ E] {S T : Set E} (hS : IsClosed S)
    (hT : IsClosed T) (hSn : S.Nonempty) (hTn : T.Nonempty) :
    ∃ (z a b : E) (r : ℝ), a ∈ S ∧ b ∈ T ∧ dist a z = r ∧ dist b z = r ∧
      ∀ x ∈ ball z r, x ∉ S ∧ x ∉ T := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨a₁, ha₁⟩ := hSn
  obtain ⟨b₁, hb₁⟩ := hTn
  have hc : Continuous fun z => infDist z S - infDist z T :=
    (continuous_infDist_pt S).sub (continuous_infDist_pt T)
  obtain ⟨z, hz⟩ : (0 : ℝ) ∈ range fun z => infDist z S - infDist z T := by
    refine mem_range_of_exists_le_of_exists_ge hc ⟨a₁, ?_⟩ ⟨b₁, ?_⟩
    · simp [infDist_zero_of_mem ha₁, infDist_nonneg]
    · simp [infDist_zero_of_mem hb₁, infDist_nonneg]
  obtain ⟨a, ha, haz⟩ := hS.exists_infDist_eq_dist ⟨a₁, ha₁⟩ z
  obtain ⟨b, hb, hbz⟩ := hT.exists_infDist_eq_dist ⟨b₁, hb₁⟩ z
  refine ⟨z, a, b, infDist z S, ha, hb, by rw [dist_comm, haz], ?_, fun x hx => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · rw [dist_comm, ← hbz]
    exact (sub_eq_zero.1 hz).symm
  · exact absurd (infDist_le_dist_of_mem h) (not_le.2 (by rwa [dist_comm]))
  · exact absurd (infDist_le_dist_of_mem h) (not_le.2 (by
      rw [← sub_eq_zero.1 hz]
      rwa [dist_comm]))

/-- A chord of a round ball that touches the zero set of `f` from outside at a regular point is not
tangent to the zero set there. -/
theorem apply_sub_ne_zero_of_ball [CompleteSpace E] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {f : E → G} {f' : E →L[ℝ] G} {z a b : E} {r : ℝ}
    (hf : HasStrictFDerivAt f f' a) (hs : Surjective f') (hfa : f a = 0) (ha : dist a z = r)
    (hb : dist b z = r) (hab : a ≠ b) (hz : ∀ x ∈ ball z r, f x ≠ 0) : f' (b - a) ≠ 0 := by
  intro h0
  have hφ : HasStrictFDerivAt (fun x : E => ‖x - z‖ ^ 2) (2 • innerSL ℝ (a - z)) a := by
    simpa using (hasStrictFDerivAt_norm_sq (a - z)).comp a ((hasStrictFDerivAt_id a).sub_const z)
  have hext : IsLocalExtrOn (fun x : E => ‖x - z‖ ^ 2) {x | f x = f a} a := by
    refine Or.inl (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
    have h1 : r ≤ dist x z := by
      by_contra h
      exact hz x (mem_ball.2 (not_le.1 h)) (by rw [show f x = f a from hx, hfa])
    rw [← ha, dist_eq_norm, dist_eq_norm] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨Λ, Λ₀, hΛ, hall⟩ := hext.exists_linear_map_of_hasStrictFDerivAt hf hφ
  have hin : ⟪a - z, b - a⟫ ≠ 0 := by
    have h1 : ‖b - z‖ ^ 2 = ‖a - z‖ ^ 2 + 2 * ⟪a - z, b - a⟫ + ‖b - a‖ ^ 2 := by
      rw [← norm_add_sq_real]
      congr 2
      abel
    rw [← dist_eq_norm b z, ← dist_eq_norm a z, ha, hb] at h1
    have h2 : 0 < ‖b - a‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
      positivity
    intro h3
    rw [h3] at h1
    linarith
  have h1 := hall (b - a)
  rw [h0, map_zero, zero_add, smul_eq_mul] at h1
  have h2 : Λ₀ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul] at h
      exact absurd h (mul_ne_zero (by norm_num) hin)
  refine hΛ (Prod.ext (LinearMap.ext fun y => ?_) h2)
  obtain ⟨x, rfl⟩ := hs y
  simpa [h2] using hall x

end HandleCalculus.Gompf
