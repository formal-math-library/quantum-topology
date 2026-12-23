/-
The timelike forms of the proofs and the official timelike vectors.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SheetLift

/-!
# Timelike forms and timelike vectors

A Hermitian `2 × 2` matrix with diagonal entries `a` and `d` and corner entry `b` has the four
coordinates `(a, d, re b, im b)`. In the coordinates
`((a + d) / 2, (a - d) / 2, re b, im b)` its determinant is the form of Minkowski space `ℝ^{1,3}`.
The set `Canon.UpperHalfSpace3.timelike` of the positive definite matrices is one of the two
components of the official set `Minkowski.timelike 4`, and the official set is the union of it and
its negative.

## Main results

* `Published2.Links.Timelike.mem_timelike_iff`: the timelike forms of the proofs are the official
  timelike vectors with positive time coordinate.
* `Published2.Links.Timelike.minkowski_mem_timelike_iff`: a vector is timelike in the official sense
  exactly when it or its negative is a timelike form.
* `Published2.Links.Timelike.image_timelike`: the timelike forms are the component of the official
  timelike vectors that contains the first unit vector.
-/

noncomputable section

open Set

namespace Published2.Links.Timelike

/-- The coordinates of Minkowski space `ℝ^{1,3}` on the Hermitian `2 × 2` matrices: half the trace,
half the difference of the diagonal entries, and the real and the imaginary part of the corner
entry. -/
def minkowski : (Fin 4 → ℝ) ≃ₗ[ℝ] Minkowski.Space 4 where
  toFun x := ![(x 0 + x 1) / 2, (x 0 - x 1) / 2, x 2, x 3]
  invFun v := ![v 0 + v 1, v 0 - v 1, v 2, v 3]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    funext i
    fin_cases i <;> simp <;> ring
  right_inv v := by
    funext i
    fin_cases i <;> simp

/-- The Minkowski form of `ℝ^{1,3}` in coordinates. -/
theorem form_eq (v : Minkowski.Space 4) :
    Minkowski.form 4 v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 := by
  rw [Minkowski.form, LinearMap.BilinMap.toQuadraticMap_apply, Minkowski.pairing,
    Matrix.toLinearMap₂'_apply']
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  ring

/-- The Minkowski form is the determinant of a Hermitian matrix. -/
theorem form_minkowski (x : Fin 4 → ℝ) :
    Minkowski.form 4 (minkowski x) = x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2 := by
  rw [form_eq]
  simp [minkowski]
  ring

/-- **Timelike forms are the timelike vectors of the future**: a form is timelike in the sense of
the proofs exactly when its vector of Minkowski space is timelike and has positive time
coordinate. -/
theorem mem_timelike_iff (x : Fin 4 → ℝ) :
    x ∈ Canon.UpperHalfSpace3.timelike ↔
      minkowski x ∈ Minkowski.timelike 4 ∧ 0 < minkowski x 0 := by
  have h0 : minkowski x 0 = (x 0 + x 1) / 2 := rfl
  rw [Minkowski.timelike, mem_ofPred_eq, form_minkowski, h0]
  constructor
  · rintro ⟨h1, h2⟩
    have : 0 < x 0 := pos_of_mul_pos_left
      (lt_of_le_of_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) h2) h1.le
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    by_contra h
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 1)]

/-- A vector of Minkowski space is timelike in the official sense exactly when its form or the
negative of its form is timelike in the sense of the proofs. -/
theorem minkowski_mem_timelike_iff (x : Fin 4 → ℝ) :
    minkowski x ∈ Minkowski.timelike 4 ↔
      x ∈ Canon.UpperHalfSpace3.timelike ∨ -x ∈ Canon.UpperHalfSpace3.timelike := by
  rw [mem_timelike_iff, mem_timelike_iff, map_neg, Minkowski.timelike, mem_ofPred_eq, mem_ofPred_eq,
    QuadraticMap.map_neg, ← and_or_left, Pi.neg_apply, neg_pos]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  refine (lt_or_gt_of_ne fun h0 => ?_).symm
  rw [form_eq, h0] at h
  nlinarith [sq_nonneg (minkowski x 1), sq_nonneg (minkowski x 2), sq_nonneg (minkowski x 3)]

/-- **The timelike forms are a time orientation**: they are the connected component, among the
official timelike vectors, of the first unit vector. -/
theorem image_timelike :
    minkowski '' Canon.UpperHalfSpace3.timelike =
      connectedComponentIn (Minkowski.timelike 4) (Pi.single 0 1) := by
  have he : (Pi.single 0 1 : Minkowski.Space 4) = minkowski ![1, 1, 0, 0] := by
    funext i
    fin_cases i <;> simp [minkowski]
  have hmem : (![1, 1, 0, 0] : Fin 4 → ℝ) ∈ Canon.UpperHalfSpace3.timelike := by
    simp [Canon.UpperHalfSpace3.timelike]
  refine Subset.antisymm ?_ fun v hv => ?_
  · refine IsPreconnected.subset_connectedComponentIn ?_ (he ▸ mem_image_of_mem _ hmem) ?_
    · exact (Canon.UpperHalfSpace3.convex_timelike.linear_image minkowski.toLinearMap).isPreconnected
    · rintro _ ⟨x, hx, rfl⟩
      exact ((mem_timelike_iff x).1 hx).1
  · have hne : ∀ w ∈ Minkowski.timelike 4, w 0 ≠ 0 := fun w hw h0 => by
      rw [Minkowski.timelike, mem_ofPred_eq, form_eq, h0] at hw
      nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    have hone : (Pi.single 0 1 : Minkowski.Space 4) ∈ Minkowski.timelike 4 :=
      he ▸ ((mem_timelike_iff _).1 hmem).1
    obtain ⟨x, rfl⟩ := minkowski.surjective v
    refine ⟨x, (mem_timelike_iff x).2 ⟨connectedComponentIn_subset _ _ hv, ?_⟩, rfl⟩
    by_contra h
    obtain ⟨w, hw, hw0⟩ := (isPreconnected_connectedComponentIn.image (fun w => w 0)
      (continuous_apply 0).continuousOn).Icc_subset ⟨_, hv, rfl⟩
        ⟨_, mem_connectedComponentIn hone, rfl⟩ ⟨not_lt.1 h, by simp⟩
    exact hne w (connectedComponentIn_subset _ _ hw) hw0

end Published2.Links.Timelike

end
