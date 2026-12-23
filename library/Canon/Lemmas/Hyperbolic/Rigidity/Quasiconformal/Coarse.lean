/-
Quasiconformal homeomorphisms of hyperbolic space are quasi-isometries.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.Quasiconformal.LocalBound
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryMap
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace

/-!
# Quasiconformal homeomorphisms are coarsely bi-Lipschitz

A homeomorphism of hyperbolic space of dimension at least two whose images of small spheres have
bounded eccentricity moves points at bounded distance to points at bounded distance, and so does
its inverse. Subdividing geodesics, the homeomorphism is coarsely bi-Lipschitz, with constants
that depend only on the dimension and the bound.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_isCoarseBilipschitz_of_distortion`
* `Hyperbolic.HalfSpaceModel.exists_isCoarseBilipschitz_of_dilatation`
-/

open Real Filter Quasiconformal
open scoped Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- Subdividing a geodesic: a bound on small distances gives an affine bound on all distances. -/
theorem dist_map_le_of_forall_small {φ : HalfSpaceModel n → HalfSpaceModel n} {C : ℝ}
    (h : ∀ p q, dist p q ≤ 1 / 20 → dist (φ p) (φ q) ≤ C) (p q : HalfSpaceModel n) :
    dist (φ p) (φ q) ≤ (20 * dist p q + 1) * C := by
  have hm : HyperboloidCoord.IsModel (coord (n := n)) := ⟨cosh_dist_coord, coord_surjective⟩
  obtain ⟨γ, hγ, hγ0, hγd⟩ := hm.exists_isometry_geodesic p q
  set d := dist p q
  have hd : 0 ≤ d := dist_nonneg
  set k := ⌊20 * d⌋₊ + 1 with hk
  have hk0 : (0 : ℝ) < k := by rw [hk]; positivity
  have hC : 0 ≤ C := dist_nonneg.trans (h p p (by simp))
  set x : ℕ → HalfSpaceModel n := fun i => γ (i * (d / k))
  have hstep : ∀ i, dist (φ (x i)) (φ (x (i + 1))) ≤ C := fun i => by
    refine h _ _ ?_
    rw [hγ.dist_eq, Real.dist_eq,
      show (i : ℝ) * (d / k) - ((i + 1 : ℕ) : ℝ) * (d / k) = -(d / k) by push_cast; ring, abs_neg,
      abs_of_nonneg (by positivity), div_le_iff₀ hk0]
    have := Nat.lt_floor_add_one (20 * d)
    rw [hk]; push_cast; linarith
  have hsum := dist_le_range_sum_dist (fun i => φ (x i)) k
  have h0 : x 0 = p := by simp [x, hγ0]
  have hK : x k = q := by
    simp only [x]
    rw [mul_div_cancel₀ _ hk0.ne', hγd]
  simp only [h0, hK] at hsum
  calc dist (φ p) (φ q) ≤ ∑ i ∈ Finset.range k, dist (φ (x i)) (φ (x (i + 1))) := hsum
    _ ≤ ∑ _i ∈ Finset.range k, C := Finset.sum_le_sum fun i _ => hstep i
    _ = k * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (20 * d + 1) * C := by
        gcongr
        rw [hk]
        push_cast
        linarith [Nat.floor_le (show 0 ≤ 20 * d by positivity)]

/-- A homeomorphism of hyperbolic space with bounded eccentricity in coordinates is coarsely
bi-Lipschitz, with constants depending on the dimension and the bound alone. -/
theorem exists_isCoarseBilipschitz_of_distortion (hn : 1 ≤ n) (M : ℝ) :
    ∃ L C : ℝ, ∀ φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n,
      (∀ x : HalfSpaceModel n, DistortionAt (euclidMap φ) M x.1) → IsCoarseBilipschitz L C φ := by
  obtain ⟨M', hM'⟩ := exists_distortionAt_symm hn M
  obtain ⟨C₁, hC₁⟩ := exists_dist_le_of_distortion hn M
  obtain ⟨C₂, hC₂⟩ := exists_dist_le_of_distortion hn M'
  set A := max (max C₁ C₂) 1
  have hA : 1 ≤ A := le_max_right _ _
  refine ⟨20 * A, A, fun φ hφ => ⟨by linarith, by linarith, fun p q => ?_, fun p q => ?_⟩⟩
  · refine (dist_map_le_of_forall_small (C := A)
      (fun a b hab => (hC₁ φ hφ a b hab).trans ((le_max_left _ _).trans (le_max_left _ _)))
      p q).trans_eq ?_
    ring
  · have h := dist_map_le_of_forall_small (C := A)
      (fun a b hab => (hC₂ φ.symm (hM' φ hφ) a b hab).trans
        ((le_max_right _ _).trans (le_max_left _ _))) (φ p) (φ q)
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at h
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [dist_nonneg (x := φ p) (y := φ q)]

/-- A homeomorphism of hyperbolic space whose linear dilatation for the hyperbolic distance is
bounded is coarsely bi-Lipschitz, with constants depending on the dimension and the bound
alone. -/
theorem exists_isCoarseBilipschitz_of_dilatation (hn : 1 ≤ n) (M : ℝ) :
    ∃ L C : ℝ, ∀ φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n,
      (∀ x, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y z, dist y x = s → dist z x = s →
        dist (φ y) (φ x) ≤ M * dist (φ z) (φ x)) → IsCoarseBilipschitz L C φ := by
  obtain ⟨L, C, h⟩ := exists_isCoarseBilipschitz_of_distortion hn (4 * max M 0)
  exact ⟨L, C, fun φ hφ => h φ (exists_distortionAt_euclidMap φ hφ)⟩

end Hyperbolic.HalfSpaceModel

end
