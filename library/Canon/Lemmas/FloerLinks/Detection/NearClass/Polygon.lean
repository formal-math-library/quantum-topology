/-
Lemmas only: rates and changes of parameter for closed polygons.
-/
import Canon.Lemmas.FloerLinks.Detection.NearClass.Reparam

/-!
# Rates and parameters of closed polygons

A polygon advances in a direction at the rate of its edges, and strictly growing values at the
vertices, one turn apart after one turn, extend to a change of parameter.

## Main results

* `Knot.monoRate_polyPath`: a polygon advances at the rate of its edges.
* `Knot.exists_polygonParam`: the change of parameter through given values at the vertices.
-/

open scoped Manifold ContDiff InnerProductSpace

open Set

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- A polygon advances in a direction on an interval at the rate of the edges that meet it. -/
theorem monoRate_polyPath {N : ℕ} (hN : 0 < N) (v : ℤ → F) {w : F} {m lo hi : ℝ}
    (h : ∀ k : ℤ, 2 * Real.pi * k / N < hi → lo < 2 * Real.pi * (k + 1) / N →
      m * (2 * Real.pi / N) ≤ ⟪v (k + 1) - v k, w⟫_ℝ) :
    MonoRate (polyPath N v) w m lo hi := by
  have hγ : (0 : ℝ) < 2 * Real.pi / N := div_pos Real.two_pi_pos (by exact_mod_cast hN)
  have hc : Continuous (polyPath N v) := (isPLPath_polyPath hN v).continuous hγ
  refine monoRate_of_local hc fun x hx hx' => ?_
  obtain ⟨k, hk, hk'⟩ := exists_vertex_le_lt hN x
  refine ⟨2 * Real.pi * (k + 1) / N - x, sub_pos.2 hk', fun y hxy hy => ?_⟩
  have hy' : y ≤ 2 * Real.pi * (k + 1) / N := by linarith
  rw [polyPath_of_mem_Icc hN v k hk hk'.le, polyPath_of_mem_Icc hN v k (hk.trans hxy) hy']
  have e : v k + ((y - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v (k + 1) - v k) -
      (v k + ((x - 2 * Real.pi * k / N) / (2 * Real.pi / N)) • (v (k + 1) - v k)) =
      ((y - x) / (2 * Real.pi / N)) • (v (k + 1) - v k) := by
    module
  rw [e, real_inner_smul_left]
  calc m * (y - x) = (y - x) / (2 * Real.pi / N) * (m * (2 * Real.pi / N)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h k (hk.trans_lt hx') (lt_of_le_of_lt hx hk'))
        (div_nonneg (sub_nonneg.2 hxy) hγ.le)

/-- Strictly growing values at the vertices of a closed polygon, growing by `2π` over one turn,
extend to a change of parameter with rates between two positive numbers. -/
theorem exists_polygonParam {N : ℕ} (hN : 0 < N) {θ : ℤ → ℝ}
    (hθ : ∀ k, θ (k + N) = θ k + 2 * Real.pi) (hlt : ∀ k, θ k < θ (k + 1)) :
    ∃ φ : ℝ → ℝ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ x y, x ≤ y → c * (y - x) ≤ φ y - φ x) ∧ (∀ x y, x ≤ y → φ y - φ x ≤ C * (y - x)) ∧
      (∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi) ∧
      ∀ k : ℤ, φ (2 * Real.pi * k / N) = θ k := by
  set γ : ℝ := 2 * Real.pi / N with hγdef
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hγ : 0 < γ := div_pos Real.two_pi_pos hN'
  set u : ℤ → ℝ := fun k => θ k - 2 * Real.pi * k / N with hu
  have huper : ∀ k, u (k + N) = u k := fun k => by
    simp only [hu, hθ]
    push_cast
    field_simp
    ring
  have hdper : Function.Periodic (fun k => θ (k + 1) - θ k) (N : ℤ) := fun k => by
    show θ (k + N + 1) - θ (k + N) = θ (k + 1) - θ k
    rw [show k + (N : ℤ) + 1 = k + 1 + N by ring, hθ, hθ]
    ring
  have hfin : (Set.range fun k => θ (k + 1) - θ k).Finite := by
    refine ((Set.finite_Ico (0 : ℤ) N).image fun k => θ (k + 1) - θ k).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k % N, ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
      by simpa [Int.emod_def, mul_comm] using hdper.sub_zsmul_eq (x := k) (k / (N : ℤ))⟩
  obtain ⟨d, hd⟩ := hfin.bddBelow
  obtain ⟨D, hD⟩ := hfin.bddAbove
  obtain ⟨k₀, hk₀mem, hk₀⟩ := hfin.toFinset.exists_min_image id
    ⟨_, hfin.mem_toFinset.2 ⟨0, rfl⟩⟩
  set c : ℝ := k₀ / γ with hcdef
  have hk₀pos : 0 < k₀ := by
    obtain ⟨k, hk⟩ := hfin.mem_toFinset.1 hk₀mem
    rw [← hk]
    exact sub_pos.2 (hlt k)
  refine ⟨fun t => t + polyPath N u t, c, D / γ + 1, div_pos hk₀pos hγ, ?_, fun x y hxy => ?_,
    fun x y hxy => ?_, fun x => ?_, fun k => ?_⟩
  · have := (hD ⟨0, rfl⟩ : θ (0 + 1) - θ 0 ≤ D)
    have := hlt 0
    have : 0 < D := by linarith
    positivity
  · have h := monoRate_polyPath hN u (w := 1) (m := c - 1) (lo := x) (hi := y) (fun k _ _ => by
      have h1 : k₀ ≤ θ (k + 1) - θ k := hk₀ _ (hfin.mem_toFinset.2 ⟨k, rfl⟩)
      simp only [RCLike.inner_apply, conj_trivial, one_mul, hu]
      have e : c * γ = k₀ := div_mul_cancel₀ _ hγ.ne'
      push_cast
      rw [← hγdef]
      have e2 : 2 * Real.pi * ((k : ℝ) + 1) / N - 2 * Real.pi * k / N = γ := by
        rw [hγdef]
        ring
      linarith [show (c - 1) * γ = c * γ - γ by ring]) x y le_rfl hxy le_rfl
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at h
    linarith
  · have h := monoRate_polyPath hN u (w := -1) (m := -(D / γ)) (lo := x) (hi := y)
      (fun k _ _ => by
      have h1 : θ (k + 1) - θ k ≤ D := hD ⟨k, rfl⟩
      simp only [RCLike.inner_apply, conj_trivial, neg_mul, one_mul, hu]
      have e : D / γ * γ = D := div_mul_cancel₀ _ hγ.ne'
      push_cast
      rw [← hγdef]
      have e2 : 2 * Real.pi * ((k : ℝ) + 1) / N - 2 * Real.pi * k / N = γ := by
        rw [hγdef]
        ring
      linarith) x y le_rfl hxy le_rfl
    simp only [RCLike.inner_apply, conj_trivial, neg_mul, one_mul] at h
    linarith
  · show x + 2 * Real.pi + polyPath N u (x + 2 * Real.pi) = x + polyPath N u x + 2 * Real.pi
    rw [periodic_polyPath u huper x]
    ring
  · simp only [polyPath_vertex hN, hu]
    ring

end Knot
