/-
The spaces around the pushes of a singular string link.
-/
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Graph
import Canon.Lemmas.Tangle.Unfolding

/-!
# The spaces around the pushes of a singular string link

The push family of a singular string link moves each strand by at most a constant times the
largest coordinate of the parameter. So every compact set in the space around the singular string
link lies in the space around all small pushes.

## Main definitions and results

* `TangleB.SingularStringLink.orthant`: the point of the orthant of a vertex of the cube with all
  coordinates of absolute value `τ`.
* `TangleB.SingularStringLink.pushedSpace`: the space around a member of the push family.
* `TangleB.SingularStringLink.IsPushData.eventually_push_notMem`,
  `TangleB.SingularStringLink.IsPushData.eventually_subset_pushedSpace`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace TangleB

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ}

/-- The point with coordinates `± τ`, the signs given by a vertex of the cube. -/
def orthant (τ : ℝ) (ε : Fin k → Bool) : Fin k → ℝ :=
  fun j => if ε j then τ else -τ

/-- The coordinates of `orthant τ ε` have absolute value `|τ|`. -/
theorem abs_orthant (τ : ℝ) (ε : Fin k → Bool) (j : Fin k) : |orthant τ ε j| = |τ| := by
  unfold orthant
  split_ifs <;> simp

/-- The complement in the closed box of a member of the push family. -/
def pushedSpace (K : SingularStringLink p k) (c : ℝ) (φ : Fin k → ℝ → ℝ) (u : Fin k → ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  closedBox 1 K.height \ ⋃ i, K.push c φ u i '' Icc (0 : ℝ) 1

variable {K : SingularStringLink p k} {ρ c : ℝ} {φ : Fin k → ℝ → ℝ}

/-- At the parameter `0` the space is the space around the singular string link. -/
theorem pushedSpace_zero : K.pushedSpace c φ 0 = K.space := by
  have h : ∀ i, K.push c φ 0 i = K.strand i := fun i => funext (push_zero_param K c φ i)
  simp only [pushedSpace, space, graph, h]

/-- A pushed curve moves by at most a constant times the largest coordinate of the parameter. -/
theorem IsPushData.dist_push_le_mul (hD : K.IsPushData ρ c φ) {u : Fin k → ℝ} {τ : ℝ}
    (hu : ∀ j, |u j| ≤ τ) (i : Fin n) (t : ℝ) :
    dist (K.push c φ u i t) (K.strand i t) ≤ τ * (c * ∑ j, ‖K.normal j‖) := by
  rw [push, dist_eq_norm, add_sub_cancel_left, Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hu j)
  split_ifs
  · have h1 : |u j / (1 + u j ^ 2)| ≤ τ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u j ^ 2)]
      exact (div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg (u j)])).trans (hu j)
    have h2 := hD.abs_le j t
    have hc := hD.c_pos.le
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hD.c_pos]
    calc c * |u j / (1 + u j ^ 2)| * |φ j t| * ‖K.normal j‖
        ≤ c * τ * 1 * ‖K.normal j‖ := by gcongr
      _ = τ * (c * ‖K.normal j‖) := by ring
  · rw [norm_zero]
    exact mul_nonneg hτ (mul_nonneg hD.c_pos.le (norm_nonneg _))

/-- A compact set that misses some compact pieces of the strands misses the small pushes of
these pieces. -/
theorem IsPushData.eventually_push_notMem (hD : K.IsPushData ρ c φ) {C : Set (ℝ × ℝ × ℝ)}
    (hC : IsCompact C) {P : Fin n → Set ℝ} (hP : ∀ i, IsCompact (P i))
    (h : ∀ i, ∀ t ∈ P i, K.strand i t ∉ C) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ u : Fin k → ℝ, (∀ j, |u j| ≤ τ) →
      ∀ i, ∀ t ∈ P i, K.push c φ u i t ∉ C := by
  set A : Set (ℝ × ℝ × ℝ) := ⋃ i, K.strand i '' P i with hA
  have hAc : IsCompact A :=
    isCompact_iUnion fun i => (hP i).image (K.strand_contDiff i).continuous
  obtain ⟨d, hd, hsub⟩ := hC.exists_thickening_subset_open hAc.isClosed.isOpen_compl
    (fun x hx hxA => by
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hxA
      exact h i t ht hx)
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * (c * ∑ j, ‖K.normal j‖) < d := by
    have hl : Tendsto (fun τ : ℝ => τ * (c * ∑ j, ‖K.normal j‖)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_const (c * ∑ j, ‖K.normal j‖)).tendsto (0 : ℝ)
    exact (hl.eventually (Iio_mem_nhds hd)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt] with τ hτ u hu i t ht hmem
  refine hsub (Metric.mem_thickening_iff.2 ⟨_, hmem, ?_⟩) (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  rw [dist_comm]
  exact (hD.dist_push_le_mul hu i t).trans_lt hτ

/-- A compact part of the space around a singular string link lies in the spaces around its
small pushes. -/
theorem IsPushData.eventually_subset_pushedSpace (hD : K.IsPushData ρ c φ)
    {C : Set (ℝ × ℝ × ℝ)} (hC : IsCompact C) (hCK : C ⊆ K.space) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ε, C ⊆ K.pushedSpace c φ (orthant τ ε) := by
  filter_upwards [hD.eventually_push_notMem hC (fun _ => isCompact_Icc)
    (fun i t ht hx => (hCK hx).2 (K.strand_mem_graph i ht)), self_mem_nhdsWithin]
    with τ hτ (hτ0 : 0 < τ) ε x hx
  refine ⟨(hCK hx).1, fun hxu => ?_⟩
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hxu
  exact hτ _ (fun j => by rw [abs_orthant, abs_of_pos hτ0]) i t ht hx

end SingularStringLink

end TangleB

end
