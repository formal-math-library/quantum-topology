/-
The part of the plane with a handle over the ball is connected.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Depth
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The plane with a handle is connected

From each point of the handle a path leads down to the plane.  From there a path in the plane leads
out of the tube into a shell below the sphere.

## Main result

* `FurtherProofs.InstantonKnot.Handle.isConnected_setOf_level`
-/

open Set Real

namespace FurtherProofs.InstantonKnot.Handle

variable {p : ℝ × EuclideanSpace ℝ (Fin 3)}

private theorem norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- Points which lie in a connected part have the same component. -/
private theorem component_eq {X : Type*} [TopologicalSpace X] {F C : Set X} {x y : X}
    (hC : IsPreconnected C) (h : C ⊆ F) (hx : x ∈ C) (hy : y ∈ C) :
    connectedComponentIn F x = connectedComponentIn F y :=
  connectedComponentIn_eq (hC.subset_connectedComponentIn hx h hy)

/-- A number is the product of its sign and its size. -/
private theorem exists_sign (a : ℝ) : ∃ e : ℝ, e ^ 2 = 1 ∧ e * |a| = a := by
  rcases le_total 0 a with h | h
  · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h, neg_one_mul, neg_neg]⟩

/-- From a point of the plane a path leads to the shell. -/
private theorem exists_shell (h : 1 / 4 ≤ spread p) (h0 : p.1 = 0) (h1 : ‖p.2‖ < 1) :
    ∃ C : Set (ℝ × EuclideanSpace ℝ (Fin 3)), IsPreconnected C ∧
      C ⊆ {p | level p = 0 ∧ ‖p.2‖ < 1} ∧ p ∈ C ∧ ∃ q ∈ C, q.1 = 0 ∧ 7 / 8 ≤ ‖q.2‖ := by
  obtain ⟨e, he, he'⟩ := exists_sign (p.2 1)
  let q (s : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) := (0, !₂[p.2 0, e * s, p.2 2])
  let n := max (‖p.2‖ ^ 2) (49 / 64)
  have hn : n < 1 := max_lt ((sq_lt_one_iff₀ (norm_nonneg _)).2 h1) (by norm_num)
  have h2 : p.2 1 ^ 2 ≤ n - p.2 0 ^ 2 - p.2 2 ^ 2 := by
    linarith [le_max_left (‖p.2‖ ^ 2) (49 / 64), norm_sq p.2]
  have h3 (s : ℝ) : ‖(q s).2‖ ^ 2 = p.2 0 ^ 2 + s ^ 2 + p.2 2 ^ 2 := by
    rw [norm_sq]
    simp [q, mul_pow, he]
  have h4 (s : ℝ) : spread (q s) = (4 * p.2 0 ^ 2 - 1) ^ 2 + 4 * s ^ 2 + 4 * p.2 2 ^ 2 := by
    simp [spread, q, mul_pow, he]
  have h5 : √(n - p.2 0 ^ 2 - p.2 2 ^ 2) ^ 2 = n - p.2 0 ^ 2 - p.2 2 ^ 2 :=
    sq_sqrt ((sq_nonneg _).trans h2)
  have h6 : |p.2 1| ≤ √(n - p.2 0 ^ 2 - p.2 2 ^ 2) := abs_le_sqrt h2
  refine ⟨q '' Icc |p.2 1| √(n - p.2 0 ^ 2 - p.2 2 ^ 2), isPreconnected_Icc.image _ ?_, ?_,
    ⟨_, left_mem_Icc.2 h6, ?_⟩, _, mem_image_of_mem _ (right_mem_Icc.2 h6), rfl, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · rintro _ ⟨s, hs, rfl⟩
    have h7 := (abs_nonneg _).trans hs.1
    refine ⟨level_eq_zero_of_le rfl ?_, (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_⟩
    · have h8 := sq_le_sq₀ (abs_nonneg _) h7 |>.2 hs.1
      rw [sq_abs] at h8
      rw [spread, h0] at h
      rw [h4]
      linarith
    · have h8 := sq_le_sq₀ h7 (sqrt_nonneg _) |>.2 hs.2
      rw [h3]
      linarith
  · refine Prod.ext h0.symm (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [rfl, he', rfl]
  · refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
    rw [h3, h5]
    linarith [le_max_right (‖p.2‖ ^ 2) (49 / 64)]

/-- From a point of the handle a path leads down to the plane. -/
private theorem exists_plane (h : level p = 0) (h0 : 0 < p.1) :
    ∃ C : Set (ℝ × EuclideanSpace ℝ (Fin 3)), IsPreconnected C ∧
      C ⊆ {p | level p = 0 ∧ ‖p.2‖ < 1} ∧ p ∈ C ∧ ∃ q ∈ C, q.1 = 0 ∧ 1 / 4 ≤ spread q := by
  obtain ⟨e, he, he'⟩ := exists_sign (p.2 0)
  obtain ⟨f, hf, hf'⟩ := exists_sign (p.2 1)
  let r := p.1 ^ 2 + 4 * p.2 0 ^ 2
  let v (s : ℝ) := 1 / 4 - depth s - (r - 1) ^ 2 - 4 * p.2 2 ^ 2
  let q (s : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
    (s, !₂[e * (√(r - s ^ 2) / 2), f * (√(v s) / 2), p.2 2])
  have h1 : v p.1 = 4 * p.2 1 ^ 2 := by
    have h1 := spread_eq h h0
    simp only [spread] at h1
    simp only [v, r]
    linarith
  have h2 {s : ℝ} (hs : s ≤ p.1) : 4 * p.2 1 ^ 2 ≤ v s := by
    rw [← h1]
    simp only [v]
    linarith [monotone_depth hs]
  have h3 {s : ℝ} (hs : s ∈ Icc 0 p.1) : √(r - s ^ 2) ^ 2 = r - s ^ 2 := by
    refine sq_sqrt (sub_nonneg.2 ?_)
    simp only [r]
    nlinarith [hs.1, hs.2, sq_nonneg (p.2 0)]
  have h4 {s : ℝ} (hs : s ∈ Icc 0 p.1) : √(v s) ^ 2 = v s :=
    sq_sqrt ((by positivity : 0 ≤ 4 * p.2 1 ^ 2).trans (h2 hs.2))
  have h5 {s : ℝ} (hs : s ∈ Icc 0 p.1) : spread (q s) = 1 / 4 - depth s := by
    simp [spread, q, mul_pow, div_pow, he, hf, h3 hs, h4 hs]
    simp only [v]
    ring
  have h6 : 0 ∈ Icc 0 p.1 := ⟨le_rfl, h0.le⟩
  have h7 : p.1 ∈ Icc 0 p.1 := ⟨h0.le, le_rfl⟩
  refine ⟨q '' Icc 0 p.1, isPreconnected_Icc.image _ ?_, ?_, ⟨_, h7, ?_⟩, _,
    mem_image_of_mem _ h6, rfl, ?_⟩
  · have := continuous_depth
    exact Continuous.continuousOn (by fun_prop)
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨level_eq_zero hs.1 (h5 hs), (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_⟩
    rw [norm_sq]
    simp [q, mul_pow, div_pow, he, hf, h3 hs, h4 hs]
    simp only [v]
    linarith [sq_nonneg (r - 3 / 2), sq_nonneg s, depth_nonneg s]
  · refine Prod.ext rfl (PiLp.ext fun i => ?_)
    fin_cases i
    · change e * (√(r - p.1 ^ 2) / 2) = p.2 0
      rw [show r - p.1 ^ 2 = (2 * p.2 0) ^ 2 by simp only [r]; ring, sqrt_sq_eq_abs, abs_mul,
        abs_two, mul_div_cancel_left₀ _ two_ne_zero, he']
    · change f * (√(v p.1) / 2) = p.2 1
      rw [h1, show 4 * p.2 1 ^ 2 = (2 * p.2 1) ^ 2 by ring, sqrt_sq_eq_abs, abs_mul, abs_two,
        mul_div_cancel_left₀ _ two_ne_zero, hf']
    · rfl
  · rw [h5 h6, depth_of_nonpos le_rfl, sub_zero]

/-- **The part of the plane with a handle** over the ball is connected. -/
theorem isConnected_setOf_level :
    IsConnected {p : ℝ × EuclideanSpace ℝ (Fin 3) | level p = 0 ∧ ‖p.2‖ < 1} := by
  set F := {p : ℝ × EuclideanSpace ℝ (Fin 3) | level p = 0 ∧ ‖p.2‖ < 1}
  let C := (fun x : EuclideanSpace ℝ (Fin 3) × ℝ => ((0 : ℝ), x.2 • x.1)) ''
    (Metric.sphere 0 1 ×ˢ Ico (7 / 8) 1)
  have hC : IsPreconnected C := by
    refine ((isPreconnected_sphere ?_ _ _).prod isPreconnected_Ico).image _
      (Continuous.continuousOn (by fun_prop))
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h1 {p : ℝ × EuclideanSpace ℝ (Fin 3)} (h0 : p.1 = 0) (h : 7 / 8 ≤ ‖p.2‖) (h' : ‖p.2‖ < 1) :
      p ∈ C := by
    refine ⟨(‖p.2‖⁻¹ • p.2, ‖p.2‖), ⟨?_, h, h'⟩, Prod.ext h0.symm ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    · exact smul_inv_smul₀ (by linarith) _
  have h2 : C ⊆ F := by
    rintro _ ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
    have h2 : ‖r • x‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hx, mul_one, norm_of_nonneg (by linarith [hr.1])]
    refine ⟨level_eq_zero_of_le rfl ?_, h2.trans_lt hr.2⟩
    have h3 := norm_sq (r • x)
    rw [h2] at h3
    simp only [spread]
    nlinarith [sq_nonneg (4 * (r • x) 0 ^ 2 - 3 / 2), hr.1]
  obtain ⟨c, hc⟩ : C.Nonempty := ⟨_, h1 (p := (0, EuclideanSpace.single 0 (7 / 8))) rfl
    (by norm_num) (by norm_num)⟩
  have h3 {p : ℝ × EuclideanSpace ℝ (Fin 3)} (h : 1 / 4 ≤ spread p) (h0 : p.1 = 0)
      (h' : ‖p.2‖ < 1) : connectedComponentIn F p = connectedComponentIn F c := by
    obtain ⟨D, hD, hDF, hp, q, hq, hq0, hq'⟩ := exists_shell h h0 h'
    exact (component_eq hD hDF hp hq).trans (component_eq hC h2 (h1 hq0 hq' (hDF hq).2) hc)
  have h4 : F ⊆ connectedComponentIn F c := fun p hp => by
    suffices h : connectedComponentIn F p = connectedComponentIn F c from
      h ▸ mem_connectedComponentIn hp
    have h5 : ramp p.1 = bump p := sub_eq_zero.1 hp.1
    rcases le_or_gt p.1 0 with h0 | h0
    · have h6 : bump p = 0 := (h5 ▸ ramp_nonpos_iff.2 h0).antisymm (bump_nonneg p)
      exact h3 (bump_eq_zero_iff.1 h6) (ramp_eq_zero_iff.1 (h5.trans h6)) hp.2
    · obtain ⟨D, hD, hDF, hp, q, hq, hq0, hq'⟩ := exists_plane hp.1 h0
      exact (component_eq hD hDF hp hq).trans (h3 hq' hq0 (hDF hq).2)
  refine ⟨⟨c, h2 hc⟩, ?_⟩
  rw [h4.antisymm (connectedComponentIn_subset F c)]
  exact isPreconnected_connectedComponentIn

end FurtherProofs.InstantonKnot.Handle
