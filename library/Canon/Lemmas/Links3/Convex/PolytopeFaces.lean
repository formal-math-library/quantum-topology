/-
Faces of convex polytopes.
-/
import Canon.Lemmas.ThreeDIndex.Farkas
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Faces of polytopes

A polytope is the convex hull of finitely many points, and a face of it is the set of its points at
which a linear functional is largest.

## Main results

* `Published3.Polytope.isExposed_trans`: a face of a face is a face.
* `Published3.Polytope.exists_beyond`: a point that lies in no smaller face can be moved away from
  every point of the polytope.
-/

open Set

namespace Published3.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset E} {F G P : Set E}

/-- When a weighted mean is as large as possible, so are the values with positive weights. -/
theorem eq_of_sum_eq {κ : Type*} {t : Finset κ} {w f : κ → ℝ} {M : ℝ} (hw : ∀ i ∈ t, 0 ≤ w i)
    (hf : ∀ i ∈ t, f i ≤ M) (h : (∑ i ∈ t, w i) * M ≤ ∑ i ∈ t, w i * f i) {i : κ} (hi : i ∈ t)
    (hpos : w i ≠ 0) : f i = M := by
  have h0 : ∑ i ∈ t, w i * (M - f i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (sub_nonneg.2 (hf i hi)))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (hw i hi) (sub_nonneg.2 (hf i hi))).1 h0 i hi
  linarith [(mul_eq_zero.1 this).resolve_left hpos]

/-- A point of a face is a mean of points of the face only. -/
theorem mem_of_sum_mem (hF : IsExposed ℝ P F) {κ : Type*} {t : Finset κ} {w : κ → ℝ} {p : κ → E}
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ P)
    (h : ∑ i ∈ t, w i • p i ∈ F) {i : κ} (hi : i ∈ t) (hpos : w i ≠ 0) : p i ∈ F := by
  obtain ⟨l, rfl⟩ := hF ⟨_, h⟩
  refine ⟨hp i hi, fun y hy => (h.2 y hy).trans_eq ?_⟩
  refine (eq_of_sum_eq (f := fun i => l (p i)) hw (fun i hi => h.2 (p i) (hp i hi)) ?_ hi hpos).symm
  simp [h1, map_sum]

/-- A weighted mean lies in a convex set that holds the points with positive weights. -/
theorem sum_mem {κ : Type*} {t : Finset κ} {w : κ → ℝ} {p : κ → E} (hP : Convex ℝ P)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, w i ≠ 0 → p i ∈ P) :
    ∑ i ∈ t, w i • p i ∈ P := by
  classical
  have h2 : ∑ i ∈ t with w i ≠ 0, w i • p i = ∑ i ∈ t, w i • p i :=
    Finset.sum_filter_of_ne fun i _ h => fun h0 => h (by rw [h0, zero_smul])
  rw [← h2]
  exact hP.sum_mem (fun i hi => hw i (Finset.mem_filter.1 hi).1)
    ((Finset.sum_filter_ne_zero t).trans h1)
    fun i hi => hp i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2

/-- A face of a polytope is the convex hull of the given points in it. -/
theorem eq_convexHull_inter (hF : IsExposed ℝ (convexHull ℝ (s : Set E)) F) :
    F = convexHull ℝ (s ∩ F : Set E) := by
  refine subset_antisymm (fun x hx => ?_)
    (convexHull_min inter_subset_right (hF.convex (convex_convexHull ℝ _)))
  obtain ⟨w, hw, h1, rfl⟩ := Finset.mem_convexHull'.1 (hF.subset hx)
  exact sum_mem (convex_convexHull ℝ _) hw h1 fun v hv h => subset_convexHull ℝ _ ⟨hv,
    mem_of_sum_mem hF hw h1 (fun v hv => subset_convexHull ℝ _ hv) hx hv h⟩

/-- A polytope has finitely many faces. -/
theorem finite_isExposed (s : Finset E) : {F | IsExposed ℝ (convexHull ℝ (s : Set E)) F}.Finite :=
  (s.finite_toSet.finite_subsets.image fun t => convexHull ℝ t).subset fun F hF =>
    ⟨s ∩ F, inter_subset_left, (eq_convexHull_inter hF).symm⟩

/-- **A face of a face of a polytope is a face of the polytope.** -/
theorem isExposed_trans (hF : IsExposed ℝ (convexHull ℝ (s : Set E)) F) (hG : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ (s : Set E)) G := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨l, hl⟩ := hF ⟨x, hG.subset hx⟩
  obtain ⟨m, hm⟩ := hG ⟨x, hx⟩
  have hxF := hG.subset hx
  have hsub : ∀ v ∈ s, v ∈ convexHull ℝ (s : Set E) := fun v hv => subset_convexHull ℝ _ hv
  have hxF := hG.subset hx
  have hlF : ∀ y, y ∈ F ↔ y ∈ convexHull ℝ (s : Set E) ∧ l y = l x := by
    have hxl := hxF
    rw [hl] at hxl ⊢
    exact fun y => and_congr_right fun hy =>
      ⟨fun h => (hxl.2 y hy).antisymm (h x hxl.1), fun h z hz => (hxl.2 z hz).trans_eq h.symm⟩
  have hmG : ∀ y, y ∈ G ↔ y ∈ F ∧ m y = m x := by
    have hxm := hx
    rw [hm] at hxm ⊢
    exact fun y => and_congr_right fun hy =>
      ⟨fun h => (hxm.2 y hy).antisymm (h x hxm.1), fun h z hz => (hxm.2 z hz).trans_eq h.symm⟩
  have hlx : ∀ y ∈ convexHull ℝ (s : Set E), l y ≤ l x := by
    rw [hl] at hxF
    exact hxF.2
  have hmx : ∀ y ∈ F, m y ≤ m x := by
    rw [hm] at hx
    exact hx.2
  -- a large multiple of the first functional outweighs the second one
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ v ∈ s, v ∉ F → N * l v + m v < N * l x + m x := by
    refine (Filter.eventually_all_finset (l := Filter.atTop) s |>.2 fun v hv => ?_).exists
    by_cases hvF : v ∈ F
    · exact Filter.Eventually.of_forall fun _ h => absurd hvF h
    · have hlt : 0 < l x - l v := sub_pos.2 <| (hlx v (hsub v hv)).lt_of_ne fun h =>
        hvF ((hlF v).2 ⟨hsub v hv, h⟩)
      filter_upwards [(Filter.tendsto_id.atTop_mul_const hlt).eventually_gt_atTop (m v - m x)]
        with N hN _
      simp only [id_eq, mul_sub] at hN
      linarith
  have hk : ∀ v ∈ s, N * l v + m v ≤ N * l x + m x := fun v hv => by
    by_cases hvF : v ∈ F
    · rw [((hlF v).1 hvF).2]
      exact add_le_add_right (hmx v hvF) _
    · exact (hN v hv hvF).le
  have hsum : ∀ w : E → ℝ, N * l (∑ v ∈ s, w v • v) + m (∑ v ∈ s, w v • v) =
      ∑ v ∈ s, w v * (N * l v + m v) := fun w => by
    simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _)
  refine ⟨N • l + m, subset_antisymm (fun y hy => ?_) fun y hy => ?_⟩
  · refine ⟨hF.subset (hG.subset hy), fun z hz => ?_⟩
    obtain ⟨w, hw, h1, rfl⟩ := Finset.mem_convexHull'.1 hz
    have hyF := hG.subset hy
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [((hlF y).1 hyF).2, ((hmG y).1 hy).2, hsum, ← one_mul (N * l x + m x), ← h1,
      Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hk v hv) (hw v hv)
  · obtain ⟨w, hw, h1, rfl⟩ := Finset.mem_convexHull'.1 hy.1
    have hx1 := hy.2 x (hF.subset hxF)
    simp only [add_apply, smul_apply, smul_eq_mul] at hx1
    rw [hsum] at hx1
    refine sum_mem (hG.convex (hF.convex (convex_convexHull ℝ _))) hw h1 fun v hv h => ?_
    have hv1 := eq_of_sum_eq hw hk (by rwa [h1, one_mul]) hv h
    have hvF : v ∈ F := by_contra fun hvF => (hN v hv hvF).ne hv1
    refine (hmG v).2 ⟨hvF, ?_⟩
    rw [((hlF v).1 hvF).2] at hv1
    exact add_left_cancel hv1

/-- **Moving away.**  If every face with the point `x` has also the point `y`, then `x` can be moved
a little away from `y` within the polytope. -/
theorem exists_beyond [FiniteDimensional ℝ E] {x y : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (h : ∀ F, IsExposed ℝ (convexHull ℝ (s : Set E)) F → x ∈ F → y ∈ F) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨c, hc, hv⟩ | ⟨φ, hφ, hφv⟩ :=
    ThreeDIndex.mem_cone_or_exists_neg (K := ℝ) s (fun v => v - x) (x - y)
  · obtain h0 | h0 := (Finset.sum_nonneg hc).eq_or_lt
    · have hc0 := (Finset.sum_eq_zero_iff_of_nonneg hc).1 h0.symm
      rw [Finset.sum_eq_zero fun v hv => by rw [hc0 v hv, zero_smul]] at hv
      exact ⟨1, one_pos, by rwa [← hv, smul_zero, add_zero]⟩
    · set C := ∑ v ∈ s, c v
      have hq : ∑ v ∈ s, (C⁻¹ * c v) • v ∈ convexHull ℝ (s : Set E) :=
        (convex_convexHull ℝ _).sum_mem (fun v hv => mul_nonneg (inv_nonneg.2 h0.le) (hc v hv))
          (by rw [← Finset.mul_sum, inv_mul_cancel₀ h0.ne']) fun v hv => subset_convexHull ℝ _ hv
      refine ⟨(1 + C)⁻¹, by positivity, ?_⟩
      convert convex_convexHull ℝ (s : Set E) hx hq (a := (1 + C)⁻¹) (b := (1 + C)⁻¹ * C)
        (by positivity) (by positivity) (by field_simp) using 1
      rw [← hv]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mul_smul, ← Finset.smul_sum]
      match_scalars <;> field_simp
      ring
  · let l : StrongDual ℝ E := -φ.toContinuousLinearMap
    have hl : ∀ z, l z = -φ z := fun z => rfl
    have hxF : x ∈ l.toExposed (convexHull ℝ (s : Set E)) := by
      refine ⟨hx, fun z hz => ?_⟩
      obtain ⟨w, hw, h1, rfl⟩ := Finset.mem_convexHull'.1 hz
      rw [hl, hl, neg_le_neg_iff, map_sum, ← one_mul (φ x), ← h1, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [map_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hw v hv)
      simpa using hφ v hv
    have hy := (h _ ContinuousLinearMap.toExposed.isExposed hxF).2 x hx
    rw [hl, hl, neg_le_neg_iff] at hy
    rw [map_sub] at hφv
    linarith

end Published3.Polytope
