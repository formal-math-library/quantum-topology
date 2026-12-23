/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Triangle

/-!
# Thin triangles around the tripod

Every neighbourhood of the open tripod in the lower half of the pair of pants contains a triangle.
Its sides run close to the legs, one in each of the three sectors between them.

## Main result

* `FurtherNotions.LegoGraph.exists_isTriangle`: the thin triangles.
-/

open Set Metric Filter Jordan Surface Surface.Planar BordismPresentation
open BordismPresentation.SeamOrientation (corner form toPlane)
open scoped Topology NNReal

noncomputable section

namespace FurtherNotions.LegoGraph

/-- The directions of the legs in the model plane of the triangle. -/
def legDir : Fin 3 → ℂ := ![1, Complex.I, -1 - Complex.I]

/-- In the model plane the directions of the legs are the corners of the triangle. -/
theorem toPlane_legDir (k : Fin 3) : toPlane (legDir k) = corner k := by
  fin_cases k <;> apply Complex.ext <;>
    simp [toPlane, legDir, corner, leftPoint, rightPoint, outerPoint] <;> norm_num

/-- The linear form of a leg is `-2` on the direction of this leg and `1` on the two others. -/
theorem form_legDir (j k : Fin 3) : form j (legDir k) = if j = k then -2 else 1 := by
  fin_cases j <;> fin_cases k <;> simp [form, legDir] <;> norm_num

/-- The directions of the legs have norm at most two. -/
theorem norm_legDir_le (k : Fin 3) : ‖legDir k‖ ≤ 2 := by
  fin_cases k
  · simp [legDir]
  · simp [legDir]
  · exact (norm_sub_le _ _).trans (by simp; norm_num)

/-- A width along the legs: the parameter `τ d` of a point at distance `τ d - d` from the leg
increases with `d` up to the end of the leg, and the point stays in the neighbourhood. -/
theorem exists_width {V : Set ℂ} (hV : IsOpen V) (hleg : ∀ k, ∀ t ∈ Ico (0 : ℝ) 1, t • legDir k ∈ V)
    (hend : ∀ k, legDir k ∉ V) : ∃ τ : ℝ → ℝ, Continuous τ ∧ τ 1 = 1 ∧
      ∀ d ∈ Ico (0 : ℝ) 1, d < τ d ∧ ∀ k w, dist w (τ d • legDir k) ≤ 2 * (τ d - d) → w ∈ V := by
  let D : Fin 3 → ℝ → ℝ := fun k t => infDist (t • legDir k) Vᶜ
  let η : ℝ → ℝ := fun t => Finset.univ.inf' Finset.univ_nonempty (fun k => D k t) / 4
  have hle : ∀ k t, η t ≤ D k t / 4 := fun k t =>
    div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (by norm_num)
  have hex : ∀ t, ∃ k, η t = D k t / 4 := fun t => by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => D k t
    exact ⟨k, congrArg (· / 4) hk⟩
  have h0 : ∀ t, 0 ≤ η t := fun t => by
    obtain ⟨k, hk⟩ := hex t
    rw [hk]
    exact div_nonneg infDist_nonneg (by norm_num)
  have hlip : ∀ t s, η t ≤ η s + |t - s| / 2 := fun t s => by
    obtain ⟨k, hk⟩ := hex s
    have h1 : D k t ≤ D k s + dist (t • legDir k) (s • legDir k) := infDist_le_infDist_add_dist
    have h2 : dist (t • legDir k) (s • legDir k) ≤ |t - s| * 2 := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_legDir_le k) (abs_nonneg _)
    linarith [hle k t]
  have hc : Continuous η := (LipschitzWith.of_le_add_mul (1 / 2) fun t s => by
    rw [Real.dist_eq]
    push_cast
    linarith [hlip t s]).continuous
  have hmono : StrictMono fun t => t - η t := fun s t hst => by
    have := hlip t s
    rw [abs_of_pos (sub_pos.2 hst)] at this
    beta_reduce
    linarith
  have hsurj : Function.Surjective fun t => t - η t := by
    refine (continuous_id.sub hc).surjective ?_ (tendsto_atBot_mono (fun t => sub_le_self t (h0 t))
      tendsto_id)
    refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => ?_)
      (tendsto_atTop_add_const_right _ (-η 0) (tendsto_id.atTop_div_const two_pos))
    have := hlip t 0
    rw [sub_zero, abs_of_nonneg ht] at this
    simp only [id, Pi.sub_apply]
    linarith
  let e := hmono.orderIsoOfSurjective _ hsurj
  have he : ∀ d, e.symm d - η (e.symm d) = d := e.apply_symm_apply
  have h1 : e.symm 1 = 1 := by
    refine e.symm_apply_eq.2 ?_
    have : D 0 1 = 0 := infDist_zero_of_mem (by simpa using hend 0)
    have h := hle 0 1
    rw [this, zero_div] at h
    change 1 = 1 - η 1
    rw [le_antisymm h (h0 1), sub_zero]
  refine ⟨e.symm, e.symm.continuous, h1, fun d hd => ?_⟩
  have ht : e.symm d ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [he d, h0 (e.symm d), hd.1], h1 ▸ e.symm.strictMono hd.2⟩
  have hpos : ∀ k, 0 < D k (e.symm d) := fun k =>
    (hV.isClosed_compl.notMem_iff_infDist_pos ⟨_, hend k⟩).1 fun h => h (hleg k _ ht)
  refine ⟨?_, fun k w hw => by_contra fun hwV => ?_⟩
  · obtain ⟨k, hk⟩ := hex (e.symm d)
    linarith [he d, hpos k]
  · have h : D k (e.symm d) ≤ dist (e.symm d • legDir k) w := infDist_le_dist_of_mem hwV
    rw [dist_comm] at h
    linarith [he d, hle k (e.symm d), hpos k]

/-- Thin arcs in the sectors of the model plane. -/
theorem exists_thinArc {V : Set ℂ} (hV : IsOpen V)
    (hleg : ∀ k, ∀ t ∈ Ico (0 : ℝ) 1, t • legDir k ∈ V) (hend : ∀ k, legDir k ∉ V) (k : Fin 3) :
    ∃ T, IsArc T (legDir (k + 1)) (legDir (k + 2)) ∧ ∀ w ∈ T,
      (w ∈ V ∧ ∀ j ≠ k, form j w < form k w) ∨ ∃ j ≠ k, w = legDir j := by
  obtain ⟨τ, hτ, h1, hτV⟩ := exists_width hV hleg hend
  -- the point at distance `τ d - d` from one of the legs
  let γ : ℝ → ℂ := fun d => (τ |d| + min d 0) • legDir (k + 1) + (τ |d| - max d 0) • legDir (k + 2)
  have hγ : Continuous γ := by fun_prop
  have hform : ∀ a b : ℝ, form k (a • legDir (k + 1) + b • legDir (k + 2)) = a + b ∧
      form (k + 1) (a • legDir (k + 1) + b • legDir (k + 2)) = b - 2 * a ∧
      form (k + 2) (a • legDir (k + 1) + b • legDir (k + 2)) = a - 2 * b := fun a b => by
    simp only [SeamOrientation.form_add, SeamOrientation.form_smul, form_legDir]
    fin_cases k <;> simp <;> constructor <;> ring
  have hγ1 : γ 1 = legDir (k + 1) := by simp [γ, h1]
  have hγ1' : γ (-1) = legDir (k + 2) := by simp [γ, h1]
  refine ⟨γ '' Icc (-1) 1, ?_, ?_⟩
  · rw [← hγ1, ← hγ1']
    refine (IsArc.of_Icc (by norm_num) hγ.continuousOn fun d _ d' _ e => ?_).symm
    have h2 := congrArg (form (k + 1)) e
    have h3 := congrArg (form (k + 2)) e
    simp only [γ, hform] at h2 h3
    linarith [min_add_max d 0, min_add_max d' 0]
  · rintro _ ⟨d, hd, rfl⟩
    rcases (abs_le.2 hd).eq_or_lt with h | h
    · rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
      · exact Or.inr ⟨k + 1, by simp, hγ1⟩
      · exact Or.inr ⟨k + 2, by simp, hγ1'⟩
    obtain ⟨hd', hV'⟩ := hτV |d| ⟨abs_nonneg d, h⟩
    have hnorm : ∀ j, ‖(τ |d| - |d|) • legDir j‖ ≤ 2 * (τ |d| - |d|) := fun j => by
      rw [norm_smul, Real.norm_of_nonneg (sub_pos.2 hd').le, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_legDir_le j) (sub_pos.2 hd').le
    refine Or.inl ⟨?_, fun j hj => ?_⟩
    · rcases le_total 0 d with h0 | h0
      · refine hV' (k + 1) _ ?_
        simpa [γ, dist_eq_norm, h0, abs_of_nonneg h0] using hnorm (k + 2)
      · refine hV' (k + 2) _ ?_
        simpa [γ, dist_eq_norm, h0, abs_of_nonpos h0] using hnorm (k + 1)
    · have h2 : 0 < τ |d| + min d 0 := by
        linarith [le_min (neg_abs_le d) (neg_nonpos.2 (abs_nonneg d))]
      have h3 : 0 < τ |d| - max d 0 := by linarith [max_le (le_abs_self d) (abs_nonneg d)]
      rcases (by decide : ∀ i j : Fin 3, i ≠ j → i = j + 1 ∨ i = j + 2) j k hj with rfl | rfl <;>
        simp only [γ, hform] <;> linarith

/-- **Thin triangles.**  A neighbourhood of the open tripod in the lower half of the pair of pants
contains a triangle, but for its corners. -/
theorem exists_isTriangle {U : Set ℂ} (hU : IsOpen U) (hUl : U ⊆ lowerPants)
    (hleg : ∀ k, segment ℝ (-Complex.I) (corner k) \ {corner k} ⊆ U) :
    ∃ A, IsTriangle A ∧ ∀ i, A i ⊆ U ∪ range corner := by
  have hinj : Function.Injective toPlane := fun z w h => by
    rw [← SeamOrientation.ofPlane_toPlane z, h, SeamOrientation.ofPlane_toPlane]
  have hc := SeamOrientation.continuous_toPlane
  have hleg' : ∀ k, ∀ t ∈ Ico (0 : ℝ) 1, t • legDir k ∈ toPlane ⁻¹' U := fun k t ht => by
    refine hleg k ⟨⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩, fun e => ?_⟩
    · rw [← toPlane_legDir]
      apply Complex.ext <;> simp [toPlane]; ring
    · have h := congrArg (form k) (hinj (e.trans (toPlane_legDir k).symm))
      rw [SeamOrientation.form_smul, form_legDir, if_pos rfl] at h
      linarith [ht.2]
  choose T hT hTV using exists_thinArc (hU.preimage hc) hleg' fun k h =>
    corner_notMem k (hUl (toPlane_legDir k ▸ h))
  have hoff : ∀ i m, ¬ ∀ j ≠ i, form j (legDir m) < form i (legDir m) := fun i m h => by
    obtain ⟨j, hj, hjm⟩ := (by decide : ∀ i m : Fin 3, ∃ j, j ≠ i ∧ j ≠ m) i m
    have h1 := h j hj
    rw [form_legDir, form_legDir, if_neg hjm] at h1
    split_ifs at h1 <;> linarith
  have hmem : ∀ i m, m ≠ i → legDir m ∈ T i := fun i m h => by
    rcases (by decide : ∀ i j : Fin 3, i ≠ j → i = j + 1 ∨ i = j + 2) m i h with rfl | rfl
    exacts [(hT i).left_mem, (hT i).right_mem]
  refine ⟨fun i => toPlane '' T i, ⟨fun {i j k} hij hjk hki => ?_, fun {i j k} hij hjk hki => ?_,
    fun {i j k} hij hjk hki => ?_⟩, fun i => ?_⟩
  · have h := (hT i).image hc.continuousOn hinj.injOn
    rw [toPlane_legDir, toPlane_legDir] at h
    rcases (by decide : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → (j = i + 1 ∧ k = i + 2) ∨
      (j = i + 2 ∧ k = i + 1)) i j k hij hjk hki with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.symm]
  · rintro _ ⟨w, hw, rfl⟩
    rcases hTV i w hw with ⟨hwV, -⟩ | ⟨m, hm, rfl⟩
    · exact Or.inl (hUl hwV)
    · rw [toPlane_legDir]
      rcases (by decide : ∀ i j k m : Fin 3, i ≠ j → j ≠ k → k ≠ i → m ≠ i → m = j ∨ m = k)
        i j k m hij hjk hki hm with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rw [← image_inter hinj, ← toPlane_legDir, ← image_singleton]
    refine congrArg _ (subset_antisymm ?_ (singleton_subset_iff.2
      ⟨hmem i k hki, hmem j k hjk.symm⟩))
    rintro w ⟨hi, hj⟩
    rcases hTV i w hi with ⟨-, hi⟩ | ⟨m, hm, rfl⟩
    · rcases hTV j w hj with ⟨-, hj⟩ | ⟨m, -, rfl⟩
      exacts [absurd (hi j hij.symm) (hj i hij).not_gt, absurd hi (hoff i m)]
    · rcases hTV j _ hj with ⟨-, hj⟩ | ⟨n, hn, e⟩
      · exact absurd hj (hoff j m)
      · have e' := congrArg (form m) e
        rw [form_legDir, form_legDir, if_pos rfl] at e'
        have hmn : m = n := by_contra fun h => by
          rw [if_neg h] at e'
          linarith
        exact congrArg legDir ((by decide : ∀ i j k m : Fin 3, i ≠ j → j ≠ k → k ≠ i → m ≠ i →
          m ≠ j → m = k) i j k m hij hjk hki hm (hmn ▸ hn))
  · rintro _ ⟨w, hw, rfl⟩
    rcases hTV i w hw with ⟨hwV, -⟩ | ⟨m, -, rfl⟩
    · exact Or.inl hwV
    · exact Or.inr ⟨m, (toPlane_legDir m).symm⟩

end FurtherNotions.LegoGraph
