/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.Interior
import Mathlib.Topology.Homotopy.Path

/-!
# Paths of a planar surface in its interior

A planar surface retracts onto a slightly smaller one, along radial segments.  So a path between
two points of the interior is homotopic, with fixed ends, to a path in the interior.

## Main result

* `GoldmanTuraev.PlanarSurface.exists_interior_path`
-/

open Filter Metric Set Topology
open scoped unitInterval

noncomputable section

namespace GoldmanTuraev.PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

/-- The radial retraction of the surface onto the surface with boundary circles moved inwards by
`ε`, at the time `u`. -/
private def shrink (ε u : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + u • ((∑ i, ((P.holeRadius i + ε) /
      max (P.holeRadius i) (min (dist x (P.holeCentre i)) (P.holeRadius i + ε)) - 1) •
        (x - P.holeCentre i)) +
    ((P.radius - ε) / max (dist x P.centre) (P.radius - ε) - 1) • (x - P.centre))

private theorem dist_add_smul_sub (x c : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : 0 ≤ 1 + a) :
    dist (x + a • (x - c)) c = (1 + a) * dist x c := by
  rw [dist_eq_norm, dist_eq_norm, show x + a • (x - c) - c = (1 + a) • (x - c) by
    rw [add_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

variable {P}

private theorem continuous_shrink {ε : ℝ} (hεR : ε < P.radius) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => P.shrink ε p.1 p.2 := by
  have hd : ∀ c : EuclideanSpace ℝ (Fin 2), Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      dist p.2 c := fun c => continuous_snd.dist continuous_const
  refine continuous_snd.add (continuous_fst.smul ((continuous_finsetSum _ fun i _ => ?_).add ?_))
  · exact ((continuous_const.div (continuous_const.max ((hd _).min continuous_const)) fun p =>
      ((P.holeRadius_pos i).trans_le (le_max_left _ _)).ne').sub continuous_const).smul
        (continuous_snd.sub continuous_const)
  · exact ((continuous_const.div ((hd _).max continuous_const) fun p =>
      ((sub_pos.2 hεR).trans_le (le_max_right _ _)).ne').sub continuous_const).smul
        (continuous_snd.sub continuous_const)

private theorem shrink_eq_self {ε : ℝ} (hε : 0 < ε) (hεR : ε < P.radius)
    {x : EuclideanSpace ℝ (Fin 2)} (hC : dist x P.centre ≤ P.radius - ε)
    (hh : ∀ i, P.holeRadius i + ε ≤ dist x (P.holeCentre i)) (u : ℝ) : P.shrink ε u x = x := by
  have h1 : ∀ i, (P.holeRadius i + ε) /
      max (P.holeRadius i) (min (dist x (P.holeCentre i)) (P.holeRadius i + ε)) - 1 = 0 :=
    fun i => by
      rw [min_eq_right (hh i), max_eq_right (by linarith),
        div_self (by linarith [P.holeRadius_pos i]), sub_self]
  simp only [shrink, h1, zero_smul, Finset.sum_const_zero]
  rw [max_eq_right hC, div_self (by linarith), sub_self, zero_smul, add_zero, smul_zero, add_zero]

private theorem shrink_mem {ε : ℝ} (hε : 0 < ε) (hεR : ε < P.radius)
    (hdisj : ∀ i j, i ≠ j → P.holeRadius i + P.holeRadius j + 2 * ε <
      dist (P.holeCentre i) (P.holeCentre j))
    (hball : ∀ i, dist (P.holeCentre i) P.centre + P.holeRadius i + 2 * ε < P.radius)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P.carrier) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    P.shrink ε u x ∈ P.carrier ∧ P.shrink ε 1 x ∈ P.openPart := by
  have hxC : dist x P.centre ≤ P.radius := mem_closedBall.1 hx.1
  have hxr : ∀ i, P.holeRadius i ≤ dist x (P.holeCentre i) := fun i =>
    not_lt.1 fun h => hx.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩)
  suffices key : ∀ u ∈ Icc (0 : ℝ) 1, dist (P.shrink ε u x) P.centre ≤ P.radius ∧
      (∀ i, P.holeRadius i ≤ dist (P.shrink ε u x) (P.holeCentre i)) ∧
      (u = 1 → dist (P.shrink ε u x) P.centre < P.radius ∧
        ∀ i, P.holeRadius i < dist (P.shrink ε u x) (P.holeCentre i)) by
    obtain ⟨h1, h2, -⟩ := key u hu
    obtain ⟨h3, h4⟩ := (key 1 (right_mem_Icc.2 zero_le_one)).2.2 rfl
    refine ⟨⟨mem_closedBall.2 h1, fun hm => ?_⟩, ⟨mem_ball.2 h3, fun hm => ?_⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact (h2 i).not_gt (mem_ball.1 hi)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact (h4 i).not_ge (mem_closedBall.1 hi)
  clear hu u
  intro u hu
  by_cases hin : ∃ i, dist x (P.holeCentre i) < P.holeRadius i + ε
  · -- in the collar of a hole
    obtain ⟨i, hi⟩ := hin
    have hother : ∀ j, j ≠ i → P.holeRadius j + ε < dist x (P.holeCentre j) := fun j hj => by
      have := dist_triangle_left (P.holeCentre i) (P.holeCentre j) x
      linarith [hdisj i j hj.symm]
    have hout : dist x P.centre + ε < P.radius := by
      have := dist_triangle x (P.holeCentre i) P.centre
      linarith [hball i]
    set d := dist x (P.holeCentre i)
    have hd0 : 0 < d := (P.holeRadius_pos i).trans_le (hxr i)
    have hF : P.shrink ε u x =
        x + (u * ((P.holeRadius i + ε) / d - 1)) • (x - P.holeCentre i) := by
      rw [shrink, Finset.sum_eq_single i (fun j _ hj => by
        rw [min_eq_right (hother j hj).le, max_eq_right (by linarith),
          div_self (by linarith [P.holeRadius_pos j]), sub_self, zero_smul])
        (fun h => absurd (Finset.mem_univ i) h), max_eq_right (a := dist x P.centre) (by linarith),
        div_self (by linarith), sub_self, zero_smul, add_zero, smul_smul, min_eq_left hi.le,
        max_eq_right (hxr i)]
    have hk : 0 ≤ (P.holeRadius i + ε) / d - 1 := by
      rw [sub_nonneg, one_le_div hd0]
      exact hi.le
    have hnew : dist (P.shrink ε u x) (P.holeCentre i) = d + u * (P.holeRadius i + ε - d) := by
      rw [hF, dist_add_smul_sub _ _ (by nlinarith [hu.1, mul_nonneg hu.1 hk])]
      show (1 + u * ((P.holeRadius i + ε) / d - 1)) * d = _
      field_simp
    have hle : dist (P.shrink ε u x) (P.holeCentre i) ≤ P.holeRadius i + ε := by
      rw [hnew]
      nlinarith [hu.2]
    have hothers : ∀ j, j ≠ i → P.holeRadius j < dist (P.shrink ε u x) (P.holeCentre j) :=
      fun j hj => by
        have := dist_triangle_left (P.holeCentre i) (P.holeCentre j) (P.shrink ε u x)
        linarith [hdisj i j hj.symm]
    have hFC : dist (P.shrink ε u x) P.centre < P.radius := by
      have := dist_triangle (P.shrink ε u x) (P.holeCentre i) P.centre
      linarith [hball i]
    refine ⟨hFC.le, fun j => ?_, fun hu1 => ⟨hFC, fun j => ?_⟩⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [hnew]
        nlinarith [hu.1, hxr j]
      · exact (hothers j hj).le
    · rcases eq_or_ne j i with rfl | hj
      · rw [hnew, hu1]
        linarith
      · exact hothers j hj
  · push Not at hin
    by_cases hC : P.radius - ε < dist x P.centre
    · -- in the collar of the outer circle
      have hd0 : 0 < dist x P.centre := (sub_pos.2 hεR).trans hC
      have hsum : ∀ i, (P.holeRadius i + ε) /
          max (P.holeRadius i) (min (dist x (P.holeCentre i)) (P.holeRadius i + ε)) - 1 = 0 :=
        fun i => by
          rw [min_eq_right (hin i), max_eq_right (by linarith),
            div_self (by linarith [P.holeRadius_pos i]), sub_self]
      have hF : P.shrink ε u x =
          x + (u * ((P.radius - ε) / dist x P.centre - 1)) • (x - P.centre) := by
        simp only [shrink, hsum, zero_smul, Finset.sum_const_zero, zero_add]
        rw [max_eq_left hC.le, smul_smul]
      have hk : (P.radius - ε) / dist x P.centre - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hd0]
        exact hC.le
      have hk' : 0 ≤ (P.radius - ε) / dist x P.centre :=
        div_nonneg (sub_pos.2 hεR).le hd0.le
      have hnew : dist (P.shrink ε u x) P.centre =
          dist x P.centre + u * (P.radius - ε - dist x P.centre) := by
        rw [hF, dist_add_smul_sub _ _ (by nlinarith [hu.1, hu.2])]
        field_simp
      have hge : P.radius - ε ≤ dist (P.shrink ε u x) P.centre := by
        rw [hnew]
        nlinarith [hu.2]
      have hholes : ∀ i, P.holeRadius i < dist (P.shrink ε u x) (P.holeCentre i) := fun i => by
        have := dist_triangle (P.shrink ε u x) (P.holeCentre i) P.centre
        linarith [hball i]
      refine ⟨?_, fun i => (hholes i).le, fun hu1 => ⟨?_, hholes⟩⟩
      · rw [hnew]
        nlinarith [hu.1]
      · rw [hnew, hu1]
        linarith
    · rw [shrink_eq_self hε hεR (not_lt.1 hC) hin]
      exact ⟨hxC, hxr, fun _ => ⟨by linarith, fun i => by linarith [hin i]⟩⟩

variable (P)

/-- **Paths in the interior.**  A path of the surface between two points of the interior is
homotopic, with fixed ends, to a path in the interior. -/
theorem exists_interior_path {a b : P.openPart} (d : Path (P.inclusion a) (P.inclusion b)) :
    ∃ e : Path a b, (e.map P.inclusion.continuous).Homotopic d := by
  obtain ⟨ε, hε, hεR, hdisj, hball, ha, hb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < P.radius ∧
      (∀ i j, i ≠ j → P.holeRadius i + P.holeRadius j + 2 * ε <
        dist (P.holeCentre i) (P.holeCentre j)) ∧
      (∀ i, dist (P.holeCentre i) P.centre + P.holeRadius i + 2 * ε < P.radius) ∧
      (dist a.1 P.centre ≤ P.radius - ε ∧
        ∀ i, P.holeRadius i + ε ≤ dist a.1 (P.holeCentre i)) ∧
      (dist b.1 P.centre ≤ P.radius - ε ∧
        ∀ i, P.holeRadius i + ε ≤ dist b.1 (P.holeCentre i)) := by
    have hlt : ∀ {p q k : ℝ}, p < q → ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + k * ε < q := fun {p q k} h =>
      (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _
        (by simp)).eventually_lt_const h).filter_mono nhdsWithin_le_nhds
    have hpt : ∀ a : P.openPart, ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist a.1 P.centre ≤ P.radius - ε ∧
        ∀ i, P.holeRadius i + ε ≤ dist a.1 (P.holeCentre i) := fun a => by
      have hi : ∀ i, P.holeRadius i < dist a.1 (P.holeCentre i) := fun i =>
        not_le.1 fun h => a.2.2 (mem_iUnion.2 ⟨i, mem_closedBall.2 h⟩)
      exact ((hlt (k := 1) (mem_ball.1 a.2.1)).mono fun ε h => by linarith).and
        (eventually_all.2 fun i => (hlt (k := 1) (hi i)).mono fun ε h => by linarith)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < P.radius ∧
        (∀ i j, i ≠ j → P.holeRadius i + P.holeRadius j + 2 * ε <
          dist (P.holeCentre i) (P.holeCentre j)) ∧
        (∀ i, dist (P.holeCentre i) P.centre + P.holeRadius i + 2 * ε < P.radius) := by
      refine ((eventually_lt_nhds P.radius_pos).filter_mono nhdsWithin_le_nhds).and
        ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
          (eventually_all.2 fun i => hlt
            (dist_add_lt_of_closedBall_subset_ball (P.holeRadius_pos i).le (P.subset_ball i))))
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · exact (hlt ((disjoint_closedBall_closedBall_iff (P.holeRadius_pos i).le
          (P.holeRadius_pos j).le).1 (P.disjoint hij))).mono fun _ h _ => h
    obtain ⟨ε, ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ :=
      (((hev.and (hpt a)).and (hpt b)).and self_mem_nhdsWithin).exists
    exact ⟨ε, h6, h1, h2, h3, h4, h5⟩
  have hmem := fun (x : P.carrier) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) =>
    shrink_mem hε hεR hdisj hball x.2 hu
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcont := continuous_shrink (P := P) hεR
  have hself := fun u => shrink_eq_self hε hεR ha.1 ha.2 u
  have hself' := fun u => shrink_eq_self hε hεR hb.1 hb.2 u
  let e : Path a b :=
    { toFun := fun t => ⟨P.shrink ε 1 (d t), (hmem (d t) 1 h1).2⟩
      continuous_toFun := (hcont.comp (continuous_const.prodMk
        (continuous_subtype_val.comp d.continuous))).subtype_mk _
      source' := Subtype.ext (by rw [d.source]; exact hself 1)
      target' := Subtype.ext (by rw [d.target]; exact hself' 1) }
  have he : ∀ t, ((e.map P.inclusion.continuous) t).1 = P.shrink ε 1 (d t) := fun t => rfl
  refine ⟨e, ⟨{
    toFun := fun p => ⟨P.shrink ε (σ p.1) (d p.2), (hmem (d p.2) (σ p.1) (σ p.1).2).1⟩
    continuous_toFun := (hcont.comp ((continuous_subtype_val.comp
      (unitInterval.continuous_symm.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (d.continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun t => Subtype.ext ?_
    map_one_left := fun t => Subtype.ext ?_
    prop' := fun u t ht => Subtype.ext ?_ }⟩⟩
  · show P.shrink ε (σ (0 : I)) (d t) = ((e.map P.inclusion.continuous) t).1
    rw [he, unitInterval.symm_zero]
    rfl
  · simp [shrink]
  · show P.shrink ε (σ u) (d t) = ((e.map P.inclusion.continuous) t).1
    rw [he]
    rcases ht with rfl | rfl
    · rw [d.source]
      exact (hself _).trans (hself 1).symm
    · rw [d.target]
      exact (hself' _).trans (hself' 1).symm

end GoldmanTuraev.PlanarSurface

end
