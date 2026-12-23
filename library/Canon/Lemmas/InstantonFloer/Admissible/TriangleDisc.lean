/-
The triangle as a polygon with three sides.
-/
import Canon.Lemmas.Links2.PolygonSide
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.IntervalCases

/-!
# The triangle as a polygon with three sides

A homeomorphism of the standard triangle onto the closed disc that runs through each side at
constant speed.

## Main definitions

* `RefinedNotions.TriangleDisc.side`: the points on the sides of the triangle.
* `RefinedNotions.TriangleDisc.toDisc`: the homeomorphism.
-/

open Published2.PolygonPresentation unitInterval Topology Set Metric

noncomputable section

namespace RefinedNotions.TriangleDisc

/-- The coordinates of a point on the side from the vertex `k` to the next one. -/
def sideCoord (k : Fin 3) (t : ℝ) (i : Fin 3) : ℝ :=
  if i = k then 1 - t else if i = k + 1 then t else 0

theorem sideCoord_nonneg (k : Fin 3) (t : I) (i : Fin 3) : 0 ≤ sideCoord k t i := by
  unfold sideCoord
  split_ifs
  exacts [sub_nonneg.2 t.2.2, t.2.1, le_rfl]

theorem sum_sideCoord (k : Fin 3) (t : ℝ) : ∑ i, sideCoord k t i = 1 := by
  fin_cases k <;> simp [sideCoord, Fin.sum_univ_three]

/-- The point in proportion `t` along the side from the vertex `k` to the next one. -/
def side (k : Fin 3) (t : I) : stdSimplex ℝ (Fin 3) :=
  ⟨sideCoord k t, sideCoord_nonneg k t, sum_sideCoord k t⟩

/-- The point between the centre and a point of a side. -/
def spoke (x : (Fin 3 × I) × I) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => (1 - x.2) / 3 + x.2 * sideCoord x.1.1 x.1.2 i,
    fun i => add_nonneg (div_nonneg (sub_nonneg.2 x.2.2.2) (by norm_num))
      (mul_nonneg x.2.2.1 (sideCoord_nonneg _ _ i)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sideCoord]
    simp
    ring⟩

/-- The point between the centre and a point of the circle. -/
def ray (x : (Fin 3 × I) × I) : closedBall (0 : ℂ) 1 :=
  ⟨(x.2 : ℝ) * (edge x.1.1 x.1.2 : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.2.2.1]
    exact mul_le_one₀ x.2.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 (edge x.1.1 x.1.2).2))⟩

theorem norm_edge (k : Fin 3) (t : I) : ‖(edge k t : ℂ)‖ = 1 :=
  norm_sidePoint _ _

/-- Points of two sides agree if their distances along the boundary do. -/
theorem sideCoord_eq_iff (k k' : Fin 3) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) : sideCoord k t = sideCoord k' t' ↔
      ∃ m : ℤ, ((k : ℕ) : ℝ) + t = (k' : ℕ) + t' + 3 * m := by
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨h0', h1'⟩ := ht'
  rw [funext_iff]
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    fin_cases k <;> fin_cases k' <;> simp [sideCoord] at e0 e1 e2 ⊢
    · exact ⟨0, by simpa using e1⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩ i
    have h2 : m < 2 := by
      have h3 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
      have : (m : ℝ) < 2 := by linarith [(Nat.cast_nonneg (k' : ℕ) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    have h3 : -2 < m := by
      have h4 : ((k' : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k'.2
      have : (-2 : ℝ) < m := by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    interval_cases m <;> fin_cases k <;> fin_cases k' <;> fin_cases i <;>
      simp [sideCoord] at hm ⊢ <;> linarith

/-- Two sides of the disc meet where two sides of the triangle do. -/
theorem edge_eq_iff (k k' : Fin 3) (t t' : I) :
    edge k t = edge k' t' ↔ sideCoord k t = sideCoord k' t' := by
  have h1 : edge k t = edge k' t' ↔ Circle.exp (2 * Real.pi * (((k : ℕ) : ℝ) + t) / (3 : ℕ)) =
      Circle.exp (2 * Real.pi * (((k' : ℕ) : ℝ) + t') / (3 : ℕ)) :=
    ⟨fun h => Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h),
      fun h => Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h)⟩
  rw [h1, Circle.exp_eq_exp, sideCoord_eq_iff k k' t.2 t'.2]
  refine exists_congr fun m => ?_
  have hp := Real.pi_pos.ne'
  push_cast
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    ring

/-- A point lies in the boundary of the triangle if a coordinate is zero. -/
theorem exists_sideCoord_eq (x : stdSimplex ℝ (Fin 3)) {i : Fin 3} (hi : x.1 i = 0) :
    ∃ (k : Fin 3) (t : I), x = side k t := by
  have h0 := x.2.1
  have hs : x.1 0 + x.1 1 + x.1 2 = 1 := by simpa [Fin.sum_univ_three] using x.2.2
  refine ⟨i + 1, ⟨x.1 (i + 2), h0 _, ?_⟩, Subtype.ext (funext fun j => ?_)⟩
  · fin_cases i <;> simp at hi ⊢ <;> linarith [h0 0, h0 1, h0 2]
  · show x.1 j = sideCoord (i + 1) (x.1 (i + 2)) j
    fin_cases i <;> fin_cases j <;> simp [sideCoord] at hi ⊢ <;> linarith

theorem sideCoord_add_two (k : Fin 3) (t : ℝ) : sideCoord k t (k + 2) = 0 := by
  fin_cases k <;> simp [sideCoord]

theorem norm_ray (x : (Fin 3 × I) × I) : ‖(ray x : ℂ)‖ = x.2 := by
  show ‖((x.2 : ℝ) : ℂ) * (edge x.1.1 x.1.2 : ℂ)‖ = _
  rw [norm_mul, norm_edge, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.2.2.1]

theorem le_of_spoke_eq {x y : (Fin 3 × I) × I} (h : spoke x = spoke y) : (y.2 : ℝ) ≤ x.2 := by
  have h1 := congrArg (fun z : stdSimplex ℝ (Fin 3) => z.1 (y.1.1 + 2)) h
  have h2 : (1 - (x.2 : ℝ)) / 3 + x.2 * sideCoord x.1.1 x.1.2 (y.1.1 + 2) =
      (1 - (y.2 : ℝ)) / 3 + y.2 * sideCoord y.1.1 y.1.2 (y.1.1 + 2) := h1
  rw [sideCoord_add_two, mul_zero, add_zero] at h2
  linarith [mul_nonneg x.2.2.1 (sideCoord_nonneg x.1.1 x.1.2 (y.1.1 + 2))]

/-- The rays of the disc meet where the spokes of the triangle do. -/
theorem spoke_eq_iff (x y : (Fin 3 × I) × I) : spoke x = spoke y ↔ ray x = ray y := by
  constructor
  · intro h
    have hr : (x.2 : ℝ) = y.2 := le_antisymm (le_of_spoke_eq h.symm) (le_of_spoke_eq h)
    refine Subtype.ext ?_
    show ((x.2 : ℝ) : ℂ) * (edge x.1.1 x.1.2 : ℂ) = ((y.2 : ℝ) : ℂ) * (edge y.1.1 y.1.2 : ℂ)
    rcases eq_or_ne (y.2 : ℝ) 0 with h0 | h0
    · rw [hr, h0, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [hr, (edge_eq_iff _ _ _ _).2 (funext fun i => ?_)]
    have h2 : (1 - (x.2 : ℝ)) / 3 + x.2 * sideCoord x.1.1 x.1.2 i =
      (1 - (y.2 : ℝ)) / 3 + y.2 * sideCoord y.1.1 y.1.2 i :=
      congrArg (fun z : stdSimplex ℝ (Fin 3) => z.1 i) h
    rw [hr] at h2
    exact mul_left_cancel₀ h0 (add_left_cancel h2)
  · intro h
    have hr : (x.2 : ℝ) = y.2 := by rw [← norm_ray, h, norm_ray]
    refine Subtype.ext (funext fun i => ?_)
    show (1 - (x.2 : ℝ)) / 3 + x.2 * sideCoord x.1.1 x.1.2 i =
      (1 - (y.2 : ℝ)) / 3 + y.2 * sideCoord y.1.1 y.1.2 i
    rcases eq_or_ne (y.2 : ℝ) 0 with h0 | h0
    · rw [hr, h0, zero_mul, zero_mul]
    have h2 : ((x.2 : ℝ) : ℂ) * (edge x.1.1 x.1.2 : ℂ) =
        ((y.2 : ℝ) : ℂ) * (edge y.1.1 y.1.2 : ℂ) := congrArg Subtype.val h
    rw [hr] at h2
    rw [hr, (edge_eq_iff _ _ _ _).1 (Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h2))]

theorem continuous_spoke : Continuous spoke := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : Continuous fun x : Fin 3 × I => sideCoord x.1 x.2 i := by
    rw [continuous_prod_of_discrete_left]
    intro k
    show Continuous fun t : I => sideCoord k t i
    unfold sideCoord
    split_ifs <;> fun_prop
  have h' := h.comp (continuous_fst (Y := I))
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const 3).add
    ((continuous_subtype_val.comp continuous_snd).mul h')

theorem continuous_edge : Continuous fun x : Fin 3 × I => edge x.1 x.2 := by
  rw [continuous_prod_of_discrete_left]
  intro k
  have h : Continuous fun t : I =>
      (Circle.exp (2 * Real.pi * (((k : ℕ) : ℝ) + t) / (3 : ℕ)) : ℂ) := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact h.subtype_mk _

theorem continuous_ray : Continuous ray := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun x : (Fin 3 × I) × I => (edge x.1.1 x.1.2 : ℂ) :=
    continuous_subtype_val.comp (continuous_edge.comp continuous_fst)
  fun_prop

theorem surjective_spoke : Function.Surjective spoke := by
  intro x
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image x.1 Finset.univ_nonempty
  have hs : x.1 0 + x.1 1 + x.1 2 = 1 := by simpa [Fin.sum_univ_three] using x.2.2
  have h0 := hi 0 (Finset.mem_univ _)
  have h1 := hi 1 (Finset.mem_univ _)
  have h2 := hi 2 (Finset.mem_univ _)
  have hr : 1 - 3 * x.1 i ∈ I := ⟨by linarith, by linarith [x.2.1 i]⟩
  rcases hr.1.eq_or_lt with h | h
  · refine ⟨((0, 0), 0), Subtype.ext (funext fun j => ?_)⟩
    show (1 - (0 : ℝ)) / 3 + 0 * _ = x.1 j
    fin_cases j <;> simp <;> linarith
  · obtain ⟨k, t, hk⟩ := exists_sideCoord_eq ⟨fun j => (x.1 j - x.1 i) / (1 - 3 * x.1 i),
      fun j => div_nonneg (sub_nonneg.2 (hi j (Finset.mem_univ _))) h.le, by
        rw [Fin.sum_univ_three, ← add_div, ← add_div, div_eq_one_iff_eq h.ne']
        linarith⟩ (i := i) (by simp)
    refine ⟨((k, t), ⟨_, hr⟩), Subtype.ext (funext fun j => ?_)⟩
    have hj : (x.1 j - x.1 i) / (1 - 3 * x.1 i) = sideCoord k t j :=
      congrArg (fun z : stdSimplex ℝ (Fin 3) => z.1 j) hk
    show (1 - (1 - 3 * x.1 i)) / 3 + (1 - 3 * x.1 i) * sideCoord k t j = x.1 j
    rw [← hj, mul_div_cancel₀ _ h.ne']
    ring

theorem surjective_ray : Function.Surjective ray := by
  rintro ⟨z, hz⟩
  rw [mem_closedBall_zero_iff] at hz
  rcases eq_or_ne z 0 with rfl | h
  · exact ⟨((0, 0), 0), Subtype.ext (by simp [ray])⟩
  · have h' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    have h1 : ‖z / ‖z‖‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
    obtain ⟨k, t, hk⟩ := exists_edge_eq (m := 3) (by norm_num)
      (z := ⟨z / ‖z‖, mem_closedBall_zero_iff.2 h1.le⟩) h1
    refine ⟨((k, t), ⟨‖z‖, norm_nonneg _, hz⟩), Subtype.ext ?_⟩
    show ((‖z‖ : ℝ) : ℂ) * (edge k t : ℂ) = z
    rw [← hk, mul_div_cancel₀ _ h']

instance : CompactSpace (stdSimplex ℝ (Fin 3)) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 3))

/-- The homeomorphism of the standard triangle onto the closed disc that runs through each side at
constant speed. -/
def toDisc : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1 :=
  (IsQuotientMap.of_compact_t2 continuous_spoke surjective_spoke).homeomorphOfKerEq
    (IsQuotientMap.of_compact_t2 continuous_ray surjective_ray) spoke_eq_iff

theorem toDisc_side (k : Fin 3) (t : I) : toDisc (side k t) = edge k t := by
  have h := IsQuotientMap.homeomorphOfKerEq_apply
    (IsQuotientMap.of_compact_t2 continuous_spoke surjective_spoke)
    (IsQuotientMap.of_compact_t2 continuous_ray surjective_ray) spoke_eq_iff ((k, t), 1)
  rw [show spoke ((k, t), 1) = side k t from Subtype.ext (funext fun i => by
    simp [spoke, side]), show ray ((k, t), 1) = edge k t from Subtype.ext (by simp [ray])] at h
  exact h

end RefinedNotions.TriangleDisc
