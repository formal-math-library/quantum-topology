/-
The closed triangle as a disc whose boundary circle is divided into three equal arcs.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The closed triangle as a disc

* `Published2.IdealTriangulation.exists_homeomorph_closedBall`: a homeomorphism from the closed
  triangle of barycentric coordinates onto the closed unit disc that runs along each side with
  constant speed, the sides `0`, `1`, `2` going to the three thirds of the unit circle.
-/

namespace Published2.IdealTriangulation

open Metric Real Set Surface Topology

/-- Two continuous maps from a compact space onto Hausdorff spaces that identify the same points
differ by a homeomorphism. -/
theorem exists_homeomorph_of_fibers {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {f : X → Y} {g : X → Z}
    (hf : Continuous f) (hg : Continuous g) (hfs : Function.Surjective f)
    (hgs : Function.Surjective g) (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : Y ≃ₜ Z, ∀ a, e (f a) = g a := by
  have : CompactSpace Y := hfs.compactSpace hf
  have hk : ∀ a, g (Function.surjInv hfs (f a)) = g a := fun a =>
    (h _ _).1 (Function.surjInv_eq hfs (f a))
  have hc : Continuous (g ∘ Function.surjInv hfs) := by
    refine ((hf.isClosedMap.isQuotientMap hf hfs).continuous_iff).2 ?_
    exact hg.congr fun a => (hk a).symm
  have hb : Function.Bijective (g ∘ Function.surjInv hfs) := by
    refine ⟨fun y y' hy => ?_, fun z => ?_⟩
    · rw [← Function.surjInv_eq hfs y, ← Function.surjInv_eq hfs y']
      exact (h _ _).2 hy
    · obtain ⟨a, rfl⟩ := hgs z
      exact ⟨f a, hk a⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc, hk⟩

/-- Two points of the boundary of the triangle are equal exactly when the points of the circle at
the same parameters are equal. -/
theorem sideAt_eq_iff {k l : Fin 3} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    sideAt k t = sideAt l u ↔
      Circle.exp (2 * π * ((k + t) / 3)) = Circle.exp (2 * π * ((l + u) / 3)) := by
  have hpi := pi_pos
  have h1 : Circle.exp (2 * π * ((k + t) / 3)) = Circle.exp (2 * π * ((l + u) / 3)) ↔
      ∃ m : ℤ, (k : ℝ) + t = l + u + 3 * m := by
    rw [Circle.exp_eq_exp]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
    · field_simp at h
      linarith
    · rw [h]; ring
  rw [h1]
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨u0, u1⟩ := hu
  constructor
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    fin_cases k <;> fin_cases l <;> simp [sideAt] at e0 e1 e2 ⊢ <;>
      first
      | exact ⟨0, by push_cast; linarith⟩
      | exact ⟨1, by push_cast; linarith⟩
      | exact ⟨-1, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    have hm0 : (m : ℝ) < 2 := by
      fin_cases k <;> fin_cases l <;> simp at hm <;> linarith
    have hm1 : (-2 : ℝ) < m := by
      fin_cases k <;> fin_cases l <;> simp at hm <;> linarith
    have hm2 : m = -1 ∨ m = 0 ∨ m = 1 := by
      have : m < 2 := by exact_mod_cast hm0
      have : -2 < m := by exact_mod_cast hm1
      omega
    ext i
    rcases hm2 with rfl | rfl | rfl <;> fin_cases k <;> fin_cases l <;> simp at hm <;>
      fin_cases i <;> simp [sideAt] <;> linarith

/-- The coordinates of a point of a side are at least `0`. -/
theorem sideAt_nonneg (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    0 ≤ sideAt k t i := by
  unfold sideAt
  split_ifs <;> linarith [ht.1, ht.2]

/-- The coordinates of a point of a side have the sum `1`. -/
theorem sum_sideAt (k : Fin 3) (t : ℝ) : ∑ i, sideAt k t i = 1 := by
  fin_cases k <;> simp [sideAt, Fin.sum_univ_three]

/-- The point at the parameter `r` on the segment from the barycentre of the triangle to the point
`t` of the side `k`. -/
noncomputable def conePoint (a : Σ _ : Fin 3, unitInterval × unitInterval) :
    stdSimplex ℝ (Fin 3) :=
  ⟨fun i => (1 - a.2.1) / 3 + a.2.1 * sideAt a.1 a.2.2 i, fun i =>
    add_nonneg (div_nonneg (sub_nonneg.2 a.2.1.2.2) (by norm_num))
      (mul_nonneg a.2.1.2.1 (sideAt_nonneg _ a.2.2.2 i)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sideAt]
    simp
    ring⟩

/-- The point at the parameter `r` on the radius of the disc to the point `t` of the arc `k`, a
third of the unit circle. -/
noncomputable def discPoint (a : Σ _ : Fin 3, unitInterval × unitInterval) : closedBall (0 : ℂ) 1 :=
  ⟨a.2.1 * Circle.exp (2 * π * ((a.1 + a.2.2) / 3)), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg a.2.1.2.1]
    exact a.2.1.2.2⟩

theorem continuous_conePoint : Continuous conePoint := by
  refine continuous_sigma fun k => Continuous.subtype_mk (continuous_pi fun i => ?_) _
  simp only [sideAt]
  split_ifs <;> fun_prop

theorem continuous_discPoint : Continuous discPoint := by
  refine continuous_sigma fun k => Continuous.subtype_mk ?_ _
  fun_prop

theorem conePoint_eq_iff (a b) : conePoint a = conePoint b ↔ discPoint a = discPoint b := by
  obtain ⟨k, r, t⟩ := a
  obtain ⟨l, s, u⟩ := b
  have h1 : conePoint ⟨k, r, t⟩ = conePoint ⟨l, s, u⟩ ↔
      (r : ℝ) = s ∧ ((r : ℝ) = 0 ∨ sideAt k t = sideAt l u) := by
    constructor
    · intro h
      have hi : ∀ i, (1 - r : ℝ) / 3 + r * sideAt k t i = (1 - s) / 3 + s * sideAt l u i :=
        fun i => congrFun (congrArg Subtype.val h) i
      have e1 := hi (k + 2)
      have e2 := hi (l + 2)
      rw [sideAt_add_two] at e1 e2
      have p1 := mul_nonneg s.2.1 (sideAt_nonneg l u.2 (k + 2))
      have p2 := mul_nonneg r.2.1 (sideAt_nonneg k t.2 (l + 2))
      have hrs : (r : ℝ) = s := by linarith
      refine ⟨hrs, or_iff_not_imp_left.2 fun hr => funext fun i => ?_⟩
      have := hi i
      rw [← hrs] at this
      exact mul_left_cancel₀ hr (by linarith)
    · rintro ⟨hrs, h⟩
      refine Subtype.ext (funext fun i => ?_)
      change (1 - r : ℝ) / 3 + r * sideAt k t i = (1 - s) / 3 + s * sideAt l u i
      rw [← hrs]
      rcases h with h | h
      · rw [h, zero_mul, zero_mul]
      · rw [h]
  have h2 : discPoint ⟨k, r, t⟩ = discPoint ⟨l, s, u⟩ ↔ (r : ℝ) = s ∧ ((r : ℝ) = 0 ∨
      Circle.exp (2 * π * ((k + t) / 3)) = Circle.exp (2 * π * ((l + u) / 3))) := by
    constructor
    · intro h
      have h' : ((r : ℝ) : ℂ) * Circle.exp (2 * π * ((k + t) / 3)) =
          (s : ℝ) * Circle.exp (2 * π * ((l + u) / 3)) := congrArg Subtype.val h
      have hrs : (r : ℝ) = s := by
        have := congrArg norm h'
        rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg r.2.1,
          Real.norm_of_nonneg s.2.1] at this
      refine ⟨hrs, or_iff_not_imp_left.2 fun hr => Circle.ext ?_⟩
      rw [← hrs] at h'
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) h'
    · rintro ⟨hrs, h⟩
      refine Subtype.ext ?_
      change ((r : ℝ) : ℂ) * Circle.exp (2 * π * ((k + t) / 3)) =
          (s : ℝ) * Circle.exp (2 * π * ((l + u) / 3))
      rw [← hrs]
      rcases h with h | h
      · rw [h, Complex.ofReal_zero, zero_mul, zero_mul]
      · rw [h]
  rw [h1, h2, sideAt_eq_iff t.2 u.2]

theorem surjective_conePoint : Function.Surjective conePoint := by
  intro x
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, x i ≤ x j := Finite.exists_min x
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = k + 2 := ⟨i + 1, by fin_cases i <;> rfl⟩
  have hs : x k + x (k + 1) + x (k + 2) = 1 := by
    obtain ⟨-, -, -, hs⟩ := stdSimplex_coords x
    fin_cases k <;> simp at hs ⊢ <;> linarith
  have h0 := hi k
  have h1 := hi (k + 1)
  have h2 : 0 ≤ x (k + 2) := x.2.1 _
  have hr : 1 - 3 * x (k + 2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht : (x (k + 1) - x (k + 2)) / (1 - 3 * x (k + 2)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hr.1, div_le_one_of_le₀ (by linarith) hr.1⟩
  have hrt : (1 - 3 * x (k + 2)) * ((x (k + 1) - x (k + 2)) / (1 - 3 * x (k + 2))) =
      x (k + 1) - x (k + 2) := mul_div_cancel_of_imp' fun h => by linarith
  refine ⟨⟨k, ⟨_, hr⟩, ⟨_, ht⟩⟩, Subtype.ext (fin3_ext_cyclic k ?_ ?_ ?_)⟩
  · change (1 - (1 - 3 * x (k + 2))) / 3 + (1 - 3 * x (k + 2)) * sideAt k _ k = x k
    rw [sideAt_self, mul_sub, hrt]
    linarith
  · change (1 - (1 - 3 * x (k + 2))) / 3 + (1 - 3 * x (k + 2)) * sideAt k _ (k + 1) = x (k + 1)
    rw [sideAt_add_one, hrt]
    linarith
  · change (1 - (1 - 3 * x (k + 2))) / 3 + (1 - 3 * x (k + 2)) * sideAt k _ (k + 2) = x (k + 2)
    rw [sideAt_add_two]
    linarith

theorem surjective_discPoint : Function.Surjective discPoint := by
  intro z
  have hz := mem_closedBall_zero_iff.1 z.2
  set s := Int.fract (Complex.arg z / (2 * π)) * 3 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Int.fract_nonneg _) (by norm_num)
  have hs3 : s < 3 := by linarith [Int.fract_lt_one (Complex.arg z / (2 * π))]
  refine ⟨⟨⟨⌊s⌋₊, (Nat.floor_lt hs0).2 (by exact_mod_cast hs3)⟩, ⟨‖(z : ℂ)‖, norm_nonneg _, hz⟩,
    ⟨Int.fract s, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, Subtype.ext ?_⟩
  have h1 : (⌊s⌋₊ : ℝ) + Int.fract s = s := by
    rw [natCast_floor_eq_intCast_floor hs0, Int.floor_add_fract]
  change (‖(z : ℂ)‖ : ℂ) * Circle.exp (2 * π * ((⌊s⌋₊ + Int.fract s) / 3)) = z
  have h2 : 2 * π * (s / 3) = Complex.arg z - ⌊Complex.arg z / (2 * π)⌋ * (2 * π) := by
    rw [hs, mul_div_assoc, div_self (by norm_num : (3 : ℝ) ≠ 0), Int.fract]
    field_simp
  rw [h1, h2, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- **The closed triangle is a disc.**  There is a homeomorphism from the closed triangle onto the
closed unit disc that carries the point of the side `k` at the parameter `t` to the point of the
unit circle at the angle `2 π (k + t) / 3`. -/
theorem exists_homeomorph_closedBall : ∃ e : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1,
    ∀ (k : Fin 3) (x : stdSimplex ℝ (Fin 3)), x (k + 2) = 0 →
      (e x : ℂ) = Circle.exp (2 * π * ((k + x (k + 1)) / 3)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibers continuous_conePoint continuous_discPoint
    surjective_conePoint surjective_discPoint conePoint_eq_iff
  refine ⟨e, fun k x hx => ?_⟩
  have hs : x k + x (k + 1) + x (k + 2) = 1 := by
    obtain ⟨-, -, -, hs⟩ := stdSimplex_coords x
    fin_cases k <;> simp at hs ⊢ <;> linarith
  have h0 : 0 ≤ x k := x.2.1 _
  have h1 : 0 ≤ x (k + 1) := x.2.1 _
  have hx' : conePoint ⟨k, 1, ⟨x (k + 1), h1, by linarith⟩⟩ = x := by
    refine Subtype.ext (fin3_ext_cyclic k ?_ ?_ ?_)
    · change (1 - 1 : ℝ) / 3 + 1 * sideAt k (x (k + 1)) k = x k
      rw [sideAt_self]
      linarith
    · change (1 - 1 : ℝ) / 3 + 1 * sideAt k (x (k + 1)) (k + 1) = x (k + 1)
      rw [sideAt_add_one]
      linarith
    · change (1 - 1 : ℝ) / 3 + 1 * sideAt k (x (k + 1)) (k + 2) = x (k + 2)
      rw [sideAt_add_two]
      linarith
  refine (congrArg (fun y => (e y : ℂ)) hx'.symm).trans ?_
  rw [he]
  change ((1 : ℝ) : ℂ) * Circle.exp (2 * π * ((k + x (k + 1)) / 3)) = _
  rw [Complex.ofReal_one, one_mul]

end Published2.IdealTriangulation
