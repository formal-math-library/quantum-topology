/-
The product of a tame compression body about its loops.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Basic
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The product of a tame compression body

The product of a tame compression body meets the boundary at its bottom and the slabs and the
surface at its top only.  Over the axes it is off the slabs, and by compactness so is it over a
strip about the vertical one.

## Main results

* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.prod_eq_iff`: its fibres.
* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.prod_mem_upper_iff`: where it meets the
  handlebody.
* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.exists_width`: the strip off the slabs.
-/

open Set Metric Topology BorderedFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The turn of a point of the circle. -/
def circleTurn (u : Circle) : ℝ :=
  Complex.arg (u : ℂ) / (2 * π)

/-- The point of a turn. -/
theorem exp_circleTurn (u : Circle) : Circle.exp (2 * π * circleTurn u) = u := by
  rw [circleTurn, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0)]
  exact Circle.exp_arg u

/-- The turn of a point given by a number is that number up to an integer. -/
theorem exists_circleTurn_exp (t : ℝ) :
    ∃ i : ℤ, circleTurn (Circle.exp (2 * π * t)) = t + i := by
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_circleTurn (Circle.exp (2 * π * t)))
  exact ⟨i, mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (by linarith)⟩

/-- Two turns differ by an integer only at the same point. -/
theorem eq_of_circleTurn_eq {u v : Circle} {i : ℤ} (h : circleTurn u = circleTurn v + i) :
    u = v := by
  rw [← exp_circleTurn u, ← exp_circleTurn v]
  exact Circle.exp_eq_exp.2 ⟨i, by rw [h]; ring⟩

/-- A periodic function of the turn is continuous on the circle. -/
theorem continuous_comp_circleTurn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : ℝ × X → Y} (hF : Continuous F) (hper : ∀ (t : ℝ) (i : ℤ) x, F (t + i, x) = F (t, x)) :
    Continuous fun p : Circle × X => F (circleTurn p.1, p.2) := by
  rw [(IsOpenQuotientMap.prodMap
    ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
    (IsOpenQuotientMap.id (X := X))).isQuotientMap.continuous_iff]
  have h : ((fun p : Circle × X => F (circleTurn p.1, p.2)) ∘ Prod.map Circle.exp id) =
      fun p : ℝ × X => F (p.1 / (2 * π), p.2) := funext fun p => by
    obtain ⟨i, hi⟩ := exists_circleTurn_exp (p.1 / (2 * π))
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0)] at hi
    show F (circleTurn (Circle.exp p.1), p.2) = _
    rw [hi, hper]
  rw [h]
  exact hF.comp (by fun_prop)

/-- A point of the open square is no lattice translate of a point of an axis. -/
theorem ne_axisPoint_add {x : ℝ × ℝ} (hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (s : Fin 2) (t : ℝ) (i j : ℤ) : x ≠ axisPoint s t + ((i : ℝ), (j : ℝ)) := fun h => by
  have key : ∀ (n : ℤ) (v : ℝ), v ∈ Ioo (0 : ℝ) 1 → v = n → False := fun n v hv e => by
    rw [e] at hv
    have h1 : 0 < n := by exact_mod_cast hv.1
    have h2 : n < 1 := by exact_mod_cast hv.2
    omega
  fin_cases s
  · exact key i x.1 hx.1 (by rw [h]; simp [axisPoint])
  · exact key j x.2 hx.2 (by rw [h]; simp [axisPoint])

/-- A point of the half open square off the axes is in the open one. -/
theorem mem_square_of_notMem_axis {y : ℝ × ℝ} (hy : y ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
    (ha : ∀ s, y ∉ range (axisPoint s)) : y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  ⟨⟨hy.1.1.lt_of_ne fun h => ha 0 ⟨y.2, by simp [axisPoint, ← h, Prod.ext_iff]⟩, hy.1.2⟩,
    hy.2.1.lt_of_ne fun h => ha 1 ⟨y.1, by simp [axisPoint, ← h, Prod.ext_iff]⟩, hy.2.2⟩

namespace IsTameCompressionBody

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M}
  {a : Fin g → Circle → M} {l : Fin 2 → Circle → M}
  {e : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}
  (hB : IsTameCompressionBody bd φ C U a l e P) (hφ : IsBorderedStructure bd φ)

include hB

include hφ in
/-- Its fibres are the translates of the lattice at one height. -/
theorem prod_eq_iff {x y : ℝ × ℝ} {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hr' : r' ∈ Icc (0 : ℝ) 1) :
    P (x, r) = P (y, r') ↔ r = r' ∧ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) := by
  rw [hB.apply_eq_iff x y r hr r' hr', hφ.apply_eq_iff]

include hφ in
/-- Every point of it is over the half open unit square. -/
theorem exists_prod_fract (x : ℝ × ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ y ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, P (y, r) = P (x, r) :=
  ⟨(Int.fract x.1, Int.fract x.2),
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Int.fract_nonneg _, Int.fract_lt_one _⟩,
    (hB.prod_eq_iff hφ hr hr).2 ⟨rfl, -⌊x.1⌋, -⌊x.2⌋, by
      ext <;> simp [Int.fract, sub_eq_add_neg]⟩⟩

/-- It lies in the piece. -/
theorem prod_mem (x : ℝ × ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : P (x, r) ∈ C :=
  (hB.image_eq.subset (mem_image_of_mem P (mk_mem_prod (mem_univ x) hr))).1

/-- It meets the slabs at its top in their faces only. -/
theorem face_of_prod_eq {x : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {i : Fin g}
    {w : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1} (he : e i w = P (x, r)) :
    |(w.2 : ℝ)| = 1 ∧ r = 1 := by
  have hlt : ¬ |(w.2 : ℝ)| < 1 := fun h =>
    (hB.image_eq.subset (mem_image_of_mem P (mk_mem_prod (mem_univ x) hr))).2
      (mem_iUnion.2 ⟨i, w, h, he⟩)
  have h1 : |(w.2 : ℝ)| = 1 := le_antisymm (abs_le.2 w.2.2) (not_lt.1 hlt)
  exact ⟨h1, (hB.top_iff x r hr).1 (.inr ⟨i, w, h1, he⟩)⟩

include hφ in
/-- It meets the boundary at its bottom only. -/
theorem prod_mem_boundary_iff {x : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    P (x, r) ∈ bd ↔ r = 0 := by
  constructor
  · intro h
    rw [← hφ.range_eq] at h
    obtain ⟨y, hy⟩ := h
    rw [← hB.apply_zero] at hy
    exact ((hB.prod_eq_iff hφ ⟨le_rfl, zero_le_one⟩ hr).1 hy).1.symm
  · rintro rfl
    rw [hB.apply_zero, ← hφ.range_eq]
    exact mem_range_self x

/-- It meets the handlebody at its top outside the open faces. -/
theorem prod_mem_upper_iff {x : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    P (x, r) ∈ U ↔ r = 1 ∧ ∀ i w, e i w = P (x, r) → ‖(w.1 : ℂ)‖ = 1 := by
  refine ⟨fun h => ⟨(hB.top_iff x r hr).1 (.inl h), fun i w he =>
    (hB.slab_mem_iff i w).1 (he ▸ h)⟩, fun ⟨h1, hf⟩ => ?_⟩
  rcases (hB.top_iff x r hr).2 h1 with h | ⟨i, w, -, he⟩
  · exact h
  · exact he ▸ (hB.slab_mem_iff i w).2 (hf i w he)

/-- Over the axes it misses the slabs. -/
theorem prod_axis_notMem_slab (s : Fin 2) (t : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin g) :
    P (axisPoint s t, r) ∉ range (e i) := by
  rintro ⟨w, hw⟩
  obtain ⟨-, rfl⟩ := hB.face_of_prod_eq hr hw
  rw [hB.apply_axis] at hw
  exact disjoint_left.1 (hB.slab_loop i s) ⟨w, rfl⟩ ⟨_, hw.symm⟩

include hφ in
/-- **A strip about the vertical axis off the slabs.** -/
theorem exists_width [T2Space M] :
    ∃ c : ℝ, 0 < c ∧ 2 * c < 1 ∧ ∀ (x : ℝ × ℝ) (r : ℝ), |x.1| ≤ c → r ∈ Icc (0 : ℝ) 1 →
      ∀ i, P (x, r) ∉ range (e i) := by
  set F : Set M := ⋃ i, range (e i)
  have hF : IsClosed F := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hB.slab_isEmbedding i).1.continuous).isClosed
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set K : Set (ℝ × ℝ) := (Icc (-1) 1 ×ˢ Icc 0 1) ∩ (fun x => P (x, 1)) ⁻¹' F
  have htop : Continuous fun x : ℝ × ℝ => P (x, 1) :=
    hB.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => mk_mem_prod (mem_univ x) h1
  have hK : IsCompact (Prod.fst '' K) :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right (hF.preimage htop)).image continuous_fst
  have h0 : (0 : ℝ) ∉ Prod.fst '' K := by
    rintro ⟨⟨x, t⟩, ⟨-, hm⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hB.prod_axis_notMem_slab 0 t h1 i (by simpa [axisPoint] using hi)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨min (ε / 2) (1 / 4), lt_min (by linarith) (by norm_num),
    by linarith [min_le_right (ε / 2) (1 / 4 : ℝ)], fun x r hx hr i => ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨-, rfl⟩ := hB.face_of_prod_eq hr hw
  have hx' : x.1 ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]
  refine hball hx' ⟨(x.1, Int.fract x.2), ⟨⟨⟨?_, ?_⟩, Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩, mem_iUnion.2 ⟨i, w, hw.trans ?_⟩⟩, rfl⟩
  · linarith [(abs_le.1 (hx.trans (min_le_right _ _))).1]
  · linarith [(abs_le.1 (hx.trans (min_le_right _ _))).2]
  · exact (hB.prod_eq_iff hφ h1 h1).2 ⟨rfl, 0, ⌊x.2⌋, by ext <;> simp [Int.fract_add_floor]⟩

end IsTameCompressionBody

end FloerTheory.BorderedUniqueness

end
