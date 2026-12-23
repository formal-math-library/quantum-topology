/-
The unit parts of the models of a simple polyhedron as graphs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ModelStrata
import Canon.Lemmas.Links2.SimpleLink.ArcDrawing

/-!
# The models of the points of a simple polyhedron as cones on drawn graphs

The three models of the points of a simple polyhedron are cones on graphs that are drawn with arcs:
on two or three arcs with the same ends, and on the edges of a tetrahedron.

## Main results

* `Published2.Links.SpineComplex.exists_drawing_disc`, `exists_drawing_tripleLine`,
  `exists_drawing_vertexCone`: the unit parts of the models.
-/

noncomputable section

open Set Metric SpineModel SpinePointKinds TetrahedralCone
open Canon.GluingSpines Canon.Ends

namespace Published2.Links.SpineComplex

/-! ### Two or three arcs with the same ends -/

/-- The distance along the axis on an arc that leaves it, runs beside it and comes back. -/
def along (u : ℝ) : ℝ := max (-1) (min 1 (2 * u))

/-- The distance from the axis on such an arc. -/
def beside (u : ℝ) : ℝ := min 1 (2 - 2 * |u|)

theorem beside_nonneg {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : 0 ≤ beside u :=
  le_min zero_le_one (by linarith [abs_le.2 hu])

/-- The arc is at unit distance. -/
theorem max_along_beside (u : ℝ) : max |along u| (beside u) = 1 := by
  have h1 : |along u| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine le_antisymm (max_le h1 (min_le_left _ _)) ?_
  rcases le_total |u| (1 / 2) with h | h
  · exact le_max_of_le_right (le_min le_rfl (by linarith))
  · refine le_max_of_le_left ?_
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at h
      rw [along, min_eq_left (by linarith), max_eq_right (by norm_num), abs_one]
    · rw [abs_of_nonpos h0] at h
      rw [along, max_eq_left ((min_le_right _ _).trans (by linarith)), abs_neg, abs_one]

/-- The two distances determine the place on the arc. -/
theorem eq_of_along_beside {u v : ℝ} (h1 : along u = along v) (h2 : beside u = beside v)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) : u = v := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  simp only [along, beside] at h1 h2
  rcases abs_cases u with ⟨e1, h3⟩ | ⟨e1, h3⟩ <;> rcases abs_cases v with ⟨e2, h4⟩ | ⟨e2, h4⟩ <;>
    rw [e1, e2] at h2 <;>
    rcases min_cases 1 (2 * u) with ⟨e3, h5⟩ | ⟨e3, h5⟩ <;>
    rcases min_cases 1 (2 * v) with ⟨e4, h6⟩ | ⟨e4, h6⟩ <;> rw [e3, e4] at h1 <;>
    grind

/-- Every pair of distances of unit size belongs to a place on the arc. -/
theorem exists_along_beside {t s : ℝ} (hs : 0 ≤ s) (h : max |t| s = 1) :
    ∃ u ∈ Icc (-1 : ℝ) 1, along u = t ∧ beside u = s := by
  have ht1 : |t| ≤ 1 := h ▸ le_max_left _ _
  have hs1 : s ≤ 1 := h ▸ le_max_right _ _
  obtain ⟨ht2, ht3⟩ := abs_le.1 ht1
  rcases eq_or_ne s 1 with rfl | hne
  · refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [along, mul_div_cancel₀ t two_ne_zero, min_eq_right ht3, max_eq_right ht2]
    · rw [beside, abs_div, abs_two]
      exact min_eq_left (by linarith)
  · have ht : |t| = 1 := by
      rcases max_choice |t| s with h' | h' <;> rw [h'] at h
      · exact h
      · exact absurd h hne
    rcases (abs_eq zero_le_one).1 ht with rfl | rfl
    · refine ⟨1 - s / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [along, min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [beside, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
        ring
    · refine ⟨-(1 - s / 2), ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [along, min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [beside, abs_neg, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
        ring

/-- Only the ends of the arc are on the axis. -/
theorem eq_of_beside_eq_zero {u : ℝ} (h : beside u = 0) : u = -1 ∨ u = 1 := by
  rw [beside] at h
  rcases min_choice (1 : ℝ) (2 - 2 * |u|) with h' | h' <;> rw [h'] at h
  · norm_num at h
  · rw [or_comm]
    exact (abs_eq zero_le_one).1 (by linarith)

/-- The arc beside the axis of the first coordinate in the direction `w`. -/
def bend (w : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ := along u • ![1, 0, 0] + beside u • w

theorem continuous_bend (w : Fin 3 → ℝ) : Continuous (bend w) := by
  unfold bend along beside
  fun_prop

theorem bend_neg_one (w : Fin 3 → ℝ) : bend w (-1) = -![1, 0, 0] := by
  simp [bend, along, beside]

theorem bend_one (w : Fin 3 → ℝ) : bend w 1 = ![1, 0, 0] := by
  simp [bend, along, beside]

/-- The two ends of the arcs. -/
def axisEnd : Fin 2 → Fin 3 → ℝ := ![-![1, 0, 0], ![1, 0, 0]]

theorem axisEnd_injective : Function.Injective axisEnd := by
  intro i j h
  have := congrFun h 0
  fin_cases i <;> fin_cases j <;> simp [axisEnd] at this ⊢ <;> norm_num at this

/-- The two directions beside the axis in the plane. -/
def side : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![0, -1, 0]]

/-- The plane coordinates of a point of an arc in the plane. -/
theorem bend_side (k : Fin 2) (u : ℝ) :
    bend (side k) u = ![along u, if k = 0 then beside u else -beside u, 0] := by
  funext l
  fin_cases k <;> fin_cases l <;> simp [bend, side]

/-- The edge of the disc model is a circle of two arcs. -/
theorem exists_drawing_disc :
    IsDrawing (fun _ : Fin 2 ↦ ((0, 1) : Fin 2 × Fin 2)) axisEnd (fun k ↦ bend (side k)) ∧
      {y ∈ discPlane | ‖y‖ = 1} = ⋃ k : Fin 2, bend (side k) '' Icc (-1) 1 := by
  have hn : ∀ (k : Fin 2) {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → ‖bend (side k) u‖ = 1 := fun k u hu ↦ by
    have hb := beside_nonneg hu
    rw [bend_side, ← max_along_beside u]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_right hb)).2 fun l ↦ ?_)
      (max_le ?_ ?_)
    · fin_cases k <;> fin_cases l <;> simp [abs_of_nonneg hb, hb]
    · exact norm_le_pi_norm (![along u, _, 0] : Fin 3 → ℝ) 0
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (![along u, _, 0] : Fin 3 → ℝ) 1)
      fin_cases k <;> simp [abs_of_nonneg hb]
  refine ⟨⟨axisEnd_injective, fun k ↦ (continuous_bend _).continuousOn, fun k u hu v hv h ↦ ?_,
    fun _ ↦ bend_neg_one _, fun _ ↦ bend_one _, fun i j hij u hu v hv h ↦ ?_⟩, ?_⟩
  · rw [bend_side, bend_side] at h
    refine eq_of_along_beside (congrFun h 0) ?_ hu hv
    have := congrFun h 1
    fin_cases k <;> simpa using this
  · rw [bend_side, bend_side] at h
    have h1 := congrFun h 1
    have hu' := beside_nonneg hu
    have hv' := beside_nonneg hv
    refine eq_of_beside_eq_zero ?_
    fin_cases i <;> fin_cases j <;> simp at hij h1 <;> linarith
  · ext y
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨hy, hy1⟩
      have hmax : max |y 0| |y 1| = 1 := by
        rw [← hy1]
        refine le_antisymm (max_le (norm_le_pi_norm y 0) (norm_le_pi_norm y 1))
          ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun l ↦ ?_)
        fin_cases l
        · exact le_max_left _ _
        · exact le_max_right _ _
        · simp [show y 2 = 0 from hy]
      obtain ⟨u, hu, h0, h1⟩ := exists_along_beside (abs_nonneg (y 1)) hmax
      refine ⟨if 0 ≤ y 1 then 0 else 1, u, hu, ?_⟩
      rw [bend_side, h0, h1]
      funext l
      fin_cases l
      · rfl
      · rcases le_or_gt 0 (y 1) with h | h
        · simp [h, abs_of_nonneg h]
        · simp [h.not_ge, abs_of_neg h]
      · exact (show y 2 = 0 from hy).symm
    · rintro ⟨k, u, hu, rfl⟩
      exact ⟨by rw [bend_side]; rfl, hn k hu⟩

/-- The edge of the triple line model is a theta graph. -/
theorem exists_drawing_tripleLine :
    IsDrawing (fun _ : Fin 3 ↦ ((0, 1) : Fin 2 × Fin 2)) axisEnd (fun k ↦ bend (wingEnd k)) ∧
      {y ∈ tripleSpace | ‖y‖ = 1} = ⋃ k : Fin 3, bend (wingEnd k) '' Icc (-1) 1 := by
  refine ⟨⟨axisEnd_injective, fun k ↦ (continuous_bend _).continuousOn, fun k u hu v hv h ↦ ?_,
    fun _ ↦ bend_neg_one _, fun _ ↦ bend_one _, fun i j hij u hu v hv h ↦ ?_⟩, ?_⟩
  · refine eq_of_along_beside ?_ ?_ hu hv
    · have := congrFun h 0
      rwa [bend, bend, apply_zero_wing, apply_zero_wing] at this
    · have := congrArg (wingCoord k) h
      rwa [bend, bend, wingCoord_wing _ (beside_nonneg hu), wingCoord_wing _ (beside_nonneg hv),
        if_pos rfl, if_pos rfl] at this
  · have := congrArg (wingCoord i) h
    rw [bend, bend, wingCoord_wing _ (beside_nonneg hu), wingCoord_wing _ (beside_nonneg hv),
      if_pos rfl, if_neg hij] at this
    exact eq_of_beside_eq_zero this
  · ext y
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨t, k, s, hs, rfl⟩, hy1⟩
      rw [norm_wing t hs] at hy1
      obtain ⟨u, hu, rfl, rfl⟩ := exists_along_beside hs hy1
      exact ⟨k, u, hu, rfl⟩
    · rintro ⟨k, u, hu, rfl⟩
      exact ⟨⟨_, k, _, beside_nonneg hu, rfl⟩,
        (norm_wing _ (beside_nonneg hu) k).trans (max_along_beside u)⟩

/-! ### The edges of a tetrahedron -/

/-- The edge of the tetrahedron between two corners. -/
def cornerEdge (i : {i : Fin 4 × Fin 4 // i.1 < i.2}) (u : ℝ) : Fin 3 → ℝ :=
  ((1 - u) / 2) • tetrahedronCorner i.1.1 + ((1 + u) / 2) • tetrahedronCorner i.1.2

/-- The edge of the vertex model is the graph of the edges of a tetrahedron. -/
theorem exists_drawing_vertexCone :
    IsDrawing (fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} ↦ i.1) tetrahedronCorner cornerEdge ∧
      {y ∈ space | ‖y‖ = 1} = ⋃ i, cornerEdge i '' Icc (-1) 1 := by
  have hc : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → 0 ≤ (1 - u) / 2 ∧ 0 ≤ (1 + u) / 2 := fun hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hw : ∀ (i : {i : Fin 4 × Fin 4 // i.1 < i.2}) {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → ∀ k,
      weight k (cornerEdge i u) =
        (if k = i.1.1 then (1 - u) / 2 else 0) + if k = i.1.2 then (1 + u) / 2 else 0 :=
    fun i u hu ↦ weight_combination i.2.ne (hc hu).1 (hc hu).2
  refine ⟨⟨fun i j h ↦ ?_, fun i ↦ ?_, fun i u hu v hv h ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i j hij u hu v hv h ↦ ?_⟩, ?_⟩
  · have := congrArg (weight i) h
    have h1 := weight_smul zero_le_one i i
    have h2 := weight_smul zero_le_one j i
    rw [one_smul] at h1 h2
    rw [h1, h2, if_pos rfl] at this
    by_contra hij
    rw [if_neg hij] at this
    exact one_ne_zero this
  · unfold cornerEdge
    fun_prop
  · have := congrArg (weight i.1.1) h
    rw [hw i hu, hw i hv, if_pos rfl, if_pos rfl, if_neg i.2.ne, if_neg i.2.ne] at this
    linarith
  · simp [cornerEdge]
  · simp [cornerEdge]
  · by_contra hne
    rw [not_or] at hne
    have h1 : 0 < (1 - u) / 2 := by linarith [lt_of_le_of_ne hu.2 hne.2]
    have h2 : 0 < (1 + u) / 2 := by linarith [lt_of_le_of_ne hu.1 (Ne.symm hne.1)]
    have hmem : ∀ k, 0 < weight k (cornerEdge j v) → k = j.1.1 ∨ k = j.1.2 := fun k hk ↦ by
      rw [hw j hv] at hk
      by_contra hk'
      rw [not_or] at hk'
      rw [if_neg hk'.1, if_neg hk'.2, add_zero] at hk
      exact hk.false
    have e1 := hmem i.1.1 (by rw [← h, hw i hu, if_pos rfl, if_neg i.2.ne, add_zero]; exact h1)
    have e2 := hmem i.1.2 (by rw [← h, hw i hu, if_pos rfl, if_neg i.2.ne', zero_add]; exact h2)
    have hi := i.2
    have hj := j.2
    refine hij (Subtype.ext (Prod.ext ?_ ?_)) <;> omega
  · ext y
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨hy, hy1⟩
      obtain ⟨i, j, hij, hi, hj, -, he⟩ := exists_eq_weight hy
      have hsum : weight i y + weight j y = 1 := by
        rw [← norm_combination hij hi hj, ← he, hy1]
      rcases lt_or_gt_of_ne hij with h | h
      · refine ⟨⟨(i, j), h⟩, weight j y - weight i y, ⟨by linarith, by linarith⟩, ?_⟩
        conv_rhs => rw [he]
        simp only [cornerEdge]
        congr 2 <;> linarith
      · refine ⟨⟨(j, i), h⟩, weight i y - weight j y, ⟨by linarith, by linarith⟩, ?_⟩
        conv_rhs => rw [he, add_comm]
        simp only [cornerEdge]
        congr 2 <;> linarith
    · rintro ⟨i, u, hu, rfl⟩
      refine ⟨⟨_, _, i.2.ne, _, _, (hc hu).1, (hc hu).2, rfl⟩, ?_⟩
      rw [cornerEdge, norm_combination i.2.ne (hc hu).1 (hc hu).2]
      ring

end Published2.Links.SpineComplex

end
