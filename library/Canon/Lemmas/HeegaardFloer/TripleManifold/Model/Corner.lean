/-
Polar coordinates at the corners of a triangle.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Polar coordinates at the corners of a triangle

The parallels to the sides of the triangle `Δ` through the opposite vertices bound a large triangle,
in which `Δ` is the middle one of four triangles.  The large triangle has a corner opposite to the
vertex of `Δ` with the number `i`.  There we use as coordinates the barycentric coordinate `l` for
this vertex, which is `-1` at the corner and `0` on the side of `Δ`, and the parameter `r` in
`[0, 1]` of the ray from the corner.

## Main definitions

* `FloerAnalysis.TripleManifold.largeTriangle`: the large triangle.
* `FloerAnalysis.TripleManifold.polar i r l`: the point with these coordinates.
* `FloerAnalysis.TripleManifold.ray i t`: the parameter of the ray through `t`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- The large triangle. -/
def largeTriangle : Set ℂ := {t | ∀ i, coord i t ≤ 1}

/-- The point with the barycentric coordinate `l` for the vertex `i` on the ray with the parameter
`r` from the opposite corner. -/
def polar : Fin 3 → ℝ → ℝ → ℂ :=
  ![fun r l => ⟨1 - (1 + l) * r, 1 - (1 + l) * (1 - r)⟩, fun r l => ⟨1 - (1 + l) * (1 - r), l⟩,
    fun r l => ⟨l, 1 - (1 + l) * r⟩]

/-- The parameter of the ray through `t`. -/
def ray (i : Fin 3) (t : ℂ) : ℝ := (1 - coord (i + 2) t) / (1 + coord i t)

variable {t : ℂ}

/-! ### Barycentric coordinates -/

/-- The three numbers of the vertices, from one of them on. -/
theorem eq_or_eq_add (j i : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by decide +revert

/-- The barycentric coordinates have the sum one. -/
theorem coord_add_coord_add_coord (i : Fin 3) (t : ℂ) :
    coord i t + coord (i + 1) t + coord (i + 2) t = 1 := by
  fin_cases i <;> simp [coord] <;> ring

/-- Two of the barycentric coordinates determine the point. -/
theorem eq_of_coord_eq {t' : ℂ} (i : Fin 3) (h : coord i t = coord i t')
    (h' : coord (i + 2) t = coord (i + 2) t') : t = t' := by
  fin_cases i <;> simp [coord] at h h' <;> refine Complex.ext ?_ ?_ <;> linarith

/-- The barycentric coordinates are smooth functions. -/
theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (coord i) := by
  have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  fin_cases i
  · exact (contDiff_const.sub h1).sub h2
  · exact h2
  · exact h1

/-- On the large triangle the barycentric coordinates are at least minus one. -/
theorem neg_one_le_coord (ht : t ∈ largeTriangle) (i : Fin 3) : -1 ≤ coord i t := by
  linarith [coord_add_coord_add_coord i t, ht (i + 1), ht (i + 2)]

/-- The triangle is a part of the large triangle. -/
theorem triangle_subset_largeTriangle : triangle ⊆ largeTriangle := fun t ht i => by
  linarith [coord_add_coord_add_coord i t, ht (i + 1), ht (i + 2)]

/-- The triangle is compact. -/
theorem isCompact_triangle : IsCompact triangle := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    |>.of_isClosed_subset ?_ fun t ht => ?_
  · simp only [triangle, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (contDiff_coord i).continuous
  · have h := triangle_subset_largeTriangle ht
    exact ⟨⟨ht 2, h 2⟩, ⟨ht 1, h 1⟩⟩

/-- A point of the triangle is not on all three parallels through the vertices. -/
theorem exists_coord_mem_Ioo (ht : t ∈ triangle) : ∃ i, coord i t ∈ Ioo (-1) 1 := by
  by_cases h : coord 0 t < 1
  · exact ⟨0, by linarith [ht 0], h⟩
  · have h1 : coord 0 t + coord 1 t + coord 2 t = 1 := coord_add_coord_add_coord 0 t
    exact ⟨1, by linarith [ht 1], by linarith [ht 2]⟩

/-- The triangles at two of the corners meet in a vertex of the middle triangle. -/
theorem mem_triangle_of_coord_nonpos (ht : t ∈ largeTriangle) {i l : Fin 3} (hil : i ≠ l)
    (hi : coord i t ≤ 0) (hl : coord l t ≤ 0) : t ∈ triangle := fun m => by
  have h := coord_add_coord_add_coord i t
  have h1 := ht (i + 1)
  have h2 := ht (i + 2)
  rcases eq_or_eq_add l i with rfl | rfl | rfl
  · exact absurd rfl hil
  all_goals rcases eq_or_eq_add m i with rfl | rfl | rfl <;> linarith

/-- The vertices are the points of the triangle with one barycentric coordinate one. -/
theorem mem_vertices_iff (ht : t ∈ triangle) (i : Fin 3) :
    t ∈ vertices ↔ coord i t = 1 ∨ coord (i + 1) t = 1 ∨ coord (i + 2) t = 1 := by
  have h1 : t ∈ vertices ↔ coord 0 t = 1 ∨ coord 1 t = 1 ∨ coord 2 t = 1 := by
    have h0 : 0 ≤ 1 - t.re - t.im := ht 0
    have h2 : 0 ≤ t.re := ht 2
    have h3 : 0 ≤ t.im := ht 1
    simp only [vertices, mem_insert_iff, mem_singleton_iff, Complex.ext_iff, coord]
    simp
    constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro (h | h | h)
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr (.inl ⟨by linarith, h⟩)
      · exact .inr (.inr ⟨h, by linarith⟩)
  rw [h1]
  fin_cases i <;> simp <;> tauto

/-! ### Polar coordinates -/

/-- The first barycentric coordinate of a point with given polar coordinates. -/
theorem coord_polar (i : Fin 3) (r l : ℝ) : coord i (polar i r l) = l := by
  fin_cases i <;> simp [coord, polar]
  ring

/-- The second barycentric coordinate of a point with given polar coordinates. -/
theorem coord_polar_add_one (i : Fin 3) (r l : ℝ) :
    coord (i + 1) (polar i r l) = 1 - (1 + l) * (1 - r) := by
  fin_cases i <;> simp [coord, polar]
  ring

/-- The third barycentric coordinate of a point with given polar coordinates. -/
theorem coord_polar_add_two (i : Fin 3) (r l : ℝ) :
    coord (i + 2) (polar i r l) = 1 - (1 + l) * r := by
  fin_cases i <;> simp [coord, polar]
  ring

/-- The corner is on all rays. -/
theorem polar_neg_one (i : Fin 3) (r : ℝ) : polar i r (-1) = polar i 0 (-1) := by
  fin_cases i <;> simp [polar]

/-- The barycentric coordinates of the corners. -/
theorem coord_polar_neg_one (i l : Fin 3) :
    coord i (polar l 0 (-1)) = if i = l then -1 else 1 := by
  fin_cases i <;> fin_cases l <;> norm_num [coord, polar]

/-- The parameter of the ray through a point with given polar coordinates. -/
theorem ray_polar (i : Fin 3) (r : ℝ) {l : ℝ} (hl : -1 < l) : ray i (polar i r l) = r := by
  have : 1 + l ≠ 0 := by linarith
  rw [ray, coord_polar, coord_polar_add_two]
  field_simp
  ring

/-- A point other than the corner has polar coordinates. -/
theorem polar_ray {i : Fin 3} (ht : -1 < coord i t) : polar i (ray i t) (coord i t) = t := by
  have : 1 + coord i t ≠ 0 := by linarith
  refine eq_of_coord_eq i (coord_polar ..) ?_
  rw [coord_polar_add_two, ray]
  field_simp
  ring

/-- The rays through the large triangle have parameters in the interval. -/
theorem ray_mem_Icc (ht : t ∈ largeTriangle) (i : Fin 3) : ray i t ∈ Icc (0 : ℝ) 1 := by
  have h := neg_one_le_coord ht i
  refine ⟨div_nonneg (by linarith [ht (i + 2)]) (by linarith),
    div_le_one_of_le₀ ?_ (by linarith)⟩
  linarith [coord_add_coord_add_coord i t, ht (i + 1)]

/-- The points with polar coordinates in the interval lie in the large triangle. -/
theorem polar_mem_largeTriangle (i : Fin 3) {r l : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hl : -1 ≤ l)
    (hl' : l ≤ 1) : polar i r l ∈ largeTriangle := by
  have h1 : 0 ≤ (1 + l) * r := mul_nonneg (by linarith) hr.1
  have h2 : 0 ≤ (1 + l) * (1 - r) := mul_nonneg (by linarith) (by linarith [hr.2])
  intro j
  rcases eq_or_eq_add j i with rfl | rfl | rfl
  · rwa [coord_polar]
  · linarith [coord_polar_add_one i r l]
  · linarith [coord_polar_add_two i r l]

/-- The points with the polar coordinate zero lie on the side. -/
theorem polar_mem_side (i : Fin 3) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : polar i r 0 ∈ side i := by
  refine ⟨fun l => ?_, coord_polar i r 0⟩
  rcases eq_or_eq_add l i with rfl | rfl | rfl
  · rw [coord_polar]
  · linarith [coord_polar_add_one i r 0, hr.1]
  · linarith [coord_polar_add_two i r 0, hr.2]

/-- The points of a side are the points with the polar coordinate zero. -/
theorem polar_ray_of_mem_side {i : Fin 3} (ht : t ∈ side i) : polar i (ray i t) 0 = t := by
  simpa only [ht.2] using polar_ray (t := t) (i := i) (by simp [ht.2])

/-- The point depends smoothly on its polar coordinates. -/
theorem contDiff_polar (i : Fin 3) : ContDiff ℝ ∞ fun q : ℝ × ℝ => polar i q.1 q.2 := by
  have h (f g : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  fin_cases i <;> exact h _ _ (by fun_prop) (by fun_prop)

/-- The parameter of the ray is a smooth function off the parallel through the corner. -/
theorem contDiffAt_ray {i : Fin 3} (ht : -1 < coord i t) : ContDiffAt ℝ ∞ (ray i) t :=
  (contDiffAt_const.sub (contDiff_coord _).contDiffAt).div
    (contDiffAt_const.add (contDiff_coord i).contDiffAt) (by linarith)

/-! ### The hyperbolic tangent -/

/-- The hyperbolic tangent takes values between minus one and one. -/
theorem tanh_mem_Ioo (s : ℝ) : Real.tanh s ∈ Ioo (-1) 1 :=
  ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩

/-- The hyperbolic tangent has the sign of its argument. -/
theorem tanh_nonpos_iff {s : ℝ} : Real.tanh s ≤ 0 ↔ s ≤ 0 := by
  refine ⟨fun h => Real.artanh_tanh s ▸ Real.artanh_nonpos h, fun h => not_lt.1 fun h' => ?_⟩
  exact h.not_gt (Real.artanh_tanh s ▸ Real.artanh_pos ⟨h', Real.tanh_lt_one s⟩)

/-- The hyperbolic tangent is smooth. -/
theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact ContDiff.div Real.contDiff_sinh Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh s ^ 2) s := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  have h0 := (Real.cosh_pos s).ne'
  rw [h]
  refine ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) h0).congr_deriv ?_
  field_simp

/-- The inverse hyperbolic tangent is smooth between minus one and one. -/
theorem contDiffAt_artanh {l : ℝ} (hl : l ∈ Ioo (-1) 1) : ContDiffAt ℝ ∞ Real.artanh l := by
  have h0 : 1 - l ≠ 0 := by linarith [hl.2]
  have h : 0 < (1 + l) / (1 - l) := div_pos (by linarith [hl.1]) (by linarith [hl.2])
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => (1 + x) / (1 - x)) l :=
    (contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) h0
  exact (h1.sqrt h.ne').log (Real.sqrt_pos.2 h).ne'

end FloerAnalysis.TripleManifold
