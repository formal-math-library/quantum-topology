/-
A triangle between three lines of the plane.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.Links2.Domains.AffineChart

/-!
# A triangle as a region

The two coordinate axes of the complex plane and the line through `1` and `i` bound a triangle.

## Main results

* `Published2.Domains.exists_chart_triangle`: the lines cross at the corners of the triangle.
* `Published2.Domains.triangleDomain_eq_of_mem`: the triangle is a region.
-/

noncomputable section

open Set Filter Topology Complex

open FloerAnalysis (quadrantPoint)

namespace Published2.Domains

/-- The barycentric coordinates of the plane for the triangle with the corners `0`, `i` and `1`: the
coordinate of index `j` vanishes on the side from the corner of index `j` to the next. -/
def triangleForm : Fin 3 → ℂ → ℝ := ![fun z => z.re, fun z => 1 - z.re - z.im, fun z => z.im]

/-- The lines through the sides of the triangle, clockwise: the imaginary axis from `0` to `i`, the
line from `i` to `1`, and the real axis from `1` to `0`. -/
def triangleLine (j : Fin 3) : Set ℂ := {z | triangleForm j z = 0}

/-- The corners of the triangle, clockwise. -/
def triangleCorner : Fin 3 → ℂ := ![0, I, 1]

open Classical in
/-- The two-chain that consists of the open triangle. -/
def triangleDomain (z : ℂ) : ℤ := if ∀ j, 0 < triangleForm j z then 1 else 0

theorem mem_other_lines {j : Fin 3} {z : ℂ} :
    z ∈ ⋃ l ∈ {l | l ≠ j}, triangleLine l ↔
      triangleForm (j + 1) z = 0 ∨ triangleForm (j + 2) z = 0 := by
  have h : ∀ l, l ≠ j ↔ l = j + 1 ∨ l = j + 2 := by decide +revert
  simp [triangleLine, h]

theorem triangleCorner_cases (j : Fin 3) :
    (triangleCorner j = 0 ∧ triangleCorner (j + 1) = I ∧ triangleCorner (j + 2) = 1) ∨
      (triangleCorner j = I ∧ triangleCorner (j + 1) = 1 ∧ triangleCorner (j + 2) = 0) ∨
      (triangleCorner j = 1 ∧ triangleCorner (j + 1) = 0 ∧ triangleCorner (j + 2) = I) := by
  fin_cases j
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl, rfl⟩)

theorem triangleForm_corner (j l : Fin 3) :
    triangleForm j (triangleCorner l) = if l = j + 2 then 1 else 0 := by
  fin_cases j <;> fin_cases l <;> simp [triangleForm, triangleCorner]

/-- The corners at the ends of a side lie on another side. -/
theorem ne_triangleCorner {j : Fin 3} {p : ℂ}
    (hp : p ∉ triangleLine j ∩ ⋃ l ∈ {l | l ≠ j}, triangleLine l) :
    p ≠ triangleCorner j ∧ p ≠ triangleCorner (j + 1) := by
  have hj : ∀ j : Fin 3, j ≠ j + 2 ∧ j ≠ j + 2 + 2 ∧ j + 1 ≠ j + 2 ∧ j + 1 ≠ j + 1 + 2 := by decide
  obtain ⟨h1, h2, h3, h4⟩ := hj j
  rw [mem_inter_iff, mem_other_lines, triangleLine, mem_ofPred] at hp
  constructor
  · rintro rfl
    exact hp ⟨by rw [triangleForm_corner, if_neg h1], .inr (by rw [triangleForm_corner, if_neg h2])⟩
  · rintro rfl
    exact hp ⟨by rw [triangleForm_corner, if_neg h3], .inl (by rw [triangleForm_corner, if_neg h4])⟩

/-- A barycentric coordinate in affine coordinates around a point. -/
theorem triangleForm_combination (j : Fin 3) (p a b : ℂ) (s t : ℝ) :
    triangleForm j (p + (s * ((a - p) / 2) + t * ((b - p) / 2))) =
      (1 - s / 2 - t / 2) * triangleForm j p + s / 2 * triangleForm j a +
        t / 2 * triangleForm j b := by
  fin_cases j <;> simp [triangleForm] <;> ring

theorem triangleDomain_eq (j : Fin 3) (z : ℂ) : triangleDomain z =
    if 0 < triangleForm j z ∧ 0 < triangleForm (j + 1) z ∧ 0 < triangleForm (j + 2) z then 1
      else 0 := by
  have : (∀ l, 0 < triangleForm l z) ↔
      0 < triangleForm j z ∧ 0 < triangleForm (j + 1) z ∧ 0 < triangleForm (j + 2) z := by
    refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h, h', h''⟩ l => ?_⟩
    have : ∀ j l : Fin 3, l = j ∨ l = j + 1 ∨ l = j + 2 := by decide
    rcases this j l with rfl | rfl | rfl <;> assumption
  rw [triangleDomain]
  simp only [this]

/-- The open triangle does not meet the lines. -/
theorem triangleDomain_eq_zero {p : ℂ} (hp : p ∈ ⋃ j, triangleLine j) : triangleDomain p = 0 :=
  let ⟨j, hj⟩ := mem_iUnion.1 hp
  if_neg fun h => (h j).ne' hj

/-- The triangle is a region of the plane cut along the three lines. -/
theorem triangleDomain_eq_of_mem {p q : ℂ} (hp : p ∉ ⋃ j, triangleLine j)
    (hq : q ∈ connectedComponentIn (⋃ j, triangleLine j)ᶜ p) : triangleDomain q =
      triangleDomain p := by
  have hcont : ContinuousOn triangleDomain (⋃ j, triangleLine j)ᶜ := by
    intro z hz
    have hj : ∀ᶠ w in 𝓝 z, ∀ j, 0 < triangleForm j w ↔ 0 < triangleForm j z := by
      refine eventually_all.2 fun j => ?_
      have hc : Continuous (triangleForm j) := by
        fin_cases j
        · exact continuous_re
        · exact (continuous_const.sub continuous_re).sub continuous_im
        · exact continuous_im
      rcases lt_or_gt_of_ne fun h : triangleForm j z = 0 => hz (mem_iUnion.2 ⟨j, h⟩) with h | h
      · filter_upwards [hc.continuousAt.eventually_lt_const h] with w hw
        exact iff_of_false hw.not_gt h.not_gt
      · filter_upwards [hc.continuousAt.eventually_const_lt h] with w hw
        exact iff_of_true hw h
    have hloc : ∀ᶠ w in 𝓝 z, triangleDomain z = triangleDomain w := by
      filter_upwards [hj] with w hw
      simp only [triangleDomain, hw]
    exact (continuousAt_const.congr hloc).continuousWithinAt
  exact (isPreconnected_connectedComponentIn.constant (hcont.mono (connectedComponentIn_subset _ _))
    hq (mem_connectedComponentIn hp))

/-- The lines cross at the corners of the triangle, in charts that keep the orientation.  The
alternating sum of the coefficients of the triangle around a corner tells the end of a side from its
start. -/
theorem exists_chart_triangle {j : Fin 3} {p : ℂ}
    (hp : p ∈ triangleLine j ∩ ⋃ l ∈ {l | l ≠ j}, triangleLine l) :
    ∃ χ, Manifold3.IsCrossingChart univ (triangleLine j) (⋃ l ∈ {l | l ≠ j}, triangleLine l) p χ ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (χ.symm z : ℂ)) L 0 ∧ 0 < L.det) ∧
      triangleDomain (quadrantPoint χ 1) + triangleDomain (quadrantPoint χ 3) -
          triangleDomain (quadrantPoint χ 0) - triangleDomain (quadrantPoint χ 2) =
        (if p = triangleCorner j then 1 else 0) - (if p = triangleCorner (j + 1) then 1 else 0) :=
          by
  have hj : ∀ j : Fin 3, j + 1 + 2 = j ∧ j + 2 + 2 = j + 1 := by decide
  obtain ⟨h12, h22⟩ := hj j
  have hne : ∀ j : Fin 3, j ≠ j + 2 ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 ∧ j + 2 ≠ j + 1 ∧ j + 1 ≠ j ∧
      j ≠ j + 1 := by decide
  obtain ⟨n02, n20, n12, n21, n10, n01⟩ := hne j
  have hcor : triangleCorner (j + 1) ≠ triangleCorner j := by
    rcases triangleCorner_cases j with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      rw [h0, h1] <;> simp [Complex.ext_iff]
  have hz : ∀ j : Fin 3, ∀ z : ℂ, triangleForm j z = 0 → triangleForm (j + 2) z = 0 →
      z = triangleCorner j := fun j z h h' => by
    rw [Complex.ext_iff]
    fin_cases j <;> (simp [triangleForm] at h h'; constructor) <;> simp [triangleCorner] <;>
      linarith
  rw [mem_inter_iff, mem_other_lines] at hp
  rcases hp with ⟨hp, hp' | hp'⟩
  · -- the corner at the start of the side
    obtain rfl : p = triangleCorner (j + 1) := hz (j + 1) p hp' (h12.symm ▸ hp)
    set u := (triangleCorner j - triangleCorner (j + 1)) / 2 with hu
    set v := (triangleCorner (j + 2) - triangleCorner (j + 1)) / 2 with hv
    have hd : 0 < u.re * v.im - v.re * u.im := by
      rcases triangleCorner_cases j with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        rw [hu, hv, h0, h1, h2] <;> norm_num
    obtain ⟨χ, hχ, ⟨L, hL, hd'⟩, q0, q1, q2, q3⟩ := exists_affineChart (A := triangleLine j)
      (B := ⋃ l ∈ {l | l ≠ j}, triangleLine l) (p := triangleCorner (j + 1)) hd.ne'
        fun s t hs ht => by
        rw [mem_other_lines, triangleLine, mem_ofPred, triangleForm_combination,
          triangleForm_combination, triangleForm_combination]
        simp only [triangleForm_corner, h12, h22, n02, n20, n12, n21, n10, n01, if_true, if_false]
        rw [abs_lt] at hs ht
        constructor
        · constructor <;> intro h <;> linarith
        · exact ⟨fun h => h.elim (by intro; linarith) (by intro; linarith), fun h =>
          .inl (by linarith)⟩
    refine ⟨χ, hχ, ⟨L, hL, hd' ▸ hd⟩, ?_⟩
    rw [q0, q1, q2, q3, if_neg hcor, if_pos rfl]
    simp only [triangleDomain_eq j, hu, hv, triangleForm_combination, triangleForm_corner, h12, h22,
      n02, n20, n12, n21, n10, n01, if_true, if_false]
    norm_num
  · -- the corner at the end of the side
    obtain rfl : p = triangleCorner j := hz j p hp hp'
    set u := (triangleCorner (j + 1) - triangleCorner j) / 2 with hu
    set v := (2 * triangleCorner j - triangleCorner (j + 2) - triangleCorner j) / 2 with hv
    have hv' : ∀ l, triangleForm l (2 * triangleCorner j - triangleCorner (j + 2)) =
        2 * triangleForm l (triangleCorner j) - triangleForm l (triangleCorner (j + 2)) := fun l =>
          by
      fin_cases l <;> simp [triangleForm]
      ring
    have hd : 0 < u.re * v.im - v.re * u.im := by
      rcases triangleCorner_cases j with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        rw [hu, hv, h0, h1, h2] <;> norm_num
    obtain ⟨χ, hχ, ⟨L, hL, hd'⟩, q0, q1, q2, q3⟩ := exists_affineChart (A := triangleLine j)
      (B := ⋃ l ∈ {l | l ≠ j}, triangleLine l) (p := triangleCorner j) hd.ne'
        fun s t hs ht => by
        rw [mem_other_lines, triangleLine, mem_ofPred, triangleForm_combination,
          triangleForm_combination, triangleForm_combination]
        simp only [hv', triangleForm_corner, h12, h22, n02, n20, n12, n21, n10, n01, if_true,
          if_false]
        rw [abs_lt] at hs ht
        constructor
        · constructor <;> intro h <;> linarith
        · exact ⟨fun h => h.elim (by intro; linarith) (by intro; linarith), fun h =>
          .inr (by linarith)⟩
    refine ⟨χ, hχ, ⟨L, hL, hd' ▸ hd⟩, ?_⟩
    rw [q0, q1, q2, q3, if_neg hcor.symm, if_pos rfl]
    simp only [triangleDomain_eq j, hu, hv, hv', triangleForm_combination, triangleForm_corner, h12,
      h22, n02, n20, n12, n21, n10, n01, if_true, if_false]
    norm_num

end Published2.Domains
