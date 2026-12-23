/-
Loops that switch between the doubled lines of a spine at its marks.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.Marks

/-!
# Switched loops

A point near a vertical line of rectilinear spine data, off it, has a column: the offset line on
its side, and for a line through a vertex also on its side of the vertex
(`Knot.SpineModel.IsColumn`); a point near a horizontal line has a row
(`Knot.SpineModel.IsRow`).  A loop is *switched* if it has columns above the plane and rows below,
moves there across the other coordinate, and crosses the plane once at every mark, upwards at the
marks that begin vertical parts and downwards at the others (`Knot.SpineModel.IsSwitched`).

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Real ContDiff

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {d : SpineData} {r : ℕ → Rail} {η : ℝ}

open scoped Classical in
/-- The number `A` is the column of the point `P`. -/
def IsColumn (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (P : EuclideanSpace ℝ (Fin 3))
    (A : ℝ) : Prop :=
  ∃ k < 2 * g, ∃ q, |P 0 - (r k).X q| < η ∧ P 0 ≠ (r k).X q ∧
    (HasVertexV r k q → P 1 ≠ d.p (k - 1) 1) ∧
    A = (r k).X q + η * offsetX (HasVertexV r k q) (decide ((r k).X q < P 0))
      (decide (d.p (k - 1) 1 < P 1))

open scoped Classical in
/-- The number `B` is the row of the point `P`. -/
def IsRow (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ) (P : EuclideanSpace ℝ (Fin 3))
    (B : ℝ) : Prop :=
  ∃ k < 2 * g, ∃ q, |P 1 - (r k).Y q| < η ∧ P 1 ≠ (r k).Y q ∧
    (HasVertexH g r k q → P 0 ≠ d.p k 0) ∧
    B = (r k).Y q + η * offsetY (HasVertexH g r k q) (decide (d.p k 0 < P 0))
      (decide ((r k).Y q < P 1))

/-- The loop `P` runs along the doubled lines and switches exactly at the marks. -/
structure IsSwitched (g : ℕ) (d : SpineData) (r : ℕ → Rail) (η : ℝ)
    (P : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ P
  periodic : Function.Periodic P (2 * π)
  column : ∀ θ, 0 ≤ P θ 2 → ∃ A, IsColumn g d r η (P θ) A
  row : ∀ θ, P θ 2 ≤ 0 → ∃ B, IsRow g d r η (P θ) B
  deriv_one : ∀ θ, 0 < P θ 2 → deriv P θ 1 ≠ 0
  deriv_zero : ∀ θ, P θ 2 < 0 → deriv P θ 0 ≠ 0
  switch : ∀ θ, P θ 2 = 0 → ∃ M : ℝ × ℝ, IsColumn g d r η (P θ) M.1 ∧ IsRow g d r η (P θ) M.2 ∧
    (0 < deriv P θ 2 ∧ M ∈ xMarks g d r η ∨ deriv P θ 2 < 0 ∧ M ∈ oMarks g d r η)
  exists_x : ∀ M ∈ xMarks g d r η, ∃ θ, P θ 2 = 0 ∧ 0 < deriv P θ 2 ∧
    IsColumn g d r η (P θ) M.1 ∧ IsRow g d r η (P θ) M.2
  exists_o : ∀ M ∈ oMarks g d r η, ∃ θ, P θ 2 = 0 ∧ deriv P θ 2 < 0 ∧
    IsColumn g d r η (P θ) M.1 ∧ IsRow g d r η (P θ) M.2
  inj : ∀ θ φ, ∀ M : ℝ × ℝ, P θ 2 = 0 → P φ 2 = 0 → IsColumn g d r η (P θ) M.1 →
    IsRow g d r η (P θ) M.2 → IsColumn g d r η (P φ) M.1 → IsRow g d r η (P φ) M.2 →
    ∃ n : ℤ, θ = φ + n * (2 * π)

variable {a : ℕ → ℝ} {δ : ℝ}

/-- Two vertical lines closer than twice the gap are one line, of one circle. -/
theorem IsGap.eq_of_X_near (hη : IsGap g r η) (h : IsRectilinear g a δ d r) {k j : ℕ}
    (hk : k < 2 * g) (hj : j < 2 * g) {q q' : ℤ} (hd : |(r k).X q - (r j).X q'| < 8 * η) :
    k = j ∧ ((r k).m : ℤ) ∣ q - q' ∧ (r k).X q = (r j).X q' := by
  have e : (r k).X q = (r j).X q' := by_contra fun hne =>
    absurd (hη.gap_X k hk j hj q q' hne) (not_le.2 hd)
  exact ⟨(h.inj_X k hk j hj q q' e).1, (h.inj_X k hk j hj q q' e).2, e⟩

/-- Two horizontal lines closer than twice the gap are one line, of one circle. -/
theorem IsGap.eq_of_Y_near (hη : IsGap g r η) (h : IsRectilinear g a δ d r) {k j : ℕ}
    (hk : k < 2 * g) (hj : j < 2 * g) {q q' : ℤ} (hd : |(r k).Y q - (r j).Y q'| < 8 * η) :
    k = j ∧ ((r k).m : ℤ) ∣ q - q' ∧ (r k).Y q = (r j).Y q' := by
  have e : (r k).Y q = (r j).Y q' := by_contra fun hne =>
    absurd (hη.gap_Y k hk j hj q q' hne) (not_le.2 hd)
  exact ⟨(h.inj_Y k hk j hj q q' e).1, (h.inj_Y k hk j hj q q' e).2, e⟩

/-- Passing a vertex is periodic in the number of the vertical interval. -/
theorem IsRectilinear.hasVertexV_congr (h : IsRectilinear g a δ d r) {k : ℕ} (hk : k < 2 * g)
    {q q' : ℤ} (hd : ((r k).m : ℤ) ∣ q - q') : HasVertexV r k q ↔ HasVertexV r k q' := by
  suffices key : ∀ {q q' : ℤ}, ((r k).m : ℤ) ∣ q - q' → HasVertexV r k q → HasVertexV r k q' from
    ⟨key hd, key (dvd_sub_comm.1 hd)⟩
  rintro q q' ⟨c, hc⟩ ⟨h0, n, hn1, hn2⟩
  refine ⟨h0, n - c, ?_⟩
  have e1 := (h.rail k hk).period_int (2 * q') c
  have e2 := (h.rail k hk).period_int (2 * q' + 1) c
  rw [show 2 * q' + c * (2 * (r k).m) = 2 * q by linarith] at e1
  rw [show 2 * q' + 1 + c * (2 * (r k).m) = 2 * q + 1 by linarith] at e2
  push_cast
  constructor <;> linarith

/-- Passing a vertex is periodic in the number of the horizontal interval. -/
theorem IsRectilinear.hasVertexH_congr (h : IsRectilinear g a δ d r) {k : ℕ} (hk : k < 2 * g)
    {q q' : ℤ} (hd : ((r k).m : ℤ) ∣ q - q') : HasVertexH g r k q ↔ HasVertexH g r k q' := by
  suffices key : ∀ {q q' : ℤ}, ((r k).m : ℤ) ∣ q - q' → HasVertexH g r k q →
      HasVertexH g r k q' from ⟨key hd, key (dvd_sub_comm.1 hd)⟩
  rintro q q' ⟨c, hc⟩ ⟨h0, n, hn1, hn2⟩
  refine ⟨h0, n - c, ?_⟩
  have e1 := (h.rail k hk).period_int (2 * q' + 1) c
  have e2 := (h.rail k hk).period_int (2 * q' + 2) c
  rw [show 2 * q' + 1 + c * (2 * (r k).m) = 2 * q + 1 by linarith] at e1
  rw [show 2 * q' + 2 + c * (2 * (r k).m) = 2 * q + 2 by linarith] at e2
  push_cast
  constructor <;> linarith

/-- A point has at most one column. -/
theorem IsColumn.unique (hη : IsGap g r η) (h : IsRectilinear g a δ d r)
    {P : EuclideanSpace ℝ (Fin 3)} {A A' : ℝ} (hA : IsColumn g d r η P A)
    (hA' : IsColumn g d r η P A') : A = A' := by
  obtain ⟨k, hk, q, h1, -, -, rfl⟩ := hA
  obtain ⟨j, hj, q', h1', -, -, rfl⟩ := hA'
  obtain ⟨rfl, hd, e⟩ := hη.eq_of_X_near h hk hj (q := q) (q' := q')
    (by linarith [abs_sub_le ((r k).X q) (P 0) ((r j).X q'), abs_sub_comm ((r k).X q) (P 0),
      hη.pos])
  rw [e, propext (h.hasVertexV_congr hk hd)]

/-- A point has at most one row. -/
theorem IsRow.unique (hη : IsGap g r η) (h : IsRectilinear g a δ d r)
    {P : EuclideanSpace ℝ (Fin 3)} {B B' : ℝ} (hB : IsRow g d r η P B)
    (hB' : IsRow g d r η P B') : B = B' := by
  obtain ⟨k, hk, q, h1, -, -, rfl⟩ := hB
  obtain ⟨j, hj, q', h1', -, -, rfl⟩ := hB'
  obtain ⟨rfl, hd, e⟩ := hη.eq_of_Y_near h hk hj (q := q) (q' := q')
    (by linarith [abs_sub_le ((r k).Y q) (P 1) ((r j).Y q'), abs_sub_comm ((r k).Y q) (P 1),
      hη.pos])
  rw [e, propext (h.hasVertexH_congr hk hd)]

/-- The lines of a vertex: a vertical one of the circle after it and a horizontal one of the
circle before it, both through it. -/
theorem IsRectilinear.exists_vertex_lines (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) {k : ℕ} (hk : k + 1 < 2 * g) :
    ∃ qV qH : ℤ, HasVertexV r (k + 1) qV ∧ HasVertexH g r k qH ∧
      (0 : ℝ) ∈ Ioo ((r (k + 1)).τ (2 * qV)) ((r (k + 1)).τ (2 * qV + 1)) ∧
      π ∈ Ioo ((r k).τ (2 * qH + 1)) ((r k).τ (2 * qH + 2)) ∧
      d.c (k + 1) 0 = d.p k ∧ d.c k π = d.p k ∧
      (r (k + 1)).X qV = d.p k 0 ∧ (r k).Y qH = d.p k 1 := by
  have e0 : (loopX a (k + 1) (0 : ℝ)).re = a (k + 1) := by
    rw [loopX_ofReal, Complex.ofReal_re, Real.cos_zero, mid, rad]; ring
  have e1 : (loopX a k (π : ℝ)).re = a (k + 1) := by
    rw [loopX_ofReal, Complex.ofReal_re, Real.cos_pi, mid, rad]; ring
  have h0 : |(loopX a (k + 1) (0 : ℝ)).re - a (k + 1)| ≤ δ := by
    rw [e0, sub_self, abs_zero]; exact hδ.1.le
  have h1 : |(loopX a k (π : ℝ)).re - a (k + 1)| ≤ δ := by
    rw [e1, sub_self, abs_zero]; exact hδ.1.le
  obtain ⟨qV, hV⟩ := h.window_snd k hk 0 h0
  obtain ⟨qH, hH⟩ := h.window_fst k hk π h1
  have hv : ∀ j, vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k (((a j : ℝ) : ℂ), 0) = d.p k :=
    fun j => by simp [vertexMap, vertexCoord]
  have c0 : d.c (k + 1) 0 = d.p k := by
    rw [← (h.data.compat_snd k hk 0 h0).1]
    have e : loop g a (k + 1) ((0 : ℝ) : ℂ) = (((a (k + 1) : ℝ) : ℂ), 0) := by
      refine Prod.ext ?_ (by simp [loop])
      show loopX a (k + 1) _ = _
      exact Complex.ext (by rw [e0, Complex.ofReal_re]) (by rw [loopX_ofReal]; simp)
    rw [e, hv]
  have c1 : d.c k π = d.p k := by
    rw [← (h.data.compat_fst k hk π h1).1]
    have e : loop g a k ((π : ℝ) : ℂ) = (((a (k + 1) : ℝ) : ℂ), 0) := by
      refine Prod.ext ?_ (by simp [loop])
      show loopX a k _ = _
      exact Complex.ext (by rw [e1, Complex.ofReal_re]) (by rw [loopX_ofReal]; simp)
    rw [e, hv]
  refine ⟨qV, qH, ⟨Nat.succ_pos k, 0, by simpa using hV⟩, ⟨hk, 0, by simpa using hH⟩, hV, hH,
    c0, c1, ?_, ?_⟩
  · rw [← c0, (h.rail (k + 1) hk).vertical qV 0 (Ioo_subset_Icc_self hV)]
  · rw [← c1, (h.rail k (by omega)).horizontal qH π (Ioo_subset_Icc_self hH)]

end Knot.SpineModel

end
