/-
The sphere with three punctures as the plane without two points, with its pleated surface.
-/
import Canon.Hyperbolic.PleatedSurface
import Canon.Lemmas.Hyperbolic.MonogonSurface
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.PointPush.Centre

/-!
# The sphere with three punctures in the plane

The sphere with three punctures glued from two ideal triangles is homeomorphic to the plane
without the points `0` and `1`.  On the first triangle the point with barycentric coordinates
`(a, b, c)` goes to the point `z` of the closed upper half-plane with `‖z‖ = (1 - a) / (1 - c)`
and `‖z - 1‖ = (1 - b) / (1 - c)`; on the second triangle the roles of `a` and `b` are exchanged
and the image is conjugated.  The inverse is given by `(q + 1 - p : p + 1 - q : p + q - 1)`, with
`p = ‖z‖` and `q = ‖z - 1‖`.

## Main definitions and results

* `Hyperbolic.Pleated.spherePlaneHomeo`: the homeomorphism.
* `Hyperbolic.Pleated.planeTriangulation`, `planeProj`, `planeHolonomy`: the ideal triangulation
  of the plane without two points, its universal cover and the holonomy.
* `Hyperbolic.Pleated.isPleatedSurface_congr`: a pleated surface moves along a homeomorphism of
  the surface.
* `Hyperbolic.Pleated.isPleatedSurface_plane`, `realizes_plane`, `exists_planeHolonomy_comm`: the
  pleated surface, its character, and two loops with commutator of trace `18`.
-/

open Topology Set Matrix Surface Surface.PointPush Manifold Manifold.PuncturedTangentBundle
open scoped Manifold MatrixGroups

noncomputable section

universe u v w

namespace Hyperbolic

namespace Pleated

/-! ### The homeomorphism -/

/-- The exchange of the first two barycentric coordinates. -/
def idealSwap (x : idealTriangle) : idealTriangle :=
  ⟨![(x : Fin 3 → ℝ) 1, (x : Fin 3 → ℝ) 0, (x : Fin 3 → ℝ) 2], by
    obtain ⟨⟨h0, h1⟩, h2⟩ := x.2
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> simp [h0]
    · rw [Fin.sum_univ_three] at h1 ⊢
      show (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 2 = 1
      linarith
    · fin_cases i <;> simp [h2]⟩

/-- The exchange is an involution. -/
theorem idealSwap_idealSwap (x : idealTriangle) : idealSwap (idealSwap x) = x :=
  Subtype.ext (funext fun i => by fin_cases i <;> rfl)

/-- The exchange is continuous. -/
theorem continuous_idealSwap : Continuous idealSwap := by
  have hc : ∀ i, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact hc 1
  · exact hc 0
  · exact hc 2

/-- The distance from `0` of the image of a point of the first triangle. -/
def distZero (x : idealTriangle) : ℝ :=
  (1 - (x : Fin 3 → ℝ) 0) / (1 - (x : Fin 3 → ℝ) 2)

/-- The distance from `1` of the image of a point of the first triangle. -/
def distOne (x : idealTriangle) : ℝ :=
  (1 - (x : Fin 3 → ℝ) 1) / (1 - (x : Fin 3 → ℝ) 2)

/-- The abscissa of the image of a point of the first triangle. -/
def planeRe (x : idealTriangle) : ℝ :=
  (distZero x ^ 2 - distOne x ^ 2 + 1) / 2

/-- The map of the first triangle into the plane. -/
def upperPoint (x : idealTriangle) : ℂ :=
  ⟨planeRe x, √(distZero x ^ 2 - planeRe x ^ 2)⟩

/-- Facts on the coordinates of a point of the triangle. -/
theorem idealCoord_facts (x : idealTriangle) :
    0 ≤ (x : Fin 3 → ℝ) 0 ∧ 0 ≤ (x : Fin 3 → ℝ) 1 ∧ 0 ≤ (x : Fin 3 → ℝ) 2 ∧
      (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 ∧
      0 < 1 - (x : Fin 3 → ℝ) 0 ∧ 0 < 1 - (x : Fin 3 → ℝ) 1 ∧ 0 < 1 - (x : Fin 3 → ℝ) 2 := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := x.2
  rw [Fin.sum_univ_three] at h1
  have hlt : ∀ i, (x : Fin 3 → ℝ) i < 1 := fun i => by
    refine lt_of_le_of_ne ?_ (h2 i)
    have := h0 0
    have := h0 1
    have := h0 2
    fin_cases i <;> simp <;> linarith
  exact ⟨h0 0, h0 1, h0 2, h1, sub_pos.mpr (hlt 0), sub_pos.mpr (hlt 1), sub_pos.mpr (hlt 2)⟩

/-- The two distances satisfy the triangle inequalities with `1`. -/
theorem dist_triangle_facts (x : idealTriangle) :
    0 < distZero x ∧ 0 < distOne x ∧ 1 ≤ distZero x + distOne x ∧
      distZero x ≤ distOne x + 1 ∧ distOne x ≤ distZero x + 1 := by
  obtain ⟨ha, hb, hc, hs, ha', hb', hc'⟩ := idealCoord_facts x
  refine ⟨div_pos ha' hc', div_pos hb' hc', ?_, ?_, ?_⟩ <;>
    simp only [distZero, distOne]
  · rw [← add_div, le_div_iff₀ hc']
    linarith
  · rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hc']
    linarith
  · rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hc']
    linarith

/-- The square of the ordinate is not negative (Heron). -/
theorem planeRe_sq_le (x : idealTriangle) : planeRe x ^ 2 ≤ distZero x ^ 2 := by
  obtain ⟨hp, hq, h1, h2, h3⟩ := dist_triangle_facts x
  rw [planeRe, sq_le_sq, abs_of_pos hp, abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h1) hp.le,
    mul_nonneg (sub_nonneg.mpr h2) hp.le, mul_nonneg (sub_nonneg.mpr h3) hq.le,
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)]

/-- The image of a point of the first triangle has the given distances from `0` and `1`. -/
theorem norm_upperPoint (x : idealTriangle) :
    ‖upperPoint x‖ = distZero x ∧ ‖upperPoint x - 1‖ = distOne x := by
  obtain ⟨hp, hq, -, -, -⟩ := dist_triangle_facts x
  have hy : √(distZero x ^ 2 - planeRe x ^ 2) ^ 2 = distZero x ^ 2 - planeRe x ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (planeRe_sq_le x))
  constructor
  · rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) hp.le,
      Complex.normSq_apply]
    simp only [upperPoint]
    linarith [hy, sq (√(distZero x ^ 2 - planeRe x ^ 2)), sq (planeRe x)]
  · rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) hq.le,
      Complex.normSq_apply]
    simp only [upperPoint, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero]
    rw [← sq, ← sq, hy, planeRe]
    ring

/-- The image of a point of the first triangle is neither `0` nor `1`. -/
theorem upperPoint_mem (x : idealTriangle) : upperPoint x ∈ twicePuncturedPlane := by
  obtain ⟨hp, hq, -, -, -⟩ := dist_triangle_facts x
  obtain ⟨e0, e1⟩ := norm_upperPoint x
  refine mem_twicePuncturedPlane.mpr ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, norm_zero] at e0
    linarith
  · rw [h, sub_self, norm_zero] at e1
    linarith

/-- The map of the first triangle is continuous. -/
theorem continuous_upperPoint : Continuous upperPoint := by
  have hd : ∀ x : idealTriangle, 1 - (x : Fin 3 → ℝ) 2 ≠ 0 := fun x =>
    (idealCoord_facts x).2.2.2.2.2.2.ne'
  have hc : ∀ i, Continuous fun x : idealTriangle => 1 - (x : Fin 3 → ℝ) i := fun i =>
    continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)
  have h0 : Continuous distZero := (hc 0).div (hc 2) hd
  have h1 : Continuous distOne := (hc 1).div (hc 2) hd
  have h2 : Continuous planeRe := by
    unfold planeRe
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk h2 ((h0.pow 2).sub (h2.pow 2)).sqrt :
      Continuous fun x => (planeRe x, √(distZero x ^ 2 - planeRe x ^ 2)))

/-- The map of the two triangles into the plane without two points. -/
def facesToPlane (p : (_ : Fin 2) × idealTriangle) : twicePuncturedPlane :=
  if p.1 = 0 then ⟨upperPoint p.2, upperPoint_mem p.2⟩
  else ⟨starRingEnd ℂ (upperPoint (idealSwap p.2)), by
    obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.mp (upperPoint_mem (idealSwap p.2))
    refine mem_twicePuncturedPlane.mpr ⟨fun h => h0 ?_, fun h => h1 ?_⟩
    · simpa using h
    · simpa using congrArg (starRingEnd ℂ) h⟩

/-- The map of the two triangles is continuous. -/
theorem continuous_facesToPlane : Continuous facesToPlane := by
  refine continuous_sigma fun i => ?_
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  fin_cases i
  · exact continuous_upperPoint
  · exact Complex.continuous_conj.comp (continuous_upperPoint.comp continuous_idealSwap)

/-- A point of a side of the first triangle is sent to the real axis. -/
theorem upperPoint_im_eq_zero {x : idealTriangle} {k : Fin 3}
    (h : (x : Fin 3 → ℝ) (k + 2) = 0) : (upperPoint x).im = 0 := by
  obtain ⟨ha, hb, hc, hs, ha', hb', hc'⟩ := idealCoord_facts x
  show √(distZero x ^ 2 - planeRe x ^ 2) = 0
  rw [Real.sqrt_eq_zero']
  refine le_of_eq ?_
  rw [sub_eq_zero]
  have hdisj : distZero x + distOne x = 1 ∨ distZero x = distOne x + 1 ∨
      distOne x = distZero x + 1 := by
    simp only [distZero, distOne]
    fin_cases k <;> simp at h
    · left
      rw [← add_div, div_eq_one_iff_eq hc'.ne']
      linarith
    · right; left
      field_simp
      linarith
    · right; right
      field_simp
      linarith
  rw [planeRe]
  rcases hdisj with e | e | e
  · rw [show distOne x = 1 - distZero x by linarith]
    ring
  · rw [e]
    ring
  · rw [e]
    ring

/-- The sides glued by the labelling of the sphere with three punctures: a side of the first
triangle and, exchanged, the side of the second. -/
theorem sideGlued_idealSwap (x : idealTriangle) (k : Fin 3) (h : (x : Fin 3 → ℝ) (k + 2) = 0) :
    SideGlued sphereSide ⟨0, x⟩ ⟨1, idealSwap x⟩ := by
  refine ⟨k, -k, by simp, by simp [sphereSide], h, ?_⟩
  fin_cases k <;> simp at h <;> exact ⟨h, rfl, rfl⟩

/-- On every side the point of the first triangle is identified with the exchanged point of the
second. -/
theorem mk_idealSwap {x : idealTriangle} (k : Fin 3) (h : (x : Fin 3 → ℝ) (k + 2) = 0) :
    IdealRealization.mk sphereSide 0 x = IdealRealization.mk sphereSide 1 (idealSwap x) :=
  Quot.sound (sideGlued_idealSwap x k h)

/-- Glued points of the two triangles have one image. -/
theorem facesToPlane_eq_of_sideGlued {p q : (_ : Fin 2) × idealTriangle}
    (h : SideGlued sphereSide p q) : facesToPlane p = facesToPlane q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨k, l, hne, he, hk, hl, hl1, hl2⟩ := h
  obtain ⟨-, -, -, hsx, -⟩ := idealCoord_facts x
  obtain ⟨-, -, -, hsy, -⟩ := idealCoord_facts y
  have key : ∀ (x y : idealTriangle) (k : Fin 3), (x : Fin 3 → ℝ) (k + 2) = 0 →
      y = idealSwap x → facesToPlane ⟨0, x⟩ = facesToPlane ⟨1, y⟩ := by
    rintro x _ k hk rfl
    refine Subtype.ext ?_
    show upperPoint x = starRingEnd ℂ (upperPoint (idealSwap (idealSwap x)))
    rw [idealSwap_idealSwap, Complex.conj_eq_iff_im.mpr (upperPoint_im_eq_zero hk)]
  have hkl : ∀ k l : Fin 3, k = -l →
      (k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := by decide
  fin_cases f <;> fin_cases g
  · have e : k = l := by simpa [sphereSide] using he
    subst e
    exact absurd rfl hne
  · refine key x y k hk (Subtype.ext (funext fun i => ?_))
    rcases hkl k l (by simpa [sphereSide] using he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [idealSwap] at hk hl hl1 hl2 ⊢ <;> fin_cases i <;> simp <;> linarith
  · refine (key y x l hl (Subtype.ext (funext fun i => ?_))).symm
    rcases hkl l k (by simpa [sphereSide] using he.symm) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [idealSwap] at hk hl hl1 hl2 ⊢ <;> fin_cases i <;> simp <;> linarith
  · have e : k = l := by simpa [sphereSide] using he
    subst e
    exact absurd rfl hne

/-- The map of the sphere with three punctures into the plane without two points. -/
def sphereToPlane : IdealRealization sphereSide → twicePuncturedPlane :=
  Quot.lift facesToPlane fun _ _ h => facesToPlane_eq_of_sideGlued h

/-- The point of the first triangle over a point of the plane without two points, read in the
closed upper half-plane. -/
def planeCoord (z : twicePuncturedPlane) : idealTriangle :=
  ⟨![(‖(z : ℂ) - 1‖ + 1 - ‖(z : ℂ)‖) / (‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ + 1),
    (‖(z : ℂ)‖ + 1 - ‖(z : ℂ) - 1‖) / (‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ + 1),
    (‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ - 1) / (‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ + 1)], by
    obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.mp z.2
    have hp : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr h0
    have hq : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
    have t1 := norm_sub_le (z : ℂ) 1
    have t2 := norm_le_norm_add_norm_sub' (z : ℂ) 1
    have t3 := norm_sub_le (z : ℂ) ((z : ℂ) - 1)
    rw [sub_sub_cancel, norm_one] at t3
    rw [norm_one] at t1 t2
    have hd : 0 < ‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ + 1 := by linarith
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> refine div_nonneg ?_ hd.le <;> linarith
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      rw [← add_div, ← add_div, div_eq_one_iff_eq hd.ne']
      ring
    · fin_cases i <;> simp [div_eq_one_iff_eq hd.ne'] <;> intro h <;> linarith⟩

/-- The coordinates depend continuously on the point. -/
theorem continuous_planeCoord : Continuous planeCoord := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hd : ∀ z : twicePuncturedPlane, ‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ + 1 ≠ 0 := fun z =>
    ne_of_gt (by positivity)
  fin_cases i <;> exact Continuous.div (by fun_prop) (by fun_prop) hd

/-- The map of the plane without two points onto the sphere with three punctures. -/
def planeToSphere (z : twicePuncturedPlane) : IdealRealization sphereSide :=
  if 0 ≤ (z : ℂ).im then IdealRealization.mk sphereSide 0 (planeCoord z)
  else IdealRealization.mk sphereSide 1 (idealSwap (planeCoord z))

/-- A real point has its coordinates on a side. -/
theorem exists_planeCoord_eq_zero {z : twicePuncturedPlane} (h : (z : ℂ).im = 0) :
    ∃ k : Fin 3, (planeCoord z : Fin 3 → ℝ) (k + 2) = 0 := by
  have e : (z : ℂ) = ((z : ℂ).re : ℂ) := Complex.ext rfl (by simpa using h)
  have e0 : ‖(z : ℂ)‖ = |(z : ℂ).re| := by
    conv_lhs => rw [e]
    exact Complex.norm_real _
  have e1 : ‖(z : ℂ) - 1‖ = |(z : ℂ).re - 1| := by
    conv_lhs => rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.norm_real _
  rcases le_total (z : ℂ).re 0 with h0 | h0
  · refine ⟨2, ?_⟩
    show (‖(z : ℂ)‖ + 1 - ‖(z : ℂ) - 1‖) / _ = 0
    rw [e0, e1, abs_of_nonpos h0, abs_of_nonpos (by linarith), div_eq_zero_iff]
    left
    ring
  rcases le_total (z : ℂ).re 1 with h1 | h1
  · refine ⟨0, ?_⟩
    show (‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ - 1) / _ = 0
    rw [e0, e1, abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    simp
  · refine ⟨1, ?_⟩
    show (‖(z : ℂ) - 1‖ + 1 - ‖(z : ℂ)‖) / _ = 0
    rw [e0, e1, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    simp

/-- The map of the plane onto the sphere with three punctures is continuous. -/
theorem continuous_planeToSphere : Continuous planeToSphere := by
  have hmk : ∀ f, Continuous (IdealRealization.mk sphereSide f) := fun f =>
    continuous_quot_mk.comp continuous_sigmaMk
  refine continuous_if_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
    ((hmk 0).comp continuous_planeCoord).continuousOn
    ((hmk 1).comp (continuous_idealSwap.comp continuous_planeCoord)).continuousOn fun z hz => ?_
  obtain ⟨k, hk⟩ := exists_planeCoord_eq_zero hz.symm
  exact mk_idealSwap k hk

/-- The coordinates of the image of a point of the first triangle. -/
theorem planeCoord_upperPoint (x : idealTriangle) (z : twicePuncturedPlane)
    (h0 : ‖(z : ℂ)‖ = distZero x) (h1 : ‖(z : ℂ) - 1‖ = distOne x) : planeCoord z = x := by
  obtain ⟨-, -, -, hs, -, -, hc'⟩ := idealCoord_facts x
  refine Subtype.ext (funext fun i => ?_)
  have hden : distZero x + distOne x + 1 = 2 / (1 - (x : Fin 3 → ℝ) 2) := by
    simp only [distZero, distOne]
    field_simp
    linarith
  fin_cases i <;> simp only [planeCoord, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> rw [h0, h1, hden, distZero, distOne] <;>
    field_simp <;> linarith

/-- The inverse on the two triangles. -/
theorem planeToSphere_facesToPlane (p : (_ : Fin 2) × idealTriangle) :
    planeToSphere (facesToPlane p) = IdealRealization.mk sphereSide p.1 p.2 := by
  obtain ⟨f, x⟩ := p
  fin_cases f
  · have him : 0 ≤ ((facesToPlane ⟨0, x⟩ : twicePuncturedPlane) : ℂ).im :=
      Real.sqrt_nonneg (distZero x ^ 2 - planeRe x ^ 2)
    show planeToSphere (facesToPlane ⟨0, x⟩) = IdealRealization.mk sphereSide 0 x
    rw [planeToSphere, if_pos him,
      planeCoord_upperPoint x (facesToPlane ⟨0, x⟩) (norm_upperPoint x).1 (norm_upperPoint x).2]
  · have e0 : ‖((facesToPlane ⟨1, x⟩ : twicePuncturedPlane) : ℂ)‖ = distZero (idealSwap x) :=
      (Complex.norm_conj _).trans (norm_upperPoint _).1
    have e1 : ‖((facesToPlane ⟨1, x⟩ : twicePuncturedPlane) : ℂ) - 1‖ =
        distOne (idealSwap x) := by
      show ‖starRingEnd ℂ (upperPoint (idealSwap x)) - 1‖ = _
      rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, (norm_upperPoint _).2]
    have ec := planeCoord_upperPoint (idealSwap x) _ e0 e1
    show planeToSphere (facesToPlane ⟨1, x⟩) = IdealRealization.mk sphereSide 1 x
    rw [planeToSphere]
    split_ifs with him
    · have hz : ((facesToPlane ⟨1, x⟩ : twicePuncturedPlane) : ℂ).im = 0 := by
        refine le_antisymm ?_ him
        show -√(distZero (idealSwap x) ^ 2 - planeRe (idealSwap x) ^ 2) ≤ 0
        exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      obtain ⟨k, hk⟩ := exists_planeCoord_eq_zero hz
      rw [mk_idealSwap k hk, ec, idealSwap_idealSwap]
    · rw [ec, idealSwap_idealSwap]

/-- The abscissa read from the distances to `0` and `1`, and the ordinate up to sign. -/
theorem upperPoint_planeCoord (z : twicePuncturedPlane) :
    upperPoint (planeCoord z) = ⟨(z : ℂ).re, |(z : ℂ).im|⟩ := by
  have hd : ‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ + 1 ≠ 0 := ne_of_gt (by positivity)
  have e2 : 1 - (planeCoord z : Fin 3 → ℝ) 2 = 2 / (‖(z : ℂ)‖ + ‖(z : ℂ) - 1‖ + 1) := by
    simp only [planeCoord, Matrix.cons_val]
    field_simp
    ring
  have h0 : distZero (planeCoord z) = ‖(z : ℂ)‖ := by
    rw [distZero, e2]
    simp only [planeCoord, Matrix.cons_val]
    field_simp
    ring
  have h1 : distOne (planeCoord z) = ‖(z : ℂ) - 1‖ := by
    rw [distOne, e2]
    simp only [planeCoord, Matrix.cons_val]
    field_simp
    ring
  have hre : planeRe (planeCoord z) = (z : ℂ).re := by
    rw [planeRe, h0, h1, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring
  refine Complex.ext hre ?_
  show √(distZero (planeCoord z) ^ 2 - planeRe (planeCoord z) ^ 2) = |(z : ℂ).im|
  rw [h0, hre, Complex.sq_norm, Complex.normSq_apply, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

/-- **The sphere with three punctures is the plane without two points.** -/
def spherePlaneHomeo : IdealRealization sphereSide ≃ₜ twicePuncturedPlane where
  toFun := sphereToPlane
  invFun := planeToSphere
  left_inv a := by
    induction a using Quot.ind with
    | mk p => exact planeToSphere_facesToPlane p
  right_inv z := by
    rw [planeToSphere]
    split_ifs with h
    · refine Subtype.ext ((upperPoint_planeCoord z).trans (Complex.ext rfl ?_))
      exact abs_of_nonneg h
    · refine Subtype.ext ?_
      show starRingEnd ℂ (upperPoint (idealSwap (idealSwap (planeCoord z)))) = (z : ℂ)
      rw [idealSwap_idealSwap, upperPoint_planeCoord]
      refine Complex.ext rfl ?_
      show -|(z : ℂ).im| = (z : ℂ).im
      rw [abs_of_neg (not_le.mp h), neg_neg]
  continuous_toFun := continuous_quot_lift _ continuous_facesToPlane
  continuous_invFun := continuous_planeToSphere

/-! ### Moving a pleated surface along a homeomorphism of the surface -/

/-- The composite of a homeomorphism of the surface with a cover, as a continuous map. -/
abbrev congrProj {S : Type u} {S' : Type v} {X : Type w} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace X] (h : S ≃ₜ S') (p : C(X, S)) : C(X, S') :=
  (h : C(S, S')).comp p

/-- The inverse of the map of the fundamental groups of a homeomorphism. -/
def pullHom {S : Type u} {S' : Type v} [TopologicalSpace S] [TopologicalSpace S'] (h : S ≃ₜ S')
    (x₀ : S) : FundamentalGroup S' (h x₀) →* FundamentalGroup S x₀ :=
  FundamentalGroup.mapOfEq (h.symm : C(S', S)) (h.symm_apply_apply x₀)

/-- The inverse map sends the class of two paths in the composite cover to their class in the
cover. -/
theorem pullHom_deckClass {S : Type u} {S' : Type v} [TopologicalSpace S] [TopologicalSpace S']
    {X : Type w} [TopologicalSpace X] (h : S ≃ₜ S') (p : C(X, S)) {x₀' x y : X} {x₀ : S}
    (h₀ : p x₀' = x₀) (a : Path x₀' x) (b : Path x₀' y) (hxy : p x = p y) :
    pullHom h x₀ (deckClass (congrProj h p) (congrArg h h₀) a b (congrArg h hxy)) =
      deckClass p h₀ a b hxy := by
  rw [pullHom, FundamentalGroup.mapOfEq_apply]
  unfold deckClass
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs <;> exact h.symm_apply_apply _

/-- A pleated surface moves along a homeomorphism of the surface. -/
theorem isPleatedSurface_congr {S : Type u} {S' : Type v} [TopologicalSpace S]
    [TopologicalSpace S'] {X : Type w} [TopologicalSpace X] {F E : Type*}
    (T : IdealTriangulation S F E) (h : S ≃ₜ S') (p : C(X, S)) (x₀' : X) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) (f : X → UpperHalfSpace)
    (hf : IsPleatedSurface T p x₀' ρ f) :
    IsPleatedSurface (T.congr h) (congrProj h p) x₀' (ρ.comp (pullHom h x₀)) f := by
  obtain ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩ := hf
  have hpre : ∀ e, congrProj h p ⁻¹' (T.congr h).edgeSet e = p ⁻¹' T.edgeSet e := fun e => by
    rw [IdealTriangulation.congr_edgeSet]
    ext q
    exact h.injective.mem_set_image
  have hpre' : congrProj h p ⁻¹' (⋃ e, (T.congr h).edgeSet e) = p ⁻¹' ⋃ e, T.edgeSet e := by
    simp only [preimage_iUnion, hpre]
  refine ⟨hcov.homeomorph_comp h, h.surjective.comp hsurj, hsc, fun e x hx => ?_, fun x hx => ?_,
    congrArg h h₀, fun x y a b hxy => ?_⟩
  · rw [hpre] at hx ⊢
    exact hedge e x hx
  · rw [hpre'] at hx ⊢
    exact hface x hx
  · have hxy' : p x = p y := h.injective hxy
    rw [MonoidHom.comp_apply, pullHom_deckClass h p h₀ a b hxy']
    exact heq x y a b hxy'

/-! ### The pleated surface of the plane without two points -/

/-- An open subset of the plane has a global chart. -/
instance hasGlobalChart_twicePuncturedPlane : HasGlobalChart ℂ twicePuncturedPlane where
  chartAt_eq _ _ := rfl
  chartAt_source x := by
    show ((chartAt ℂ (x : ℂ)).subtypeRestr ⟨x⟩).source = Set.univ
    rw [chartAt_self_eq]
    simp

/-- The ideal triangulation of the plane without two points by the two half-planes. -/
def planeTriangulation : IdealTriangulation twicePuncturedPlane (Fin 2) (Fin 3) :=
  sphereTriangulation.congr spherePlaneHomeo

/-- The universal cover of the plane without two points by the upper half-plane. -/
def planeProj : C(UpperHalfPlane, twicePuncturedPlane) :=
  congrProj spherePlaneHomeo sphereProj

/-- The base point of the plane without two points. -/
def planeBasePoint : twicePuncturedPlane :=
  spherePlaneHomeo (sphereProj UpperHalfPlane.I)

/-- A nonzero tangent vector over the base point. -/
def planeBaseVector : PuncturedTangentBundle 𝓘(ℝ, ℂ) twicePuncturedPlane :=
  ⟨⟨planeBasePoint, (1 : ℂ)⟩, one_ne_zero (α := ℂ)⟩

/-- The plane without two points is connected: it is an image of the hyperbolic plane. -/
instance connectedSpace_twicePuncturedPlane : ConnectedSpace twicePuncturedPlane :=
  have : PathConnectedSpace (IdealRealization sphereSide) :=
    isQuotientMap_sphereProjFun.surjective.pathConnectedSpace sphereProj.continuous
  have : PathConnectedSpace twicePuncturedPlane :=
    spherePlaneHomeo.surjective.pathConnectedSpace spherePlaneHomeo.continuous
  inferInstance

/-- The spin structure of the chart. -/
def planeSpin : SpinStructureB 𝓘(ℝ, ℂ) twicePuncturedPlane planeBaseVector where
  toMonoidHom := FundamentalGroup.windingSign
    (direction 𝓘(ℝ, ℂ) twicePuncturedPlane) planeBaseVector
  map_fibreCircle _ _ _ _ hg := windingSign_direction_of_representsLoop_fibreCircle hg
  isOrientable := isOrientable_of_hasGlobalChart _ _

/-- The holonomy of the plane without two points. -/
def planeHolonomy :
    FundamentalGroup twicePuncturedPlane (proj planeBaseVector) →*
      SpecialLinearGroup (Fin 2) ℂ :=
  sphereHolonomy.comp (pullHom spherePlaneHomeo (sphereProj UpperHalfPlane.I))

/-- The upper half-plane, included in the upper half-space, is a pleated surface on the plane
without two points. -/
theorem isPleatedSurface_plane :
    IsPleatedSurface planeTriangulation planeProj UpperHalfPlane.I planeHolonomy verticalPlane :=
  isPleatedSurface_congr sphereTriangulation spherePlaneHomeo sphereProj UpperHalfPlane.I
    sphereHolonomy verticalPlane
    ⟨isCoveringMap_sphereProj, isQuotientMap_sphereProjFun.surjective, inferInstance,
      verticalPlane_edge, verticalPlane_face, rfl, fun _ _ a b h => verticalPlane_equivariant a b h⟩

/-- The character of the holonomy realizes the triangulation of the plane without two points. -/
theorem realizes_plane :
    RealizesIdealTriangulation planeTriangulation (CharacterVariety.character planeHolonomy) :=
  ⟨planeHolonomy, rfl, UpperHalfPlane, _, planeProj, UpperHalfPlane.I, verticalPlane,
    isPleatedSurface_plane⟩

/-- Every matrix of the level two group is a value of the holonomy. -/
theorem exists_planeHolonomy_eq (γ₀ : FareySet.Modular.sanov) :
    ∃ c, planeHolonomy c =
      SpecialLinearGroup.map (Int.castRingHom ℂ) (γ₀ : SpecialLinearGroup (Fin 2) ℤ) := by
  have h : sphereProj (γ₀⁻¹ • UpperHalfPlane.I) = sphereProj UpperHalfPlane.I :=
    sphereProjFun_smul γ₀⁻¹ UpperHalfPlane.I
  refine ⟨deckClass planeProj rfl
    (PathConnectedSpace.somePath UpperHalfPlane.I (γ₀⁻¹ • UpperHalfPlane.I))
    (Path.refl UpperHalfPlane.I) (congrArg spherePlaneHomeo h), ?_⟩
  refine (congrArg sphereHolonomy (pullHom_deckClass spherePlaneHomeo sphereProj rfl
    (PathConnectedSpace.somePath UpperHalfPlane.I (γ₀⁻¹ • UpperHalfPlane.I))
    (Path.refl UpperHalfPlane.I) h)).trans ?_
  refine (sphereHolonomy_fromPath _ _ h (γ₀ := γ₀⁻¹) rfl).trans ?_
  rw [inv_inv]

/-- Two loops whose commutator has trace `18`: the holonomy is irreducible. -/
theorem exists_planeHolonomy_comm :
    ∃ c d, CharacterVariety.character planeHolonomy (c * d * c⁻¹ * d⁻¹) = 18 := by
  obtain ⟨c, hc⟩ := exists_planeHolonomy_eq ⟨_, FareySet.Modular.translation_mem⟩
  obtain ⟨d, hd⟩ := exists_planeHolonomy_eq ⟨_, parabolicZero_mem⟩
  refine ⟨c, d, ?_⟩
  unfold CharacterVariety.character
  simp only [map_mul, map_inv, hc, hd, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    map_translation, map_parabolicZero, Matrix.adjugate_fin_two]
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

end Pleated

end Hyperbolic

end
