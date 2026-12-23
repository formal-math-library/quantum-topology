/-
A triangulation by four tetrahedra of the exterior of a tube of the unknot.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.Surgery.UnknotFilling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A triangulated exterior of the unknot

Two triangles make an annulus.  The cones over them from a vertex `0`, in two copies, truncated
at that vertex, are glued along the annulus and along the cones over its two boundary circles:
the space is a solid torus whose boundary is made of the four truncation triangles.  It is the
exterior of the standard tube of the great circle of the 3-sphere, with the direction along the
annulus going once around the great circle.

A point of the tetrahedra has coordinates `(a, b, c)`: `(a, b)` in the square whose sides
`a = 0` and `a = 1` are glued to make the annulus, and `c ∈ [-1, 1]` the signed height towards
the vertex `0`, `±1` on the truncation triangles.

## Main results

* `triangulation`: the triangulation of the exterior of the tube.
* `meridian`: the loop of two steps along the middle of the annulus.
* `isRealization_meridianPath`: its realization `φ ↦ (0, 1, cos φ, sin φ) / √2`.
-/

noncomputable section

open Set Metric

namespace TuraevViro.UnknotExterior

/-- The tetrahedra: the sheet (`true` for the positive one) and the triangle of the square
(`true` for the one with `a ≤ b`). -/
abbrev Tet : Type := Bool × Bool

/-- The side `b` of the face `(k, i)`; `k = 0`: the annulus; `1`: the diagonal; `2`: the sides
`a = 1`, `a = 0` of the square; `3`: the boundary circles of the annulus. -/
@[reducible] def sideFun : (Fin 4 × Bool) × Bool → Tet × Fin 4
  | ((k, i), b) =>
    if k = 0 then ((b, i), 0)
    else if k = 1 then ((i, b), 2)
    else if k = 2 then ((i, b), if b then 3 else 1)
    else ((b, i), if i then 1 else 3)

/-- The face and the place of a side. -/
@[reducible] def sideInv : Tet × Fin 4 → (Fin 4 × Bool) × Bool
  | ((σ, τ), v) =>
    if v = 0 then ((0, τ), σ)
    else if v = 2 then ((1, σ), τ)
    else if (v = 3 ↔ τ) then ((2, σ), τ)
    else ((3, τ), σ)

/-- The sides of the faces. -/
@[reducible] def side : (Fin 4 × Bool) × Bool ≃ Tet × Fin 4 where
  toFun := sideFun
  invFun := sideInv
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps: only the two sides of the square are glued by other than the identity. -/
@[reducible] def perm (f : Fin 4 × Bool) : Equiv.Perm (Fin 4) where
  toFun v := if f.1 = 2 then ![0, 3, 1, 2] v else v
  invFun v := if f.1 = 2 then ![0, 2, 3, 1] v else v
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- Only the vertex `0`, the apex of the cones, is truncated. -/
abbrev ideal (_ : Tet) (v : Fin 4) : Prop := v = 0

/-- A point of one of the tetrahedra. -/
abbrev Point : Type := Σ t : Tet, truncatedTetrahedron (ideal t)

/-- The point of the glued space. -/
def mk (p : Point) : GluedSpace side perm ideal := Quot.mk _ p

/-- The barycentric coordinates are non-negative, the first at most `2 / 3`, with sum `1`. -/
theorem bounds (p : Point) :
    (∀ v, 0 ≤ p.2.1 v) ∧ p.2.1 0 ≤ 2 / 3 ∧ p.2.1 0 + p.2.1 1 + p.2.1 2 + p.2.1 3 = 1 :=
  ⟨p.2.2.1.1, p.2.2.2 0 rfl, by rw [← Fin.sum_univ_four]; exact p.2.2.1.2⟩

/-- The coordinates `(a, b, c)` of a point of a tetrahedron. -/
def coord (p : Point) : ℝ × ℝ × ℝ :=
  let hi := (p.2.1 2 + p.2.1 3) / (1 - p.2.1 0)
  let lo := p.2.1 3 / (1 - p.2.1 0)
  (if p.1.2 then lo else hi, if p.1.2 then hi else lo,
    if p.1.1 then 3 / 2 * p.2.1 0 else -(3 / 2 * p.2.1 0))

/-- The range of the coordinates. -/
def box : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1

theorem coord_mem_box (p : Point) : coord p ∈ box := by
  obtain ⟨h, h0, hs⟩ := bounds p
  have hd : 0 < 1 - p.2.1 0 := by linarith
  have a : 0 ≤ (p.2.1 2 + p.2.1 3) / (1 - p.2.1 0) ∧
      (p.2.1 2 + p.2.1 3) / (1 - p.2.1 0) ≤ 1 :=
    ⟨div_nonneg (by linarith [h 2, h 3]) hd.le, (div_le_one hd).2 (by linarith [h 1])⟩
  have b : 0 ≤ p.2.1 3 / (1 - p.2.1 0) ∧ p.2.1 3 / (1 - p.2.1 0) ≤ 1 :=
    ⟨div_nonneg (h 3) hd.le, (div_le_one hd).2 (by linarith [h 1, h 2])⟩
  obtain ⟨⟨σ, τ⟩, x⟩ := p
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coord] <;> cases σ <;> cases τ <;>
    simp only [Bool.false_eq_true, if_false, if_true] <;>
    first | exact a | exact b | exact ⟨by linarith [h 0], by linarith [h 0]⟩

/-- The barycentric coordinates with given height `u`, larger and smaller coordinate. -/
def vec (u hi lo : ℝ) : Fin 4 → ℝ :=
  ![2 * u / 3, (1 - 2 * u / 3) * (1 - hi), (1 - 2 * u / 3) * (hi - lo), (1 - 2 * u / 3) * lo]

theorem vec_mem (t : Tet) {u hi lo : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (h0 : 0 ≤ lo) (h : lo ≤ hi)
    (h1 : hi ≤ 1) : vec u hi lo ∈ truncatedTetrahedron (ideal t) := by
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · fin_cases v <;> simp [vec] <;> nlinarith
  · simp [Fin.sum_univ_four, vec]; ring
  · obtain rfl : v = 0 := hv
    simp [vec]; linarith

/-- The preferred point with given coordinates. -/
def point (q : box) : Point :=
  ⟨(decide (0 ≤ q.1.2.2), decide (q.1.1 < q.1.2.1)),
    ⟨vec |q.1.2.2| (max q.1.1 q.1.2.1) (min q.1.1 q.1.2.1),
      vec_mem _ (abs_nonneg _) (abs_le.2 q.2.2.2) (le_min q.2.1.1 q.2.2.1.1) min_le_max
        (max_le q.2.1.2 q.2.2.1.2)⟩⟩

theorem coord_point (q : box) : coord (point q) = q := by
  obtain ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩⟩ := q
  have hd : 1 - 2 * |c| / 3 ≠ 0 := by
    have : |c| ≤ 1 := abs_le.2 hc
    linarith
  simp only [coord, point, vec, Matrix.cons_val]
  have e : ∀ r s : ℝ,
      ((1 - 2 * |c| / 3) * (r - s) + (1 - 2 * |c| / 3) * s) / (1 - 2 * |c| / 3) = r := fun r s => by
    rw [← mul_add, sub_add_cancel, mul_div_cancel_left₀ _ hd]
  simp only [e, mul_div_cancel_left₀ _ hd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rcases lt_or_ge a b with h | h
    · simp [h, h.le]
    · simp [not_lt.2 h, h]
  · rcases lt_or_ge a b with h | h
    · simp [h, h.le]
    · simp [not_lt.2 h, h]
  · rcases le_or_gt 0 c with h | h
    · simp [h, abs_of_nonneg h]
    · simp [not_le.2 h, abs_of_neg h]; ring

theorem mk_congr {p p' : Point} (h : p.1 = p'.1) (h' : p.2.1 = p'.2.1) : mk p = mk p' := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := p'
  obtain rfl : t = t' := h
  obtain rfl : x = x' := Subtype.ext h'
  rfl

/-- Points of the annulus are the same on both sheets. -/
theorem mk_sheet {σ σ' τ : Bool} {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron (fun v => v = 0))
    (h : x 0 = 0) : mk ⟨(σ, τ), x, hx⟩ = mk ⟨(σ', τ), x, hx⟩ := by
  have e : mk ⟨(false, τ), x, hx⟩ = mk ⟨(true, τ), x, hx⟩ :=
    Quot.sound ⟨(0, τ), rfl, h, rfl, rfl⟩
  cases σ <;> cases σ' <;> first | rfl | exact e | exact e.symm

/-- Points over the diagonal are the same in both triangles. -/
theorem mk_triangle {σ τ τ' : Bool} {x : Fin 4 → ℝ} (hx : x ∈ truncatedTetrahedron (fun v => v = 0))
    (h : x 2 = 0) : mk ⟨(σ, τ), x, hx⟩ = mk ⟨(σ, τ'), x, hx⟩ := by
  have e : mk ⟨(σ, false), x, hx⟩ = mk ⟨(σ, true), x, hx⟩ :=
    Quot.sound ⟨(1, σ), rfl, h, rfl, rfl⟩
  cases τ <;> cases τ' <;> first | rfl | exact e | exact e.symm

/-- A point is determined in the glued space by its coordinates. -/
theorem mk_eq_mk_point (p : Point) : mk p = mk (point ⟨coord p, coord_mem_box p⟩) := by
  obtain ⟨h, h0, hs⟩ := bounds p
  obtain ⟨⟨σ, τ⟩, x, hx⟩ := p
  simp only at h h0 hs
  have hd : 1 - x 0 ≠ 0 := by linarith
  have hh : 0 ≤ 3 / 2 * x 0 := by linarith [h 0]
  have e : vec (3 / 2 * x 0) ((x 2 + x 3) / (1 - x 0)) (x 3 / (1 - x 0)) = x := by
    funext v
    have e : 1 - 2 * (3 / 2 * x 0) / 3 = 1 - x 0 := by ring
    fin_cases v <;> simp [vec, e] <;> field_simp <;> linarith
  have hle : x 3 / (1 - x 0) ≤ (x 2 + x 3) / (1 - x 0) :=
    div_le_div_of_nonneg_right (by linarith [h 2]) (by linarith)
  have hlt (hz : x 2 ≠ 0) : x 3 / (1 - x 0) < (x 2 + x 3) / (1 - x 0) :=
    div_lt_div_of_pos_right (by linarith [(h 2).lt_of_ne' hz]) (by linarith)
  have e1 : mk ⟨(σ, τ), x, hx⟩ =
      mk ⟨(decide (0 ≤ (coord ⟨(σ, τ), x, hx⟩).2.2), τ), x, hx⟩ := by
    rcases eq_or_ne (x 0) 0 with hz | hz
    · exact mk_sheet hx hz
    · refine mk_congr (Prod.ext ?_ rfl) rfl
      have : 0 < x 0 := (h 0).lt_of_ne' hz
      cases σ <;> simp [coord] <;> linarith
  have e2 (σ' : Bool) : mk ⟨(σ', τ), x, hx⟩ =
      mk ⟨(σ', decide ((coord ⟨(σ, τ), x, hx⟩).1 < (coord ⟨(σ, τ), x, hx⟩).2.1)), x, hx⟩ := by
    rcases eq_or_ne (x 2) 0 with hz | hz
    · exact mk_triangle hx hz
    · refine mk_congr (Prod.ext rfl ?_) rfl
      cases τ <;> simp [coord, hlt hz, hle]
  rw [e1, e2]
  refine mk_congr rfl ?_
  show x = vec _ _ _
  cases σ <;> cases τ <;>
    simp only [coord, Bool.false_eq_true, if_false, if_true, abs_neg, abs_of_nonneg hh,
      max_eq_left hle, max_eq_right hle, min_eq_left hle, min_eq_right hle, e]

/-! ### The map to the exterior -/

/-- The half-width `(1 + c²) / 2` of the ellipse of height `c`. -/
def axis (c : ℝ) : ℝ := (1 + c ^ 2) / 2

/-- The point of the disc with coordinates `(b, c)`: on the confocal ellipses, the segment
`c = 0` folded to the middle one and the height `±1` to the circle. -/
def discPoint (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (axis q.2.2 * (2 * q.2.1 - 1), q.2.2 * Real.sqrt (1 - (2 * q.2.1 - 1) ^ 2))

/-- The point of the 3-sphere with given coordinates. -/
def vecFour (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let X := (discPoint q).1
  let Y := (discPoint q).2
  let r := Real.sqrt (1 - (X ^ 2 + Y ^ 2) / 2)
  !₂[X / Real.sqrt 2, Y / Real.sqrt 2, r * Real.cos (2 * Real.pi * q.1),
    r * Real.sin (2 * Real.pi * q.1)]

theorem discPoint_mem (q : ℝ × ℝ × ℝ) (hq : q ∈ box) :
    (discPoint q).1 ^ 2 + (discPoint q).2 ^ 2 ≤ 1 := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ q', q = q' := ⟨q, rfl⟩
  obtain ⟨-, hb, hc⟩ := hq
  simp only [discPoint, axis, mul_pow]
  have hb' : (2 * b - 1) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  rw [Real.sq_sqrt (by linarith)]
  have hc' : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have : ((1 + c ^ 2) / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  nlinarith [sq_nonneg (2 * b - 1)]

theorem vecFour_mem (q : ℝ × ℝ × ℝ) (hq : q ∈ box) :
    vecFour q ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
      1 / 2 ≤ vecFour q 2 ^ 2 + vecFour q 3 ^ 2 := by
  have h := discPoint_mem q hq
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr := Real.sq_sqrt (show 0 ≤ 1 - ((discPoint q).1 ^ 2 + (discPoint q).2 ^ 2) / 2 by linarith)
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * q.1)
  constructor
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, vecFour, div_pow, mul_pow, hr]
    linear_combination (1 - ((discPoint q).1 ^ 2 + (discPoint q).2 ^ 2) / 2) * hcs
  · simp [vecFour, mul_pow, hr]
    nlinarith

/-- The exterior of the standard tube of the great circle. -/
abbrev Exterior : Type := ↥(Knot.SphereTube.tube 0).exterior

/-- The point of the exterior with given coordinates. -/
def exteriorPoint (q : box) : Exterior :=
  ⟨⟨vecFour q, (vecFour_mem q q.2).1⟩, by
    rw [Surgery.Unknot.exterior_tube_zero]; exact (vecFour_mem q q.2).2⟩

/-- The map on the tetrahedra. -/
def toExterior (p : Point) : Exterior := exteriorPoint ⟨coord p, coord_mem_box p⟩

theorem continuous_toExterior : Continuous toExterior := by
  refine continuous_sigma fun t => Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  obtain ⟨σ, τ⟩ := t
  have hd : ∀ x : truncatedTetrahedron (ideal (σ, τ)), 1 - x.1 0 ≠ 0 := fun x => by
    have := x.2.2 0 rfl
    linarith
  have hc : ∀ v, Continuous fun x : truncatedTetrahedron (ideal (σ, τ)) => x.1 v := fun v =>
    (continuous_apply v).comp continuous_subtype_val
  have a : Continuous fun x : truncatedTetrahedron (ideal (σ, τ)) =>
      (x.1 2 + x.1 3) / (1 - x.1 0) :=
    ((hc 2).add (hc 3)).div (continuous_const.sub (hc 0)) hd
  have b : Continuous fun x : truncatedTetrahedron (ideal (σ, τ)) => x.1 3 / (1 - x.1 0) :=
    (hc 3).div (continuous_const.sub (hc 0)) hd
  have hf : Continuous fun q : ℝ × ℝ × ℝ => vecFour q := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [discPoint, axis] <;> fun_prop
  refine hf.comp ?_
  cases σ <;> cases τ <;> simp only [coord, Bool.false_eq_true, if_false, if_true] <;>
    first
    | exact a.prodMk (b.prodMk ((hc 0).const_mul _))
    | exact a.prodMk (b.prodMk ((hc 0).const_mul _).neg)
    | exact b.prodMk (a.prodMk ((hc 0).const_mul _))
    | exact b.prodMk (a.prodMk ((hc 0).const_mul _).neg)

theorem exteriorPoint_congr {a a' b b' c c' : ℝ} (h : (a, b, c) ∈ box) (h' : (a', b', c') ∈ box)
    (ha : a = a' ∨ a = 1 ∧ a' = 0) (hb : b = b')
    (hc : c = c' ∨ c' = -c ∧ (b = 0 ∨ b = 1)) :
    exteriorPoint ⟨_, h⟩ = exteriorPoint ⟨_, h'⟩ := by
  subst hb
  refine Subtype.ext (Subtype.ext ?_)
  have hd : discPoint (a, b, c) = discPoint (a', b, c') := by
    rcases hc with rfl | ⟨rfl, rfl | rfl⟩ <;> norm_num [discPoint, axis]
  rcases ha with rfl | ⟨rfl, rfl⟩ <;> simp [exteriorPoint, vecFour, hd]

theorem toExterior_eq_of_glueStep {p p' : Point} (h : GlueStep side perm ideal p p') :
    toExterior p = toExterior p' := by
  obtain ⟨⟨k, i⟩, h1, h2, h3, h4⟩ := h
  obtain ⟨hb, -, hs⟩ := bounds p
  obtain ⟨t, x, hx⟩ := p
  obtain ⟨t', x', hx'⟩ := p'
  simp only at h1 h2 h3 h4 hb hs
  subst h1 h3
  have hd : 1 - x 0 ≠ 0 := by
    have := hx.2 0 rfl
    linarith
  have hp : ∀ v, x' v = x ((perm (k, i)).symm v) := fun v => congrFun h4 v
  fin_cases k <;> simp [side, sideFun, perm] at h2 hp
  · simp [toExterior, coord, side, sideFun]
    apply exteriorPoint_congr <;> cases i <;> simp [hp, h2]
  · simp [toExterior, coord, side, sideFun]
    apply exteriorPoint_congr <;> cases i <;> simp [hp, h2]
  · have e : x 2 + x 3 = 1 - x 0 := by linarith
    simp [toExterior, coord, side, sideFun]
    apply exteriorPoint_congr <;> cases i <;> simp [hp, h2, e, hd]
  · simp [toExterior, coord, side, sideFun]
    cases i
    · apply exteriorPoint_congr <;> simp [hp] at h2 ⊢ <;> simp [h2]
    · simp at h2
      have e : x 2 + x 3 = 1 - x 0 := by linarith
      apply exteriorPoint_congr <;> simp [hp, e, hd]

/-- The map of the glued space onto the exterior. -/
def lift : GluedSpace side perm ideal → Exterior :=
  Quot.lift toExterior fun _ _ => toExterior_eq_of_glueStep

/-- The point of the glued space with given coordinates. -/
def ofCoord (q : box) : GluedSpace side perm ideal := mk (point q)

theorem mk_eq_ofCoord {p : Point} {q : box} (h : coord p = q) : mk p = ofCoord q := by
  rw [mk_eq_mk_point p]
  exact congrArg (mk ∘ point) (Subtype.ext h)

theorem lift_ofCoord (q : box) : lift (ofCoord q) = exteriorPoint q :=
  congrArg exteriorPoint (Subtype.ext (coord_point q))

theorem ofCoord_one_eq_zero {b c : ℝ} (h : (1, b, c) ∈ box) (h' : (0, b, c) ∈ box) :
    ofCoord ⟨_, h⟩ = ofCoord ⟨_, h'⟩ := by
  obtain ⟨-, hb, hc⟩ := h
  have hu : |c| ≤ 1 := abs_le.2 hc
  have hd : 1 - 2 * |c| / 3 ≠ 0 := by linarith
  let σ := decide (0 ≤ c)
  let p : Point := ⟨(σ, false), vec |c| 1 b, vec_mem _ (abs_nonneg _) hu hb.1 hb.2 le_rfl⟩
  have hm : vec |c| 1 b ∘ (perm (2, σ)).symm ∈ truncatedTetrahedron (ideal (σ, true)) := by
    convert vec_mem (σ, true) (u := |c|) (hi := b) (lo := 0) (abs_nonneg _) hu le_rfl hb.1 hb.2
    funext v
    fin_cases v <;> simp [vec, perm]
  let p' : Point := ⟨(σ, true), _, hm⟩
  have e : mk p = mk p' := Quot.sound ⟨(2, σ), rfl, by simp [p, vec, side, sideFun], rfl, rfl⟩
  have hs : (if σ then |c| else -|c|) = c := by
    rcases le_or_gt 0 c with h | h
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, not_le.2 h, abs_of_neg h]
  have h3 : ∀ u : ℝ, 3 / 2 * (2 * u / 3) = u := fun u => by ring
  refine ((mk_eq_ofCoord (p := p) ?_).symm.trans e).trans (mk_eq_ofCoord (p := p') ?_)
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [p, coord, vec, ← mul_add, hd, h3, hs]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [p', coord, vec, perm, hd, h3, hs]

theorem ofCoord_neg {a b c : ℝ} (hb : b = 0 ∨ b = 1) (h : (a, b, c) ∈ box)
    (h' : (a, b, -c) ∈ box) : ofCoord ⟨_, h⟩ = ofCoord ⟨_, h'⟩ := by
  wlog hc : 0 ≤ c generalizing c
  · have := this h' (by simpa using h) (by linarith)
    simpa using this.symm
  have hu : c ≤ 1 := h.2.2.2
  have ha := h.1
  have hd : 1 - 2 * c / 3 ≠ 0 := by linarith
  rcases hb with rfl | rfl
  · have hx := vec_mem (true, false) (u := c) hc hu le_rfl ha.1 ha.2
    have e : mk ⟨(false, false), _, hx⟩ = mk ⟨(true, false), _, hx⟩ :=
      Quot.sound ⟨(3, false), rfl, by simp [vec, side, sideFun], rfl, rfl⟩
    refine ((mk_eq_ofCoord ?_).symm.trans e.symm).trans (mk_eq_ofCoord ?_)
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coord, vec, hd]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coord, vec, hd]
  · have hx := vec_mem (true, true) (u := c) (hi := 1) hc hu ha.1 ha.2 le_rfl
    have e : mk ⟨(false, true), _, hx⟩ = mk ⟨(true, true), _, hx⟩ :=
      Quot.sound ⟨(3, true), rfl, by simp [vec, side, sideFun], rfl, rfl⟩
    refine ((mk_eq_ofCoord ?_).symm.trans e.symm).trans (mk_eq_ofCoord ?_)
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coord, vec, ← mul_add, hd]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [coord, vec, ← mul_add, hd]

theorem eq_of_discPoint_eq {a a' b b' c c' : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1)
    (h : discPoint (a, b, c) = discPoint (a', b', c')) :
    b = b' ∧ (c = c' ∨ c' = -c ∧ (b = 0 ∨ b = 1)) := by
  wlog hle : c ^ 2 ≤ c' ^ 2 generalizing a a' b b' c c'
  · have hle' : c' ^ 2 ≤ c ^ 2 := (lt_of_not_ge hle).le
    obtain ⟨e, h' | ⟨h', h''⟩⟩ := this hb' hb h.symm hle'
    · exact ⟨e.symm, .inl h'.symm⟩
    · exact ⟨e.symm, .inr ⟨by linarith, e ▸ h''⟩⟩
  simp only [discPoint, axis, Prod.mk.injEq] at h
  obtain ⟨hX, hY⟩ := h
  set u := 2 * b - 1 with hu
  set u' := 2 * b' - 1 with hu'
  have h1 : u ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  have h1' : u' ^ 2 ≤ 1 := by nlinarith [hb'.1, hb'.2]
  have hY2 : c ^ 2 * (1 - u ^ 2) = c' ^ 2 * (1 - u' ^ 2) := by
    have := congrArg (· ^ 2) hY
    simpa [mul_pow, Real.sq_sqrt (sub_nonneg.2 h1), Real.sq_sqrt (sub_nonneg.2 h1')] using this
  have hcc : c ^ 2 = c' ^ 2 := by
    by_contra hne
    have hlt : c ^ 2 < c' ^ 2 := lt_of_le_of_ne hle hne
    have hge : u' ^ 2 ≤ u ^ 2 := by
      have e : ((1 + c ^ 2) / 2) ^ 2 * u ^ 2 = ((1 + c' ^ 2) / 2) ^ 2 * u' ^ 2 := by
        rw [← mul_pow, ← mul_pow, hX]
      by_contra hlt'
      have hA : ((1 + c ^ 2) / 2) ^ 2 ≤ ((1 + c' ^ 2) / 2) ^ 2 := by nlinarith [sq_nonneg c]
      linarith [mul_le_mul_of_nonneg_right hA (sq_nonneg u),
        mul_lt_mul_of_pos_left (not_le.1 hlt') (show 0 < ((1 + c' ^ 2) / 2) ^ 2 by positivity)]
    have h' : u' ^ 2 = 1 := by
      nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hge 1) (sq_nonneg c),
        mul_nonneg (sub_pos.2 hlt).le (sub_nonneg.2 h1')]
    have e : ((1 + c ^ 2) / 2) ^ 2 * u ^ 2 = ((1 + c' ^ 2) / 2) ^ 2 := by
      rw [← mul_pow, hX, mul_pow, h', mul_one]
    nlinarith [sq_nonneg c]
  rw [hcc] at hX
  have huu : u = u' := mul_left_cancel₀ (by positivity) hX
  have hbb : b = b' := by linarith
  refine ⟨hbb, ?_⟩
  rw [huu] at hY
  rcases eq_or_ne (Real.sqrt (1 - u' ^ 2)) 0 with hz | hz
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcc with hc | hc
    · exact .inl hc
    · refine .inr ⟨by linarith, ?_⟩
      rw [Real.sqrt_eq_zero (sub_nonneg.2 h1')] at hz
      rcases sq_eq_one_iff.1 (show u' ^ 2 = 1 by linarith) with hu1 | hu1
      · exact .inr (by linarith)
      · exact .inl (by linarith)
  · exact .inl (mul_right_cancel₀ hz hY)

theorem ofCoord_congr {q q' : box} (h : exteriorPoint q = exteriorPoint q') :
    ofCoord q = ofCoord q' := by
  obtain ⟨⟨a, b, c⟩, hq⟩ := q
  obtain ⟨⟨a', b', c'⟩, hq'⟩ := q'
  have hv : vecFour (a, b, c) = vecFour (a', b', c') :=
    congrArg (fun y : Exterior => y.1.1) h
  have h0 := congrFun (congrArg WithLp.ofLp hv) 0
  have h1 := congrFun (congrArg WithLp.ofLp hv) 1
  have h2 := congrFun (congrArg WithLp.ofLp hv) 2
  have h3 := congrFun (congrArg WithLp.ofLp hv) 3
  simp [vecFour] at h0 h1 h2 h3
  have hd : discPoint (a, b, c) = discPoint (a', b', c') := Prod.ext h0 h1
  obtain ⟨rfl, hc⟩ := eq_of_discPoint_eq hq.2.1 hq'.2.1 hd
  rw [← hd] at h2 h3
  have hr : Real.sqrt (1 - ((discPoint (a, b, c)).1 ^ 2 + (discPoint (a, b, c)).2 ^ 2) / 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    linarith [discPoint_mem _ hq]
  have ha : (2 * Real.pi * a : Real.Angle) = (2 * Real.pi * a' : ℝ) :=
    Real.Angle.cos_sin_inj (mul_left_cancel₀ hr h2) (mul_left_cancel₀ hr h3)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  have hk' : a - a' = k := mul_left_cancel₀ (by positivity) (show 2 * Real.pi * (a - a') = _ by
    rw [mul_sub]; exact hk)
  have key : ofCoord ⟨(a, b, c), hq⟩ = ofCoord ⟨(a', b, c), ⟨hq'.1, hq.2⟩⟩ := by
    have l : (-1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 :=
      ⟨by linarith [hq.1.1, hq'.1.2], by linarith [hq.1.2, hq'.1.1]⟩
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by
      have : -1 ≤ k := by exact_mod_cast l.1
      have : k ≤ 1 := by exact_mod_cast l.2
      omega
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ a' = 1 :=
        ⟨by push_cast at hk'; linarith [hq.1.1, hq'.1.2],
          by push_cast at hk'; linarith [hq.1.1, hq'.1.2]⟩
      exact (ofCoord_one_eq_zero _ _).symm
    · congr 2
      simp at hk'
      simp [sub_eq_zero.1 hk']
    · obtain ⟨rfl, rfl⟩ : a = 1 ∧ a' = 0 :=
        ⟨by push_cast at hk'; linarith [hq.1.2, hq'.1.1],
          by push_cast at hk'; linarith [hq.1.2, hq'.1.1]⟩
      exact ofCoord_one_eq_zero _ _
  rcases hc with rfl | ⟨rfl, hb⟩
  · exact key
  · exact key.trans (ofCoord_neg hb _ _)

theorem exists_discPoint_eq {X Y : ℝ} (h : X ^ 2 + Y ^ 2 ≤ 1) :
    ∃ b c : ℝ, b ∈ Icc (0 : ℝ) 1 ∧ c ∈ Icc (-1 : ℝ) 1 ∧ ∀ a, discPoint (a, b, c) = (X, Y) := by
  rcases eq_or_ne Y 0 with rfl | hY
  · have hX : |X| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    rcases le_total |X| (1 / 2) with hs | hs
    · rw [abs_le] at hs
      refine ⟨X + 1 / 2, 0, ⟨by linarith, by linarith⟩, by norm_num, fun a => ?_⟩
      simp [discPoint, axis]; ring
    · have hc := Real.sq_sqrt (show 0 ≤ 2 * |X| - 1 by linarith)
      refine ⟨if 0 ≤ X then 1 else 0, Real.sqrt (2 * |X| - 1), by split_ifs <;> norm_num,
        ⟨by linarith [Real.sqrt_nonneg (2 * |X| - 1)],
          Real.sqrt_le_one.2 (by linarith)⟩, fun a => ?_⟩
      rcases le_or_gt 0 X with h0 | h0
      · norm_num [discPoint, axis, h0, hc]
      · norm_num [discPoint, axis, not_le.2 h0, hc]; rw [abs_of_neg h0]; ring
  · have hcont : Continuous fun u : ℝ =>
        X ^ 2 * u + Y ^ 2 * ((1 + u) / 2) ^ 2 - u * ((1 + u) / 2) ^ 2 := by fun_prop
    obtain ⟨u, hu, hg⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by norm_num; linarith, by norm_num; positivity⟩)
    have hu0 : 0 < u := hu.1.lt_of_ne fun e => by
      subst e; norm_num at hg; exact hY hg
    have hA : 0 < (1 + u) / 2 := by linarith
    obtain ⟨c, hcu, hc1, hcY⟩ : ∃ c : ℝ, c ^ 2 = u ∧ c ∈ Icc (-1 : ℝ) 1 ∧ 0 < c * Y := by
      have hs := Real.sqrt_pos.2 hu0
      have hs1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.2 hu.2
      rcases hY.lt_or_gt with hn | hp
      · exact ⟨-Real.sqrt u, by rw [neg_sq, Real.sq_sqrt hu0.le],
          ⟨by linarith, by linarith⟩, by nlinarith⟩
      · exact ⟨Real.sqrt u, Real.sq_sqrt hu0.le, ⟨by linarith, by linarith⟩, by positivity⟩
    have hv : u * (1 - (X / ((1 + u) / 2)) ^ 2) = Y ^ 2 := by
      field_simp at hg ⊢
      linarith
    have hv1 : (X / ((1 + u) / 2)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg Y]
    have hb := abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 hv1)
    refine ⟨(X / ((1 + u) / 2) + 1) / 2, c, ⟨by linarith, by linarith⟩, hc1, fun a => ?_⟩
    have e : 2 * ((X / ((1 + u) / 2) + 1) / 2) - 1 = X / ((1 + u) / 2) := by ring
    simp only [discPoint, axis, hcu, e]
    refine Prod.ext (by field_simp) ?_
    have hsq : (c * Real.sqrt (1 - (X / ((1 + u) / 2)) ^ 2)) ^ 2 = Y ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), hcu, hv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e' | e'
    · exact e'
    · exfalso
      have hn := Real.sqrt_nonneg (1 - (X / ((1 + u) / 2)) ^ 2)
      have : c * Y * Real.sqrt (1 - (X / ((1 + u) / 2)) ^ 2) = -(Y ^ 2) := by
        linear_combination Y * e'
      nlinarith [pow_pos (abs_pos.2 hY) 2, sq_abs Y, mul_nonneg hcY.le hn]

theorem surjective_exteriorPoint : Function.Surjective exteriorPoint := by
  rintro ⟨⟨y, hy⟩, hy'⟩
  rw [Surgery.Unknot.exterior_tube_zero] at hy'
  have hy' : 1 / 2 ≤ y 2 ^ 2 + y 3 ^ 2 := hy'
  have hs : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hy
    simpa [Fin.sum_univ_four] using hy
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨b, c, hb, hc, hd⟩ := exists_discPoint_eq (X := Real.sqrt 2 * y 0) (Y := Real.sqrt 2 * y 1)
    (by rw [mul_pow, mul_pow, h2]; linarith)
  set z : ℂ := ⟨y 2, y 3⟩ with hz
  have hzn : ‖z‖ = Real.sqrt (y 2 ^ 2 + y 3 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  set a : ℝ := Int.fract (Complex.arg z / (2 * Real.pi)) with ha
  have hφ : 2 * Real.pi * a = Complex.arg z - (⌊Complex.arg z / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    rw [ha, Int.fract]; field_simp
  refine ⟨⟨(a, b, c), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hb, hc⟩⟩, ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  have hr : Real.sqrt (1 - ((Real.sqrt 2 * y 0) ^ 2 + (Real.sqrt 2 * y 1) ^ 2) / 2) = ‖z‖ := by
    rw [hzn]; congr 1; rw [mul_pow, mul_pow, h2]; linarith
  have e2 : ‖z‖ * Real.cos (Complex.arg z) = y 2 := Complex.norm_mul_cos_arg z
  have e3 : ‖z‖ * Real.sin (Complex.arg z) = y 3 := Complex.norm_mul_sin_arg z
  show vecFour (a, b, c) = y
  ext i
  simp only [vecFour, hd, hr, hφ, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, e2, e3]
  fin_cases i <;> simp

theorem bijective_lift : Function.Bijective lift := by
  refine ⟨?_, fun y => ?_⟩
  · rintro ⟨p⟩ ⟨p'⟩ h
    exact ((mk_eq_ofCoord rfl).trans (ofCoord_congr (q := ⟨coord p, coord_mem_box p⟩)
      (q' := ⟨coord p', coord_mem_box p'⟩) h)).trans (mk_eq_ofCoord rfl).symm
  · obtain ⟨q, rfl⟩ := surjective_exteriorPoint y
    exact ⟨_, lift_ofCoord q⟩

/-- The glued space is the exterior. -/
def homeomorph : GluedSpace side perm ideal ≃ₜ Exterior :=
  have : ∀ t : Tet, CompactSpace (truncatedTetrahedron (ideal t)) := fun t =>
    isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset
      (by
        convert (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_le
          (continuous_apply (A := fun _ : Fin 4 => ℝ) 0) (continuous_const (y := (2 / 3 : ℝ))))
          using 1
        ext x
        simp [truncatedTetrahedron, ideal])
      fun _ h => h.1
  have : CompactSpace (GluedSpace side perm ideal) :=
    inferInstanceAs (CompactSpace (Quot (GlueStep side perm ideal)))
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective lift bijective_lift)
    (continuous_quot_lift _ continuous_toExterior)

/-- The triangulation by four tetrahedra of the exterior of the standard tube of the great
circle; its one ideal vertex gives the boundary torus. -/
@[reducible] def triangulation : GluedTetrahedra Exterior where
  Tet := Tet
  Face := Fin 4 × Bool
  side := side
  perm := perm
  perm_apex := by decide
  ideal := ideal
  ideal_perm := by decide
  homeo := homeomorph

/-- The loop along the middle of the positive sheet: across the two truncation triangles. -/
@[reducible] def meridian : triangulation.CuspLoop where
  n := 1
  step := ![((true, false), ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩),
    ((true, true), ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩)]
  ideal_step := by decide
  tet_step_succ := by decide
  vertex_step_succ := by decide

/-- The point `(0, 1, cos φ, sin φ) / √2` of the boundary torus. -/
def torusPoint (φ : ℝ) : Exterior :=
  ⟨⟨!₂[0, 1 / Real.sqrt 2, Real.cos φ / Real.sqrt 2, Real.sin φ / Real.sqrt 2], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_four, div_pow]
      linarith [Real.cos_sq_add_sin_sq φ]⟩, by
    rw [Surgery.Unknot.exterior_tube_zero]
    simp only [mem_ofPred_eq]
    simp [div_pow]
    linarith [Real.cos_sq_add_sin_sq φ]⟩

/-- The closed path `s ↦ (0, 1, cos φ, sin φ) / √2`, `φ = π + 2 π s`. -/
def meridianPath : Path (torusPoint Real.pi) (torusPoint Real.pi) where
  toFun s := torusPoint (Real.pi + 2 * Real.pi * s)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  source' := by simp
  target' := by
    refine Subtype.ext (Subtype.ext ?_)
    simp [torusPoint, show Real.pi + 2 * Real.pi = Real.pi + (1 : ℕ) * (2 * Real.pi) by ring]

/-- The path along the middle of the annulus realises the loop. -/
theorem isRealization_meridianPath : meridian.IsRealization meridianPath := by
  intro i s
  obtain ⟨hs0, hs1⟩ := s.2
  have hi : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.is_lt
  have hm : (((i : ℕ) : ℝ) + s) / ((1 : ℕ) + 1 : ℝ) ∈ unitInterval := by
    constructor <;> norm_num <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  rw [Path.extend_apply _ hm]
  refine Subtype.ext (Subtype.ext ?_)
  show (torusPoint _).1.1 = vecFour (coord _)
  fin_cases i
  · simp [torusPoint, vecFour, coord, discPoint, axis, GluedTetrahedra.CuspLoop.segmentPoint]
    norm_num
    ring_nf
    simp
  · simp [torusPoint, vecFour, coord, discPoint, axis, GluedTetrahedra.CuspLoop.segmentPoint]
    norm_num
    ring_nf
    rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_add_two_pi, Real.sin_add_two_pi]
    norm_num

end TuraevViro.UnknotExterior

end
