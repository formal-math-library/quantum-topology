/-
Vertical ribbons over marked points that pass through one coupon each.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Cap
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# Vertical ribbons with coupons

In the cylinder over a surface a vertical ribbon stands over every marked point.  It passes through
one vertical coupon at half height and may have another colour above it.

## Main definitions

* `DGGPR.MarkTubes.coloured`: a marked point with another colour.
* `DGGPR.MarkTubes.columnMap`: the column round a marked point.
* `DGGPR.MarkTubes.strandCylinder`: the cylinder with the vertical ribbons.
* `DGGPR.MarkTubes.columnGraph`: the vertical ribbons with the coupons.

## Main results

* `DGGPR.MarkTubes.image_line`: the vertical ribbons in the cylinder.
* `DGGPR.MarkTubes.fst_figure_columnGraph`: the ribbons below and above the coupons.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open CGP (cylinderPoint tube tubeCentre tubeWidth)
open SkeinStructure.GraphBasis (innerFigure figure_eq_image_innerFigure figure_eq_empty)

noncomputable section

universe v u w w'

namespace DGGPR.MarkTubes

variable {P : Type w} {S₀ : DecoratedSurface P} {n : ℕ} (T : MarkTubes S₀ n)

section Column

/-- The width of the column round a marked point. -/
def width (i : Fin n) : ℝ :=
  tubeWidth n / (|(T.frame i).1| + |(T.frame i).2|)

/-- The framing does not vanish. -/
theorem abs_frame_pos (i : Fin n) : 0 < |(T.frame i).1| + |(T.frame i).2| := by
  by_contra h
  have h1 := abs_nonneg (T.frame i).1
  have h2 := abs_nonneg (T.frame i).2
  exact T.frame_ne_zero i (Prod.ext (abs_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith)))

/-- The squared length of the framing is positive. -/
theorem sq_frame_pos (i : Fin n) : 0 < (T.frame i).1 ^ 2 + (T.frame i).2 ^ 2 := by
  by_contra h
  have h1 := sq_nonneg (T.frame i).1
  have h2 := sq_nonneg (T.frame i).2
  exact T.frame_ne_zero i (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))

/-- The width is positive. -/
theorem width_pos (i : Fin n) : 0 < T.width i :=
  div_pos (CGP.tubeWidth_pos n) (T.abs_frame_pos i)

/-- The linear part of the map to the column round a marked point. -/
def columnLin (i : Fin n) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (T.width i * (v.1 * (T.frame i).1 - v.2.1 * (T.frame i).2),
        T.width i * (v.1 * (T.frame i).2 + v.2.1 * (T.frame i).1), v.2.2 / 5)
      map_add' := fun v w => by
        simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩ <;> ring
      map_smul' := fun a v => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, Prod.mk.injEq,
          RingHom.id_apply]
        refine ⟨?_, ?_, ?_⟩ <;> ring }

/-- The linear part in coordinates. -/
theorem columnLin_apply (i : Fin n) (v : ℝ × ℝ × ℝ) :
    T.columnLin i v = (T.width i * (v.1 * (T.frame i).1 - v.2.1 * (T.frame i).2),
        T.width i * (v.1 * (T.frame i).2 + v.2.1 * (T.frame i).1), v.2.2 / 5) :=
  rfl

/-- The linear part is injective. -/
theorem columnLin_injective (i : Fin n) : Function.Injective (T.columnLin i) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [columnLin_apply] at hv
  simp only [Prod.mk_eq_zero, mul_eq_zero, (T.width_pos i).ne', false_or] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have h4 := (T.sq_frame_pos i).ne'
  have h5 : v.1 * ((T.frame i).1 ^ 2 + (T.frame i).2 ^ 2) = 0 := by
    linear_combination (T.frame i).1 * h1 + (T.frame i).2 * h2
  have h6 : v.2.1 * ((T.frame i).1 ^ 2 + (T.frame i).2 ^ 2) = 0 := by
    linear_combination (T.frame i).1 * h2 - (T.frame i).2 * h1
  exact Prod.ext ((mul_eq_zero.1 h5).resolve_right h4)
    (Prod.ext ((mul_eq_zero.1 h6).resolve_right h4) (show v.2.2 = 0 by linarith))

/-- The linear part keeps the orientation. -/
theorem det3_columnLin (i : Fin n) : 0 < det3 (T.columnLin i (1, 0, 0))
    (T.columnLin i (0, 1, 0)) (T.columnLin i (0, 0, 1)) := by
  have h := mul_pos (pow_pos (T.width_pos i) 2) (T.sq_frame_pos i)
  simp only [columnLin_apply, det3]
  nlinarith

/-- The map to the column round a marked point, which carries the first coordinate direction to the
framing of the point. -/
def columnMap (i : Fin n) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((tubeCentre n i).1, (tubeCentre n i).2, 2 / 5) + T.columnLin i (p - (1 / 2, 1 / 2, 0))

/-- The map to the column in coordinates. -/
theorem columnMap_apply (i : Fin n) (x y t : ℝ) :
    T.columnMap i (x, y, t) =
      ((tubeCentre n i).1 +
          T.width i * ((x - 1 / 2) * (T.frame i).1 - (y - 1 / 2) * (T.frame i).2),
        (tubeCentre n i).2 +
          T.width i * ((x - 1 / 2) * (T.frame i).2 + (y - 1 / 2) * (T.frame i).1),
        (t + 2) / 5) := by
  simp only [columnMap, columnLin_apply, Prod.mk_sub_mk, Prod.mk_add_mk, sub_zero, Prod.mk.injEq,
    true_and]
  ring

/-- The map to the column is smooth. -/
theorem contDiff_columnMap (i : Fin n) : ContDiff ℝ ∞ (T.columnMap i) :=
  contDiff_const.add ((T.columnLin i).contDiff.comp (contDiff_id.sub contDiff_const))

/-- The differential of the map to the column. -/
theorem hasFDerivAt_columnMap (i : Fin n) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (T.columnMap i) (T.columnLin i) p :=
  ((((T.columnLin i).hasFDerivAt (x := p - (1 / 2, 1 / 2, 0))).comp p
    ((hasFDerivAt_id p).sub_const _)).const_add
      ((tubeCentre n i).1, (tubeCentre n i).2, 2 / 5)).congr_fderiv (ContinuousLinearMap.comp_id _)

/-- The derivative of the map to the column. -/
theorem fderiv_columnMap (i : Fin n) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (T.columnMap i) p = T.columnLin i :=
  (T.hasFDerivAt_columnMap i p).fderiv

/-- The map to the column is injective. -/
theorem columnMap_injective (i : Fin n) : Function.Injective (T.columnMap i) := fun _ _ h =>
  sub_left_injective (T.columnLin_injective i (add_right_injective _ h))

/-- The column over the square lies over the tube. -/
theorem columnMap_mem_tube (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ unitSquare) :
    ((T.columnMap i p).1, (T.columnMap i p).2.1) ∈ tube n i := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hp
  simp only at hx hx' hy hy'
  rw [columnMap_apply]
  have hw := T.width_pos i
  have hwf : T.width i * (|(T.frame i).1| + |(T.frame i).2|) = tubeWidth n :=
    div_mul_cancel₀ _ (T.abs_frame_pos i).ne'
  have ht := CGP.tubeWidth_pos n
  have hx₂ : |x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hy₂ : |y - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have key : ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → ∀ u v : ℝ,
      |u| + |v| ≤ |(T.frame i).1| + |(T.frame i).2| →
        |T.width i * (a * u + b * v)| < tubeWidth n := by
    intro a b ha hb u v huv
    rw [abs_mul, abs_of_pos hw]
    have h1 : |a * u + b * v| ≤ 1 / 2 * (|u| + |v|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg u, abs_nonneg v]
    nlinarith
  refine CGP.add_mem_tube i ?_ (key _ _ hx₂ hy₂ _ _ (add_comm _ _).le)
  have h := key (x - 1 / 2) (-(y - 1 / 2)) hx₂ (by rwa [abs_neg]) _ _ le_rfl
  rwa [neg_mul, ← sub_eq_add_neg] at h

end Column

section Drawing

variable {B : Type u} (X Y : Fin n → B)

/-- A marked point of the surface with another colour. -/
def coloured (i : Fin n) (x : B) : MarkedPoint B S₀.surface :=
  ⟨(T.mark i).pt, (T.mark i).positive, (T.mark i).vec, (T.mark i).vec_ne_zero, x⟩

/-- Tubes are told apart by their centres. -/
theorem eq_of_tubeCentre_eq {i j : Fin n} (h : tubeCentre n i = tubeCentre n j) : i = j :=
  CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube n i) (h ▸ CGP.tubeCentre_mem_tube n j)

/-- Vertical strands of given colours over the marked points. -/
def strands : MovingPoints (Fin n) B where
  pos := T.points.pos
  frame := T.points.frame
  colour := X
  dir := T.points.dir
  pos_contDiff := T.points.pos_contDiff
  frame_contDiff := T.points.frame_contDiff
  pos_mem := T.points.pos_mem
  frame_ne_zero := T.points.frame_ne_zero
  pos_injective := T.points.pos_injective
  const_near := T.points.const_near

/-- The points of the square under strands of given colours. -/
abbrev ends : Boundary B :=
  (T.strands X).boundary 0

/-- The ribbon below or above the coupon over a marked point. -/
def legCurve (z : Fin n × Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((tubeCentre n z.1).1, (tubeCentre n z.1).2, (if z.2 then 8 / 15 else 0) + 7 / 15 * s)

/-- The velocity of the ribbons. -/
theorem hasDerivAt_legCurve (z : Fin n × Bool) (s : ℝ) :
    HasDerivAt (legCurve z) (0, 0, 7 / 15) s :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    (by simpa using ((hasDerivAt_id s).const_mul (7 / 15)).const_add (if z.2 then 8 / 15 else 0)))

/-- The ribbons end on the faces of the cube. -/
theorem isVerticalEnd_legCurve (i : Fin n) (e : Bool) :
    IsVerticalEnd (legCurve (i, e)) (fun _ => ((T.frame i).1, (T.frame i).2, 0)) e e
      (tubeCentre n i) (T.frame i) := by
  refine ⟨?_, rfl, Eventually.of_forall fun _ => ⟨rfl, rfl, rfl⟩⟩
  cases e <;> norm_num [legCurve, level]

/-- The square of the coupon over a marked point. -/
def plaque (i : Fin n) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.columnMap i (RibbonDiagramB.square q)

/-- The square of the coupon in coordinates. -/
theorem plaque_apply (i : Fin n) (q : ℝ × ℝ) :
    T.plaque i q = ((tubeCentre n i).1 - T.width i * ((q.1 / 2 - 1 / 4) * (T.frame i).2),
      (tubeCentre n i).2 + T.width i * ((q.1 / 2 - 1 / 4) * (T.frame i).1), 7 / 15 + q.2 / 15) := by
  rw [plaque, RibbonDiagramB.square, columnMap_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The derivative of the square. -/
theorem fderiv_plaque (i : Fin n) (q u : ℝ × ℝ) :
    fderiv ℝ (T.plaque i) q u = T.columnLin i (0, u.1 / 2, u.2 / 3) := by
  have h := (T.hasFDerivAt_columnMap i (RibbonDiagramB.square q)).comp q
    (RibbonDiagramB.square_eq_flatPlaque ▸ hasFDerivAt_flatPlaque (1 / 2, 1 / 4, 1 / 3) (1 / 2)
      (1 / 3) q)
  rw [show T.plaque i = T.columnMap i ∘ RibbonDiagramB.square from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  simp
  constructor <;> ring

/-- The square of the coupon lies over the tube. -/
theorem plaque_mem_tube (i : Fin n) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((T.plaque i q).1, (T.plaque i q).2.1) ∈ tube n i := by
  refine T.columnMap_mem_tube i ⟨?_, ?_⟩ <;> simp only [RibbonDiagramB.square] <;> constructor <;>
    linarith [hq.1.1, hq.1.2]

/-- The end of a ribbon on a face of the cube is attached to no coupon. -/
theorem notMem_legs (i c : Fin n) (a top : Bool) : ((i, a), a) ∉ [((c, top), !top)] := fun h => by
  rw [List.mem_singleton] at h
  cases a <;> cases top <;> simp at h

variable [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]

/-- The ribbons and the coupons over the marked points. -/
def columnAssembly (e : ∀ i, RibbonDiagramB.signedObj (X i, (T.mark i).positive) ⟶
    RibbonDiagramB.signedObj (Y i, (T.mark i).positive)) :
    Assembly (T.ends X) (T.ends Y) (Fin n × Bool) (Fin n) where
  M := ⟨fun z => z, fun _ => rfl⟩
  dir z := (T.mark z.1).positive
  col z := if z.2 then Y z.1 else X z.1
  legs i top := [((i, top), !top)]
  arrow i := Arrow.mk (e i)
  curve := legCurve
  frame z _ := ((T.frame z.1).1, (T.frame z.1).2, 0)
  plaque := T.plaque
  legs_nodup _ _ := List.nodup_singleton _
  legs_disjoint i top j top' h := by
    rw [List.disjoint_singleton, List.mem_singleton]
    rintro ⟨⟩
    exact h rfl
  legs_unmatched _ _ _ _ := rfl
  mate_col _ := rfl
  mate_dir _ h := absurd rfl h
  arrow_left i := by
    change RibbonDiagramB.signedObj (X i, (T.mark i).positive) =
      if ((true == (T.mark i).positive) == true) then X i else ((X i)ᘁ : B)
    cases (T.mark i).positive <;> rfl
  arrow_right i := by
    change RibbonDiagramB.signedObj (Y i, (T.mark i).positive) =
      if ((false == (T.mark i).positive) == false) then Y i else ((Y i)ᘁ : B)
    cases (T.mark i).positive <;> rfl
  curve_contDiff z := by
    unfold legCurve
    fun_prop
  frame_contDiff _ := contDiff_const
  plaque_contDiff i := by
    refine (T.contDiff_columnMap i).comp ?_
    rw [RibbonDiagramB.square_eq_flatPlaque]
    exact contDiff_flatPlaque _ _ _
  fits_curve _ h := absurd rfl h
  fits_frame _ h := absurd rfl h
  independent z s _ := by
    rw [(hasDerivAt_legCurve z s).deriv, LinearIndependent.pair_iff]
    intro a b hab
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero,
      Prod.mk_eq_zero, mul_eq_zero] at hab
    obtain ⟨h1, h2, h3⟩ := hab
    refine ⟨by simpa using h3, ?_⟩
    by_contra hb
    exact T.frame_ne_zero z.1 (Prod.ext (h1.resolve_left hb) (h2.resolve_left hb))
  curve_injective := by
    rintro ⟨i, a⟩ ⟨j, b⟩ s s' hs hs' h
    simp only [legCurve, Prod.mk.injEq] at h
    obtain rfl : i = j := eq_of_tubeCentre_eq (Prod.ext h.1 h.2.1)
    have h3 := h.2.2
    cases a <;> cases b <;> simp at h3
    · exact Or.inl ⟨rfl, h3⟩
    · linarith [hs.2, hs'.1]
    · linarith [hs.1, hs'.2]
    · exact Or.inl ⟨rfl, h3⟩
  plaque_upward i q _ := by
    rw [fderiv_plaque, columnLin_apply]
    norm_num
  plaque_immersion i q _ u u' h := by
    rw [fderiv_plaque, fderiv_plaque] at h
    have h' := T.columnLin_injective i h
    simp only [Prod.mk.injEq, true_and] at h'
    exact Prod.ext (by linarith [h'.1]) (by linarith [h'.2])
  plaque_injective i j q q' hq hq' h := by
    obtain rfl : i = j := CGP.eq_of_mem_tube (T.plaque_mem_tube i hq) (h ▸ T.plaque_mem_tube j hq')
    have h' := T.columnMap_injective i h
    rw [RibbonDiagramB.square_eq_flatPlaque] at h'
    exact ⟨rfl, flatPlaque_injective _ (by norm_num) (by norm_num) h'⟩
  plaque_mem_openCube i q hq := by
    refine ⟨Finger.tube_subset_openSquare n i (T.plaque_mem_tube i hq), ?_⟩
    rw [plaque_apply]
    constructor <;> linarith [hq.2.1, hq.2.2]
  curve_plaque := by
    rintro ⟨i, a⟩ j s q hs hq h
    obtain rfl : i = j := CGP.eq_of_mem_tube (CGP.tubeCentre_mem_tube n i)
      (show ((legCurve (i, a) s).1, (legCurve (i, a) s).2.1) ∈ tube n j from
        h ▸ T.plaque_mem_tube j hq)
    rw [plaque_apply] at h
    have h3 := (congrArg (fun p => p.2.2) h : _ + _ = _ + _)
    refine ⟨!a, a, List.mem_singleton_self _, ?_⟩
    cases a <;> simp [level] at h3 ⊢ <;> constructor <;> linarith [hs.1, hs.2, hq.2.1, hq.2.2]
  legs_attached i top := by
    refine ⟨[1 / 2], (List.pairwise_singleton _ _).sortedLT, fun x hx => ?_,
      List.Forall₂.cons ⟨?_, ⟨0, 7, by norm_num, ?_⟩, ?_⟩ .nil⟩
    · rw [List.mem_singleton] at hx
      subst hx
      norm_num
    · rw [plaque_apply]
      cases top <;> norm_num [legCurve, level]
    · rw [fderiv_plaque, fderiv_plaque, columnLin_apply, columnLin_apply,
        (hasDerivAt_legCurve _ _).deriv]
      cases top <;> norm_num [outward]
    · rw [fderiv_plaque, fderiv_plaque, columnLin_apply, columnLin_apply]
      have h := mul_pos (T.width_pos i) (T.sq_frame_pos i)
      simp only [det3]
      nlinarith
  curve_mem_openCube := by
    rintro ⟨i, a⟩ s hs h
    have h' := h a rfl fun c top => notMem_legs i c a top
    refine ⟨CGP.tubeCentre_mem_openSquare n i, ?_⟩
    cases a
    · have h0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm (by simpa [level] using h'))
      norm_num [legCurve]
      constructor <;> linarith [hs.2]
    · have h1 : s < 1 := lt_of_le_of_ne hs.2 (by simpa [level] using h')
      norm_num [legCurve]
      constructor <;> linarith [hs.1]
  outer_end := by
    rintro ⟨⟨i, a⟩, e⟩ - h
    obtain rfl : e = a := by
      by_contra hne
      exact h i a (List.mem_singleton.2 (Prod.ext rfl (Bool.eq_not_of_ne hne)))
    cases e
    · refine ⟨false, _, ⟨i, rfl⟩, rfl, ?_, T.isVerticalEnd_legCurve i false⟩
      show (T.mark i).positive = ((false == (T.mark i).positive) == false)
      cases (T.mark i).positive <;> rfl
    · refine ⟨true, _, ⟨i, rfl⟩, rfl, ?_, T.isVerticalEnd_legCurve i true⟩
      show (T.mark i).positive = ((true == (T.mark i).positive) == true)
      cases (T.mark i).positive <;> rfl
  boundary_covered top a ha := by
    obtain ⟨i, hi⟩ : ∃ i, a.1 = tubeCentre n i := by
      cases top <;> obtain ⟨i, rfl⟩ := ha <;> exact ⟨i, rfl⟩
    exact ⟨((i, top), top), rfl, fun c top' => notMem_legs i c top top',
      hi ▸ (T.isVerticalEnd_legCurve i top).1⟩

end Drawing

section Figures

variable {B : Type u} {X Y : Fin n → B}

/-- The vertical ribbon of colour `x` over the position of a marked point, at the heights in
`I`. -/
def line (i : Fin n) (x : B) (I : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × B) :=
  {z | ∃ t ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (((tubeCentre n i).1, (tubeCentre n i).2, t), (0, 0, a * outward (T.mark i).positive),
      (b * (T.frame i).1, b * (T.frame i).2, c), x)}

/-- The vertical ribbon over a union of heights. -/
theorem line_union (i : Fin n) (x : B) (I J : Set ℝ) :
    T.line i x (I ∪ J) = T.line i x I ∪ T.line i x J := by
  ext z
  constructor
  · rintro ⟨t, ht | ht, h⟩
    exacts [Or.inl ⟨t, ht, h⟩, Or.inr ⟨t, ht, h⟩]
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    exacts [⟨t, Or.inl ht, h⟩, ⟨t, Or.inr ht, h⟩]

/-- The vertical ribbon in the open cube. -/
theorem sep_line (i : Fin n) (x : B) (I : Set ℝ) :
    {z ∈ T.line i x I | z.1 ∈ openCube} = T.line i x (I ∩ Ioo 0 1) := by
  ext z
  constructor
  · rintro ⟨⟨t, ht, a, ha, b, hb, c, rfl⟩, hz⟩
    exact ⟨t, ⟨ht, hz.2⟩, a, ha, b, hb, c, rfl⟩
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨t, ht.1, a, ha, b, hb, c, rfl⟩, CGP.tubeCentre_mem_openSquare n i, ht.2⟩

variable [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  (e : ∀ i, RibbonDiagramB.signedObj (X i, (T.mark i).positive) ⟶
    RibbonDiagramB.signedObj (Y i, (T.mark i).positive))

/-- The figure of the vertical strands. -/
theorem figure_strands :
    (T.strands X).diagram.figure = (⋃ i, T.line i (X i) (Icc 0 1), ∅) := by
  rw [MovingPoints.figure_diagram]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  have h : ∀ (i : Fin n) (t a b c : ℝ),
      ((T.strands X).curve i t, (a * outward (T.mark i).positive) • (T.strands X).velocity i t,
        b • (T.strands X).normal i t + c • (T.strands X).velocity i t, X i) =
      (((tubeCentre n i).1, (tubeCentre n i).2, t), (0, 0, a * outward (T.mark i).positive),
        (b * (T.frame i).1, b * (T.frame i).2, c), X i) := fun i t a b c => by
    simp [strands, points, MovingPoints.curve, MovingPoints.velocity, MovingPoints.normal]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨i, t, ht, a, ha, b, hb, c, h i t a b c⟩
  · rintro ⟨i, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨i, t, ht, a, ha, b, hb, c, (h i t a b c).symm⟩

/-- The figure of the ribbons with the coupons. -/
theorem figure_columnAssembly :
    (T.columnAssembly X Y e).diagram.figure =
      (⋃ i, T.line i (X i) (Icc 0 (7 / 15)) ∪ T.line i (Y i) (Icc (8 / 15) 1),
        range fun i => (unitSquare.domRestrict (T.plaque i), Arrow.mk (e i))) := by
  rw [Assembly.figure_diagram]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  simp only [mem_iUnion]
  have h : ∀ (i : Fin n) (top : Bool) (s a b c : ℝ) (x : B),
      (legCurve (i, top) s, (a * outward (T.mark i).positive) • deriv (legCurve (i, top)) s,
        b • (((T.frame i).1, (T.frame i).2, 0) : ℝ × ℝ × ℝ) + c • deriv (legCurve (i, top)) s, x) =
      (((tubeCentre n i).1, (tubeCentre n i).2, (if top then 8 / 15 else 0) + 7 / 15 * s),
        (0, 0, a * (7 / 15) * outward (T.mark i).positive),
        (b * (T.frame i).1, b * (T.frame i).2, c * (7 / 15)), x) := fun i top s a b c x => by
    rw [(hasDerivAt_legCurve _ _).deriv]
    simp [legCurve]
    ring
  have h' : ∀ x : ℝ, x * (15 / 7) * (7 / 15) = x := fun x => by ring
  constructor
  · rintro ⟨⟨i, top⟩, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨i, (h i top s a b c _).symm ▸ ?_⟩
    cases top
    · exact Or.inl ⟨_, ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩, a * (7 / 15),
        by positivity, b, hb, _, rfl⟩
    · exact Or.inr ⟨_, ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩, a * (7 / 15),
        by positivity, b, hb, _, rfl⟩
  · rintro ⟨i, ⟨t, ht, a, ha, b, hb, c, rfl⟩ | ⟨t, ht, a, ha, b, hb, c, rfl⟩⟩
    · refine ⟨(i, false), t * (15 / 7), ⟨by linarith [ht.1], by linarith [ht.2]⟩, a * (15 / 7),
        by positivity, b, hb, c * (15 / 7), ((h i false _ _ _ _ _).trans ?_).symm⟩
      have ht' : 7 / 15 * (t * (15 / 7)) = t := by ring
      simp [ht', h']
      rfl
    · refine ⟨(i, true), (t - 8 / 15) * (15 / 7), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        a * (15 / 7), by positivity, b, hb, c * (15 / 7), ((h i true _ _ _ _ _).trans ?_).symm⟩
      have ht' : 8 / 15 + 7 / 15 * ((t - 8 / 15) * (15 / 7)) = t := by ring
      simp [ht', h']
      rfl

omit [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] in
/-- The parts of ribbons in the open cube. -/
theorem sep_iUnion_openCube (s : Fin n → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × B)) :
    {z ∈ ⋃ i, s i | z.1 ∈ openCube} = ⋃ i, {z ∈ s i | z.1 ∈ openCube} := by
  ext z
  simp only [mem_iUnion, mem_ofPred_eq, exists_and_right]

/-- The vertical strands in the open cube. -/
theorem innerFigure_strands :
    innerFigure (T.strands X).diagram.figure = (⋃ i, T.line i (X i) (Ioo 0 1), ∅) := by
  rw [figure_strands]
  refine Prod.ext ?_ rfl
  show {z ∈ ⋃ i, T.line i (X i) (Icc 0 1) | z.1 ∈ openCube} = _
  rw [sep_iUnion_openCube]
  refine iUnion_congr fun i => ?_
  rw [sep_line, inter_eq_right.2 Ioo_subset_Icc_self]

/-- The ribbons with the coupons in the open cube. -/
theorem innerFigure_columnAssembly :
    innerFigure (T.columnAssembly X Y e).diagram.figure =
      ((⋃ i, T.line i (X i) (Ioc 0 (7 / 15))) ∪ ⋃ i, T.line i (Y i) (Ico (8 / 15) 1),
        range fun i => (unitSquare.domRestrict (T.plaque i), Arrow.mk (e i))) := by
  rw [figure_columnAssembly]
  refine Prod.ext ?_ rfl
  show {z ∈ ⋃ i, T.line i (X i) (Icc 0 (7 / 15)) ∪ T.line i (Y i) (Icc (8 / 15) 1) |
    z.1 ∈ openCube} = _
  rw [sep_iUnion_openCube, ← iUnion_union_distrib]
  have h1 : Icc 0 (7 / 15) ∩ Ioo 0 1 = Ioc (0 : ℝ) (7 / 15) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ioc]
    grind
  have h2 : Icc (8 / 15) 1 ∩ Ioo 0 1 = Ico (8 / 15 : ℝ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ico]
    grind
  refine iUnion_congr fun i => ?_
  rw [← h1, ← h2, ← sep_line, ← sep_line]
  exact Set.ext fun z => or_and_right

/-- The vertical strands lie in the tubes. -/
theorem support_strands_subset : (T.strands X).diagram.support ∩ openCube ⊆ T.nhd := by
  refine CobordismGraph.support_inter_subset _ (fun z hz hc => ?_) fun w hw => ?_
  · rw [figure_strands] at hz
    obtain ⟨i, t, ht, a, ha, b, hb, c, rfl⟩ := mem_iUnion.1 hz
    exact ⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, hc.2⟩
  · rw [figure_strands] at hw
    exact hw.elim

/-- The ribbons with the coupons lie in the tubes. -/
theorem support_columnAssembly_subset :
    (T.columnAssembly X Y e).diagram.support ∩ openCube ⊆ T.nhd := by
  refine CobordismGraph.support_inter_subset _ (fun z hz hc => ?_) fun w hw q => ?_
  · rw [figure_columnAssembly] at hz
    obtain ⟨i, ⟨t, ht, a, ha, b, hb, c, rfl⟩ | ⟨t, ht, a, ha, b, hb, c, rfl⟩⟩ := mem_iUnion.1 hz
    all_goals exact ⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, hc.2⟩
  · rw [figure_columnAssembly] at hw
    obtain ⟨i, rfl⟩ := hw
    exact ⟨⟨i, T.plaque_mem_tube i q.2⟩, ((T.columnAssembly X Y e).plaque_mem_openCube i q q.2).2⟩

/-- **A vertical ribbon in the cylinder.** -/
theorem image_line (h : T.nhd.Nonempty) (i : Fin n) (x : B) {I : Set ℝ} (hI : I ⊆ Ioo 0 1) :
    pushPoint (T.chart h) '' T.line i x I =
      ribbonsOver (fun z : ℝ × S₀.surface.carrier => cylinderPoint S₀.surface z.1 z.2)
        {T.coloured i x} I := by
  have key : ∀ t ∈ I, pushPoint (T.chart h) '' T.line i x {t} =
      coreFigure (fun z : ℝ × S₀.surface.carrier => cylinderPoint S₀.surface z.1 z.2)
        (T.coloured i x) t := fun t ht => by
    have ht' := hI ht
    have hp : (((tubeCentre n i).1, (tubeCentre n i).2, t) : ℝ × ℝ × ℝ) ∈ T.nhd :=
      ⟨⟨i, CGP.tubeCentre_mem_tube n i⟩, ht'⟩
    have hfig := T.figure_strands (X := fun _ => x)
    have hline : T.line i x {t} = {z ∈ (T.strands fun _ => x).diagram.figure.1 |
        z.1 = ((tubeCentre n i).1, (tubeCentre n i).2, t)} := by
      rw [hfig]
      ext z
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨_, rfl, a, ha, b, hb, c, rfl⟩
        exact ⟨⟨i, _, Ioo_subset_Icc_self ht', a, ha, b, hb, c, rfl⟩, rfl⟩
      · rintro ⟨⟨j, s, hs, a, ha, b, hb, c, rfl⟩, e⟩
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, rfl⟩ := e
        obtain rfl := eq_of_tubeCentre_eq (Prod.ext e1 e2)
        exact ⟨_, rfl, a, ha, b, hb, c, rfl⟩
    rw [hline]
    refine image_at_core (γ := fun _ => tubeCentre n i) (γ' := 0) (A := fun x => (x.1, x.2.1))
      (l := id) (g := T.coord i) (ν := T.frame i) (a := tubeCentre n i) (v := T.frame i)
      (T.strands fun _ => x).diagram ?_ ((T.contMDiffAt_chart h hp).mdifferentiableAt (by simp))
      (T.eventuallyEq_chart h (CGP.tubeCentre_mem_tube n i)) (by fun_prop)
      ((T.contMDiff_coord i).mdifferentiableAt (by simp)) differentiableAt_id (by simp)
      (hasDerivAt_const _ _) (Eventually.of_forall fun _ => rfl) ?_ (T.coord_centre i)
      (T.mfderiv_coord_frame i) ?_
    · exact ((CGP.contMDiffOn_cylinderPoint S₀.surface).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht', mem_univ _⟩)).mdifferentiableAt (by simp)
    · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _
          ((tubeCentre n i).1, (tubeCentre n i).2, t) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
      simp [hπ.fderiv]
    · rw [hfig]
      exact mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht', 1, one_pos, 1, one_pos, 0,
        by simp [coloured]⟩
  ext z
  rw [mem_ribbonsOver_iff]
  constructor
  · rintro ⟨w, ⟨t, ht, hw⟩, rfl⟩
    exact ⟨_, rfl, t, ht, (key t ht).le (mem_image_of_mem _ ⟨t, rfl, hw⟩)⟩
  · rintro ⟨_, rfl, t, ht, hz⟩
    obtain ⟨w, ⟨_, rfl, hw⟩, rfl⟩ := (key t ht).ge hz
    exact ⟨w, ⟨_, ht, hw⟩, rfl⟩

/-- The vertical ribbons over all marked points in the cylinder. -/
theorem image_iUnion_line (h : T.nhd.Nonempty) {I : Set ℝ} (hI : I ⊆ Ioo 0 1) :
    pushPoint (T.chart h) '' (⋃ i, T.line i (X i) I) =
      ribbonsOver (fun z : ℝ × S₀.surface.carrier => cylinderPoint S₀.surface z.1 z.2)
        (range fun i => T.coloured i (X i)) I := by
  simp only [image_iUnion, T.image_line h _ _ hI]
  ext z
  simp only [mem_iUnion, mem_ribbonsOver_iff, mem_singleton_iff, exists_eq_left, mem_range]
  constructor
  · rintro ⟨i, v, hv, hz⟩
    exact ⟨_, ⟨i, rfl⟩, v, hv, hz⟩
  · rintro ⟨_, ⟨i, rfl⟩, v, hv, hz⟩
    exact ⟨i, v, hv, hz⟩

end Figures

section Graph

variable [Category.{w'} P] [MonoidalCategory P] [RightRigidCategory P] {B : Type u}
  [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] {X Y : Fin n → B}
  {A A' : Set (MarkedPoint B S₀.surface)} (hA : A = range fun i => T.coloured i (X i))
  (hA' : A' = range fun i => T.coloured i (Y i)) (hf : A.Finite)
  (hinj : InjOn MarkedPoint.pt A) (hf' : A'.Finite) (hinj' : InjOn MarkedPoint.pt A')

/-- A diagram in the tubes as a graph in the cylinder, between surfaces with marks of the colours
of its ends. -/
def tubeGraph (Λ : Diagram (T.ends X) (T.ends Y)) (hΛ : Λ.support ∩ openCube ⊆ T.nhd) :
    CobordismGraph (S := ⟨S₀.toExtendedSurface, A, hf, hinj⟩)
      (S' := ⟨S₀.toExtendedSurface, A', hf', hinj'⟩) (BordismB.cylinder S₀.surface) where
  bottom := T.ends X
  top := T.ends Y
  diagram := Λ
  nhd := T.nhd
  chart := T.chart
  isOpen_nhd := T.graph.isOpen_nhd
  support_subset_nhd := hΛ
  contMDiffOn_chart := T.graph.contMDiffOn_chart
  injOn_chart := T.graph.injOn_chart
  preservesAt_chart := T.graph.preservesAt_chart
  bottom_end := by
    rintro _ ⟨i, rfl⟩
    exact ⟨T.coloured i (X i), hA.ge (mem_range_self i), T.nhd_nonempty i, rfl, rfl,
      (T.isProductEnd_bottom i).2.2⟩
  marks_bottom p hp := by
    obtain ⟨i, rfl⟩ := hA.le hp
    exact ⟨_, ⟨i, rfl⟩, T.nhd_nonempty i, rfl, rfl, (T.isProductEnd_bottom i).2.2⟩
  top_end := by
    rintro _ ⟨i, rfl⟩
    exact ⟨T.coloured i (Y i), hA'.ge (mem_range_self i), T.nhd_nonempty i, rfl, rfl,
      (T.isProductEnd_top i).2.2⟩
  marks_top p hp := by
    obtain ⟨i, rfl⟩ := hA'.le hp
    exact ⟨_, ⟨i, rfl⟩, T.nhd_nonempty i, rfl, rfl, (T.isProductEnd_top i).2.2⟩

/-- The cylinder with the vertical ribbons. -/
abbrev strandCylinder : DecoratedCobordism (C := B) ⟨S₀.toExtendedSurface, A, hf, hinj⟩
    ⟨S₀.toExtendedSurface, A, hf, hinj⟩ :=
  ⟨BordismB.cylinder S₀.surface, T.tubeGraph hA hA hf hinj hf hinj (T.strands X).diagram
    T.support_strands_subset, 0⟩

/-- The cylinder with the vertical ribbons is an identity cylinder. -/
theorem isMappingCylinder_strandCylinder :
    DecoratedCobordism.IsMappingCylinder (S := ⟨S₀.toExtendedSurface, A, hf, hinj⟩)
      (S' := ⟨S₀.toExtendedSurface, A, hf, hinj⟩) (Diffeomorph.refl _ S₀.surface.carrier _)
      (T.strandCylinder hA hf hinj) := by
  refine ⟨BordismB.cylinderDiffeomorph S₀.surface, CGP.isCylinderMap_cylinder S₀.surface, ?_, rfl⟩
  subst hA
  by_cases h : T.nhd.Nonempty
  · rw [figure_eq_image_innerFigure _ h]
    refine Prod.ext ?_ (eq_empty_of_forall_notMem ?_)
    · rw [verticalFigure_fst]
      show pushPoint (T.chart h) '' (innerFigure (T.strands X).diagram.figure).1 = _
      rw [innerFigure_strands, T.image_iUnion_line h subset_rfl]
      rfl
    · rintro w ⟨w₀, hw₀, -⟩
      exact (congrArg Prod.snd (T.innerFigure_strands (X := X))).le hw₀
  · rw [figure_eq_empty _ h]
    refine Prod.ext (eq_empty_of_forall_notMem ?_).symm rfl
    rintro _ ⟨_, ⟨i, rfl⟩, -⟩
    exact h (T.nhd_nonempty i)

variable (e : ∀ i, RibbonDiagramB.signedObj (X i, (T.mark i).positive) ⟶
  RibbonDiagramB.signedObj (Y i, (T.mark i).positive))

/-- The vertical ribbons over the marked points that pass through a coupon each. -/
abbrev columnGraph : CobordismGraph (S := ⟨S₀.toExtendedSurface, A, hf, hinj⟩)
    (S' := ⟨S₀.toExtendedSurface, A', hf', hinj'⟩) (BordismB.cylinder S₀.surface) :=
  T.tubeGraph hA hA' hf hinj hf' hinj' (T.columnAssembly X Y e).diagram
    (T.support_columnAssembly_subset e)

/-- **The ribbons below and above the coupons.** -/
theorem fst_figure_columnGraph :
    (T.columnGraph hA hA' hf hinj hf' hinj' e).figure.1 =
      ribbonsOver (fun z : ℝ × S₀.surface.carrier => cylinderPoint S₀.surface z.1 z.2) A
          (Ioc 0 (7 / 15)) ∪
        ribbonsOver (fun z : ℝ × S₀.surface.carrier => cylinderPoint S₀.surface z.1 z.2) A'
          (Ico (8 / 15) 1) := by
  subst hA hA'
  by_cases h : T.nhd.Nonempty
  · rw [figure_eq_image_innerFigure _ h]
    show pushPoint (T.chart h) '' (innerFigure (T.columnAssembly X Y e).diagram.figure).1 = _
    rw [innerFigure_columnAssembly, image_union,
      T.image_iUnion_line h fun t ht => ⟨ht.1, by linarith [ht.2]⟩,
      T.image_iUnion_line h fun t ht => ⟨by linarith [ht.1], ht.2⟩]
  · rw [figure_eq_empty _ h]
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro z (hz | hz) <;> obtain ⟨_, ⟨i, rfl⟩, -⟩ := mem_ribbonsOver_iff.1 hz <;>
      exact h (T.nhd_nonempty i)

/-- The coupon over a marked point. -/
theorem exists_coupon_columnGraph (i : Fin n) :
    ∃ w ∈ (T.columnGraph hA hA' hf hinj hf' hinj' e).figure.2, w.2 = Arrow.mk (e i) ∧
      cylinderPoint S₀.surface (7 / 15) (T.mark i).pt ∈ range w.1 ∧
        cylinderPoint S₀.surface (8 / 15) (T.mark i).pt ∈ range w.1 := by
  have h := T.nhd_nonempty i
  have hq : ∀ top : Bool, ((1 / 2, level top) : ℝ × ℝ) ∈ unitSquare := fun top =>
    ⟨by norm_num, level_mem_Icc top⟩
  have hp : ∀ top : Bool, T.chart h (T.plaque i (1 / 2, level top)) =
      cylinderPoint S₀.surface (7 / 15 + level top / 15) (T.mark i).pt := fun top => by
    have e1 : T.plaque i (1 / 2, level top) =
        ((tubeCentre n i).1, (tubeCentre n i).2, 7 / 15 + level top / 15) := by
      rw [plaque_apply]
      norm_num
    rw [e1, T.chart_of_mem h (CGP.tubeCentre_mem_tube n i)]
    exact congrArg _ (T.coord_centre i)
  refine ⟨(T.chart h ∘ unitSquare.domRestrict (T.plaque i), Arrow.mk (e i)), ?_, rfl,
    ⟨⟨_, hq false⟩, (hp false).trans ?_⟩, ⟨⟨_, hq true⟩, (hp true).trans ?_⟩⟩
  · rw [CobordismGraph.mem_figure_snd_iff]
    refine ⟨h, (unitSquare.domRestrict (T.plaque i), Arrow.mk (e i)), ?_, rfl,
      IsSameCoupon.refl _⟩
    exact (congrArg Prod.snd (T.figure_columnAssembly e)).ge ⟨i, rfl⟩
  · simp [level]
  · norm_num [level]

/-- Every coupon has one of the given colours. -/
theorem exists_arrow_of_mem_columnGraph
    {w : (unitSquare → (BordismB.cylinder S₀.surface).carrier) × Arrow B}
    (hw : w ∈ (T.columnGraph hA hA' hf hinj hf' hinj' e).figure.2) :
    ∃ i, w.2 = Arrow.mk (e i) := by
  obtain ⟨h, w₀, hw₀, h1, -⟩ := (CobordismGraph.mem_figure_snd_iff _ _).1 hw
  obtain ⟨i, rfl⟩ := (congrArg Prod.snd (T.figure_columnAssembly e)).le hw₀
  exact ⟨i, h1⟩

end Graph

end DGGPR.MarkTubes

end
