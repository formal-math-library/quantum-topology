/-
The projection to the line between two points at infinity, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Hyperbolic.GeodesicProjection
import Canon.Lemmas.Links2.Proofs.Hyperbolic.HermitianModel
import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealLink
import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.AxisProjection

/-!
# Projections to geodesic lines

The proofs project hyperbolic 3-space to the line between two points at infinity by a formula in the
Hermitian forms of the points, `Canon.UpperHalfSpace3.axisProjection`.  Officially the projection
`Published2.Hyperbolic.geodesicProjection` takes a point to the nearest one of a geodesic line.

## Main results

* `Published2.Links.AxisProjection.isGeodesicLine_iff`: the geodesic lines are the convex hulls of
  two points at infinity.
* `Published2.Links.AxisProjection.axisProjection_toOther`: the projections to them agree.
-/

noncomputable section

open Canon.UpperHalfSpace3 (axisForm_mem_timelike axisProjection coordForm coordForm_formCoords
  formBilin formBilin_apply formCoords formInner formInner_comm formInner_lorentzPoint
  formInner_self_pos lorentzPoint lorentzPoint_rayPoint)
open Hyperbolic (idealPointMatrix)
open Hyperbolic.UpperHalfSpace (toOther)
open Matrix.SpecialLinearGroup (toGL)
open Published2.Links.IdealSphere (idealPoint toMinkowski toMinkowski_apply toMinkowski_idealPoint)
open scoped OnePoint

namespace Published2.Links.AxisProjection

/-- The geodesic lines are the convex hulls of two points at infinity. -/
theorem isGeodesicLine_iff (L : Set Hyperbolic.UpperHalfSpace) : Hyperbolic.IsGeodesicLine L ↔
    ∃ x y : OnePoint ℂ, x ≠ y ∧ L = Published2.Hyperbolic.hull {.inr x, .inr y} := by
  refine (Hyperbolic.Geodesic.verticalLine_or_halfCircle_iff L).trans ?_
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, _, (MulAction.injective (toGL g)).ne (OnePoint.infty_ne_coe 0),
      hg.trans (IdealLink.hull_eq_image g).symm⟩
  · rintro ⟨x, y, h, rfl⟩
    obtain ⟨g, rfl, rfl⟩ := IdealLink.exists_smul_eq h
    exact ⟨g, IdealLink.hull_eq_image g⟩

/-- The matrix of a point at infinity is a positive multiple of its null form. -/
theorem formCoords_idealPointMatrix (ξ : OnePoint ℂ) :
    ∃ c : ℝ, 0 < c ∧ formCoords (idealPointMatrix ξ) = c • (idealPoint ξ).1 := by
  have h (c : ℝ) : formCoords (idealPointMatrix ξ) = c • (idealPoint ξ).1 ↔
      toMinkowski (formCoords (idealPointMatrix ξ)) =
        c • Hyperbolic.sphereNullVector (Hyperbolic.toIdealSphere ξ) := by
    rw [← toMinkowski_idealPoint, ← map_smul, toMinkowski.injective.eq_iff]
  simp only [h]
  induction ξ using OnePoint.rec with
  | infty =>
    refine ⟨1 / 2, by norm_num, ?_⟩
    rw [Hyperbolic.sphereNullVector_toIdealSphere_infty]
    ext i
    fin_cases i <;> simp [toMinkowski_apply, formCoords]
  | coe w =>
    have hw := add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)
    refine ⟨(1 + Complex.normSq w) / 2, half_pos hw, ?_⟩
    ext i
    fin_cases i <;> simp [toMinkowski_apply, formCoords, Hyperbolic.sphereNullVector,
      Hyperbolic.coe_toIdealSphere, Hyperbolic.extendedBallPoint_coe] <;> field_simp
    ring

/-- The forms of the points of the geodesic line between two points at infinity. -/
theorem mem_hull_iff (x y : OnePoint ℂ) (p : Hyperbolic.UpperHalfSpace) :
    p ∈ Published2.Hyperbolic.hull {.inr x, .inr y} ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      lorentzPoint (toOther p) = a • (idealPoint x).1 + b • (idealPoint y).1 := by
  obtain ⟨c, hc, hcx⟩ := formCoords_idealPointMatrix x
  obtain ⟨d, hd, hdy⟩ := formCoords_idealPointMatrix y
  have hM (ξ : OnePoint ℂ) : (idealPointMatrix ξ).IsHermitian := by
    induction ξ using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have key (a b : ℝ) :
      a • idealPointMatrix x + b • idealPointMatrix y = HermitianModel.toHermitian p ↔
        lorentzPoint (toOther p) = (a * c) • (idealPoint x).1 + (b * d) • (idealPoint y).1 := by
    have h : formCoords (a • idealPointMatrix x + b • idealPointMatrix y) =
        (a * c) • (idealPoint x).1 + (b * d) • (idealPoint y).1 := by
      rw [mul_smul, mul_smul, ← hcx, ← hdy]
      ext i
      fin_cases i <;> simp [formCoords]
    rw [← h, lorentzPoint, Links.HermitianModel.toHermitian_toOther]
    refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
    have h1 := congrArg coordForm h
    rw [coordForm_formCoords, coordForm_formCoords] at h1
    · exact h1.symm
    · exact ((hM x).smul (by simp [IsSelfAdjoint])).add ((hM y).smul (by simp [IsSelfAdjoint]))
    · rw [← Links.HermitianModel.toHermitian_toOther]
      exact Canon.IdealTetrahedron.isHermitian_toHermitian _
  simp only [Published2.Hyperbolic.hull, Set.mem_ofPred_eq, Set.image_pair, Sum.elim_inr,
    PointedCone.hull, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨_, _, mul_nonneg a.2 hc.le, mul_nonneg b.2 hd.le, (key a b).1 hab⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨⟨a / c, div_nonneg ha hc.le⟩, ⟨b / d, div_nonneg hb hd.le⟩, (key (a / c) (b / d)).2 ?_⟩
    rwa [div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hd.ne']

/-- The point of the projection is the nearest one. -/
theorem dist_axisProjection_le {l m : Canon.UpperHalfSpace3.IdealSphere} (h : l ≠ m)
    {p r : Canon.UpperHalfSpace3} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : lorentzPoint r = a • l.1 + b • m.1) : dist p (axisProjection l m p) ≤ dist p r := by
  have hP := l.formInner_pos p
  have hQ := m.formInner_pos p
  have hz := formInner_self_pos (axisForm_mem_timelike h p)
  have hR := formInner_lorentzPoint r r
  have hl := l.2.1
  have hm := m.2.1
  have hc := formInner_comm m.1 l.1
  rw [← abs_of_nonneg (dist_nonneg (x := p) (y := axisProjection l m p)),
    ← abs_of_nonneg (dist_nonneg (x := p) (y := r)), ← Real.cosh_le_cosh, ← formInner_lorentzPoint,
    ← formInner_lorentzPoint, axisProjection, lorentzPoint_rayPoint (axisForm_mem_timelike h p), hr]
  rw [hr, dist_self, Real.cosh_zero] at hR
  simp only [← formBilin_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at hP hQ hz hR hl hm hc ⊢
  simp only [hl, hm, hc] at hz hR ⊢
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hz), ← pow_le_pow_iff_left₀ (by positivity) (by positivity)
    two_ne_zero, mul_pow, Real.sq_sqrt hz.le]
  generalize formBilin (lorentzPoint p) l.1 = P at *
  generalize formBilin (lorentzPoint p) m.1 = Q at *
  generalize formBilin l.1 m.1 = D at *
  refine sub_nonneg.1 (le_of_le_of_eq (mul_nonneg hz.le (sq_nonneg (a * P - b * Q))) ?_)
  linear_combination -(4 * P ^ 2 * Q ^ 2) * hR

/-- **The projections to geodesic lines agree.**  Let `x` and `y` be distinct points at infinity.
In the coordinates of the official upper half-space, the projection of the proofs to the line
between them is the official projection to the geodesic line with the ends `x` and `y`, at every
point. -/
theorem axisProjection_toOther {x y : OnePoint ℂ} (h : x ≠ y) (p : Hyperbolic.UpperHalfSpace) :
    axisProjection (idealPoint x) (idealPoint y) (toOther p) =
      toOther (Published2.Hyperbolic.geodesicProjection
        ⟨_, (isGeodesicLine_iff _).2 ⟨x, y, h, rfl⟩⟩ p) := by
  have hl : idealPoint x ≠ idealPoint y := idealPoint.injective.ne h
  obtain ⟨q, hq⟩ := toOther.surjective (axisProjection (idealPoint x) (idealPoint y) (toOther p))
  rw [← hq, (Published2.Hyperbolic.geodesicProjection_eq_iff _ p q).2 ⟨?_, fun r hr => ?_⟩]
  · have hz := axisForm_mem_timelike hl (toOther p)
    have hr := (inv_pos.2 (Real.sqrt_pos.2 (formInner_self_pos hz))).le
    refine (mem_hull_iff x y q).2 ⟨_, _,
      mul_nonneg hr ((idealPoint y).formInner_pos (toOther p)).le,
      mul_nonneg hr ((idealPoint x).formInner_pos (toOther p)).le, ?_⟩
    rw [hq, mul_smul, mul_smul, ← smul_add]
    exact lorentzPoint_rayPoint hz
  · obtain ⟨a, b, ha, hb, hab⟩ := (mem_hull_iff x y r).1 hr
    rw [← toOther.dist_eq, ← toOther.dist_eq, hq]
    exact dist_axisProjection_le hl ha hb hab

end Published2.Links.AxisProjection
