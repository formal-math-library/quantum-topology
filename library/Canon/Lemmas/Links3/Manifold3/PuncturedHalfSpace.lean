/-
The half-space without its origin as the product of a closed disc with a line.
-/
import Canon.Lemmas.Links3.Manifold.RadialHalfSpace
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Coordinates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The half-space without its origin

The half-space without its origin is the product of the closed disc with a line, on which the
logarithm of the distance from the origin is the coordinate.  It is divided by the unit hemisphere
into two parts, each of which is again a half-space without its origin.

## Main definitions

* `Published3.HalfSpace.punctured`: the half-space without its origin.
* `Published3.HalfSpace.thickHemisphere`: the homeomorphism of the product with it.
* `Published3.HalfSpace.halves`: the map that moves the two parts to two half-spaces.

## Main results

* `Published3.HalfSpace.isLocalDiffeomorphAt_halves`: this map is a local diffeomorphism.
* `Published3.HalfSpace.halves_eq_inl_iff`, `Published3.HalfSpace.halves_eq_inr_iff`: its values.
-/

open Manifold Metric Set TopologicalSpace UniversalPairing
open scoped ContDiff Topology

noncomputable section

namespace Published3.HalfSpace

/-- The half-space without its origin. -/
def punctured : Opens (EuclideanHalfSpace 3) :=
  ⟨{x | x.1 ≠ 0}, isOpen_ne.preimage continuous_subtype_val⟩

theorem norm_punctured_pos (y : punctured) : 0 < ‖y.1.1‖ := norm_pos_iff.2 y.2

theorem sphericalPoint_nonneg (z : Disc) (r : ℝ) : 0 ≤ sphericalPoint (z, r) 0 := by
  have h : ‖(z : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  rw [sphericalPoint_zero]
  exact mul_nonneg (abs_nonneg _) (div_nonneg (sub_nonneg.2 h) (by positivity))

/-- The coordinate of a point on the disc. -/
theorem coe_halfPolar_fst (b : Bool) (x : EuclideanHalfSpace 3) :
    ((halfPolar b x).1 : ℂ) = ⟨x.1 1, x.1 2⟩ / (‖x.1‖ + x.1 0 : ℝ) := by
  change (‖x.1‖ + x.1 0)⁻¹ • lastTwo x.1 = _
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rfl

/-- The half-space without its origin is the product of the upper half of the unit sphere, seen as a
disc, with a line. -/
def thickHemisphere : Disc × ℝ ≃ₜ punctured where
  toFun q := ⟨⟨sphericalPoint (q.1, Real.exp q.2), sphericalPoint_nonneg _ _⟩, fun h => by
    have h1 := norm_sphericalPoint ((q.1 : ℂ), Real.exp q.2)
    rw [show sphericalPoint ((q.1 : ℂ), Real.exp q.2) = 0 from h, norm_zero] at h1
    exact (abs_pos.2 (Real.exp_ne_zero _)).ne h1⟩
  invFun y := ((halfPolar true y.1).1, Real.log ‖y.1.1‖)
  left_inv q := by
    have h := (spherical_sphericalPoint (b := true) (q := ((q.1 : ℂ), Real.exp q.2))
      (by simp [sideSign, Real.exp_pos])).2
    refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) ?_
    change Real.log ‖sphericalPoint _‖ = _
    rw [norm_sphericalPoint, Real.log_abs, Real.log_exp]
  right_inv y := by
    refine Subtype.ext (Subtype.ext ?_)
    change sphericalPoint ((spherical true y.1.1).1, Real.exp (Real.log ‖y.1.1‖)) = y.1.1
    rw [Real.exp_log (norm_punctured_pos y)]
    have h := sphericalPoint_spherical (b := true)
      (norm_add_pos (x := y.1) fun h => y.2 (congrArg Subtype.val h))
    rwa [show spherical true y.1.1 = ((spherical true y.1.1).1, ‖y.1.1‖) from
      Prod.ext rfl (by simp [spherical, sideSign])] at h
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold sphericalPoint
    fun_prop (disch := intro; positivity)
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · refine continuous_iff_continuousAt.2 fun y => ?_
      have h := (isLocalDiffeomorphAt_spherical true
        (norm_add_pos (x := y.1) fun h => y.2 (congrArg Subtype.val h))).contMDiffAt.continuousAt
      exact ContinuousAt.comp (f := fun y : punctured => y.1.1)
        (g := fun x => (spherical true x).1) (continuous_fst.continuousAt.comp h)
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    · exact (continuous_subtype_val.comp continuous_subtype_val).norm.log fun y =>
        (norm_punctured_pos y).ne'

/-- The point in the direction of `x` at the level `t` has the distance `exp t` from the origin. -/
theorem thickHemisphere_halfPolar {x : EuclideanHalfSpace 3} (hx : x ≠ 0) (b : Bool) (t : ℝ) :
    (thickHemisphere ((halfPolar b x).1, t)).1 = radial (fun _ => Real.exp t) x := by
  have hn : 0 < ‖x.1‖ := norm_pos_iff.2 fun h => hx (Subtype.ext h)
  have h := sphericalPoint_spherical (b := true) (norm_add_pos hx)
  refine Subtype.ext ?_
  rw [val_radial (Real.exp_pos t).le]
  refine Eq.trans ?_ (congrArg ((Real.exp t / ‖x.1‖) • ·) h)
  change sphericalPoint ((spherical true x.1).1, Real.exp t) = _
  have h1 : |(spherical true x.1).2| = ‖x.1‖ := by simp [spherical, sideSign]
  simp only [sphericalPoint, h1, abs_of_pos (Real.exp_pos t), smul_smul]
  congr 1
  field_simp

/-- The distance of a point from the origin. -/
theorem norm_thickHemisphere (q : Disc × ℝ) : ‖(thickHemisphere q).1.1‖ = Real.exp q.2 :=
  (norm_sphericalPoint _).trans (abs_of_pos (Real.exp_pos _))

/-- The middle disc of the product is the unit hemisphere. -/
theorem mem_range_thickHemisphere_iff {y : punctured} :
    y ∈ range (fun z => thickHemisphere (z, 0)) ↔ ‖y.1.1‖ = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact (norm_thickHemisphere _).trans Real.exp_zero
  · intro h
    obtain ⟨⟨z, t⟩, rfl⟩ := thickHemisphere.surjective y
    rw [norm_thickHemisphere, Real.exp_eq_one_iff] at h
    exact ⟨z, congrArg (fun t => thickHemisphere (z, t)) h.symm⟩

/-- The points of the product on the boundary of the half-space are those over the circle. -/
theorem thickHemisphere_mem_boundary_iff (q : Disc × ℝ) :
    thickHemisphere q ∈ (𝓡∂ 3).boundary punctured ↔ ‖(q.1 : ℂ)‖ = 1 := by
  rw [ModelWithCorners.boundary_open, mem_preimage, Manifold.HalfSpace.mem_boundary_iff]
  change sphericalPoint ((q.1 : ℂ), Real.exp q.2) 0 = 0 ↔ _
  have h2 : (1 + ‖(q.1 : ℂ)‖ ^ 2) ≠ 0 := by positivity
  rw [sphericalPoint_zero, mul_eq_zero, or_iff_right (abs_ne_zero.2 (Real.exp_ne_zero _)),
    div_eq_zero_iff, or_iff_left h2, sub_eq_zero, eq_comm]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

open Classical in
/-- The two parts of the half-space outside and inside the unit hemisphere are moved to two
half-spaces. -/
def halves (y : punctured) : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 :=
  if 1 < ‖y.1.1‖ then .inl (radial Real.log y) else .inr (radial (fun r => -Real.log r) y)

theorem halves_of_one_lt {y : punctured} (hy : 1 < ‖y.1.1‖) :
    halves y = .inl (radial Real.log y) := if_pos hy

theorem halves_of_lt_one {y : punctured} (hy : ‖y.1.1‖ < 1) :
    halves y = .inr (radial (fun r => -Real.log r) y) := if_neg hy.not_gt

/-- The points that are moved to the first half-space. -/
theorem halves_eq_inl_iff {y : punctured} (hy : ‖y.1.1‖ ≠ 1) {x : EuclideanHalfSpace 3} :
    halves y = .inl x ↔ x ≠ 0 ∧ radial Real.exp x = y := by
  have hy0 := norm_punctured_pos y
  constructor
  · intro h
    rcases lt_or_gt_of_ne hy with h1 | h1
    · rw [halves_of_lt_one h1] at h
      exact absurd h Sum.inr_ne_inl
    rw [halves_of_one_lt h1] at h
    obtain rfl := Sum.inl_injective h
    refine ⟨fun h0 => (Real.log_pos h1).ne' ?_, radial_radial hy0 (Real.log_pos h1)
      (Real.exp_log hy0)⟩
    rw [← norm_radial hy0 (Real.log_pos h1).le, h0]
    exact norm_zero
  · rintro ⟨hx, h⟩
    have hn : 0 < ‖x.1‖ := norm_pos_iff.2 fun h => hx (Subtype.ext h)
    have h1 : ‖y.1.1‖ = Real.exp ‖x.1‖ := by rw [← h, norm_radial hn (Real.exp_pos _).le]
    rw [halves_of_one_lt (h1 ▸ Real.one_lt_exp_iff.2 hn), ← h,
      radial_radial hn (Real.exp_pos _) (Real.log_exp _)]

/-- The points that are moved to the second half-space. -/
theorem halves_eq_inr_iff {y : punctured} (hy : ‖y.1.1‖ ≠ 1) {x : EuclideanHalfSpace 3} :
    halves y = .inr x ↔ x ≠ 0 ∧ radial (fun r => Real.exp (-r)) x = y := by
  have hy0 := norm_punctured_pos y
  constructor
  · intro h
    rcases lt_or_gt_of_ne hy with h1 | h1
    · rw [halves_of_lt_one h1] at h
      obtain rfl := Sum.inr_injective h
      have h2 : 0 < -Real.log ‖y.1.1‖ := neg_pos.2 (Real.log_neg hy0 h1)
      refine ⟨fun h0 => h2.ne' ?_, radial_radial hy0 h2 ?_⟩
      · rw [← norm_radial (c := fun r => -Real.log r) hy0 h2.le, h0]
        exact norm_zero
      · rw [neg_neg, Real.exp_log hy0]
    · rw [halves_of_one_lt h1] at h
      exact absurd h Sum.inl_ne_inr
  · rintro ⟨hx, h⟩
    have hn : 0 < ‖x.1‖ := norm_pos_iff.2 fun h => hx (Subtype.ext h)
    have h1 : ‖y.1.1‖ = Real.exp (-‖x.1‖) := by
      rw [← h, norm_radial (c := fun r => Real.exp (-r)) hn (Real.exp_pos _).le]
    rw [halves_of_lt_one (h1 ▸ Real.exp_lt_one_iff.2 (neg_neg_of_pos hn)), ← h,
      radial_radial (c := fun r => Real.exp (-r)) hn (Real.exp_pos _)
        (by rw [Real.log_exp, neg_neg])]

/-- The map to the two half-spaces is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_halves {y : punctured} (hy : ‖y.1.1‖ ≠ 1) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ halves y := by
  have hy0 := norm_punctured_pos y
  have hc : Continuous fun y : punctured => ‖y.1.1‖ :=
    (continuous_subtype_val.comp continuous_subtype_val).norm
  have hv := isLocalDiffeomorph_subtype_val (I := 𝓡∂ 3) (n := ∞) punctured y
  rcases lt_or_gt_of_ne hy with h | h
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := fun y : punctured => .inr (radial (fun r => -Real.log r) y.1)) ?_ ?_
    · refine isLocalDiffeomorphAt_inr_comp_iff.2
        (hv.comp _ _ (g := radial fun r => -Real.log r) ?_)
      refine isLocalDiffeomorphAt_radial (c' := fun r => Real.exp (-r)) (U := Ioo 0 1)
        (V := Ioi 0) isOpen_Ioo isOpen_Ioi (fun r h => h.1) (fun r h => h)
        ((Real.contDiffOn_log.mono fun r h => h.1.ne').neg) (Real.contDiff_exp.comp
        contDiff_neg).contDiffOn (fun r h => neg_pos.2 (Real.log_neg h.1 h.2))
        (fun r h => ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_neg_of_pos h)⟩)
        (fun r h => by simp [Real.exp_log h.1]) (fun r h => by simp) ⟨hy0, h⟩
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with z hz
      exact (halves_of_lt_one hz).symm
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := fun y : punctured => .inl (radial Real.log y.1)) ?_ ?_
    · refine isLocalDiffeomorphAt_inl_comp_iff.2 (hv.comp _ _ (g := radial Real.log) ?_)
      refine isLocalDiffeomorphAt_radial (c' := Real.exp) (U := Ioi 1) (V := Ioi 0) isOpen_Ioi
        isOpen_Ioi (fun r h => zero_lt_one.trans h) (fun r h => h)
        (Real.contDiffOn_log.mono fun r h => (zero_lt_one.trans h).ne')
        Real.contDiff_exp.contDiffOn (fun r h => Real.log_pos h)
        (fun r h => Real.one_lt_exp_iff.2 h) (fun r h => Real.exp_log (zero_lt_one.trans h))
        (fun r h => Real.log_exp r) h
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with z hz
      exact (halves_of_one_lt hz).symm

end Published3.HalfSpace
