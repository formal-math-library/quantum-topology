import Canon.Hyperbolic.Geodesic
import Canon.Lemmas.Hyperbolic.GeodesicLine

/-!
# The foot of the perpendicular to a geodesic line

For a point `p` and a geodesic line of hyperbolic 3-space there is a point `q` of the line, the foot
of the perpendicular, with `cosh d(p, r) = cosh d(p, q) cosh d(q, r)` for all points `r` of the
line.  So `q` is the only point of the line that is nearest to `p`.
-/

namespace Published2.Hyperbolic

open _root_.Hyperbolic UpperHalfSpace Geodesic

/-- The foot of the perpendicular from a point to the vertical line over `b`. -/
noncomputable def verticalFoot (b : ℂ) (p : UpperHalfSpace) : UpperHalfSpace :=
  ⟨(b, √(Complex.normSq (p.z - b) + p.t ^ 2)), Real.sqrt_pos.2 <|
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos p.t_pos 2)⟩

theorem verticalFoot_t_sq (b : ℂ) (p : UpperHalfSpace) :
    (verticalFoot b p).t ^ 2 = Complex.normSq (p.z - b) + p.t ^ 2 :=
  Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))

/-- The hyperbolic theorem of Pythagoras for a vertical line. -/
theorem cosh_dist_verticalFoot (b : ℂ) (p : UpperHalfSpace) {r : UpperHalfSpace} (hr : r.z = b) :
    Real.cosh (dist p r) =
      Real.cosh (dist p (verticalFoot b p)) * Real.cosh (dist (verticalFoot b p) r) := by
  have hp := p.t_pos
  have hr' := r.t_pos
  have hs := (verticalFoot b p).t_pos
  rw [cosh_dist, cosh_dist, cosh_dist, hr, show (verticalFoot b p).z = b from rfl, sub_self,
    map_zero]
  field_simp
  rw [eq_sub_of_add_eq (verticalFoot_t_sq b p).symm]
  ring

/-- The foot of the perpendicular to a geodesic line and the theorem of Pythagoras. -/
theorem exists_perpendicular {L : Set UpperHalfSpace} (hL : IsGeodesicLine L) (p : UpperHalfSpace) :
    ∃ q ∈ L, ∀ r ∈ L, Real.cosh (dist p r) = Real.cosh (dist p q) * Real.cosh (dist q r) := by
  obtain ⟨g, rfl⟩ := (verticalLine_or_halfCircle_iff L).1 hL
  refine ⟨g • verticalFoot 0 (g⁻¹ • p), ⟨_, rfl, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have h : ∀ q, dist p (g • q) = dist (g⁻¹ • p) q := fun q => by
    rw [← dist_smul g (g⁻¹ • p), smul_inv_smul]
  rw [h, h, dist_smul, cosh_dist_verticalFoot 0 _ hr]

/-- The foot of the perpendicular is nearer than every other point. -/
theorem dist_lt_of_perpendicular {p q r : UpperHalfSpace} (hqr : q ≠ r)
    (h : Real.cosh (dist p r) = Real.cosh (dist p q) * Real.cosh (dist q r)) :
    dist p q < dist p r := by
  rw [← abs_of_nonneg (dist_nonneg (x := p) (y := q)),
    ← abs_of_nonneg (dist_nonneg (x := p) (y := r)), ← Real.cosh_lt_cosh, h]
  exact lt_mul_of_one_lt_right (Real.cosh_pos _) (Real.one_lt_cosh.2 (dist_ne_zero.2 hqr))

theorem dist_le_of_perpendicular {p q r : UpperHalfSpace}
    (h : Real.cosh (dist p r) = Real.cosh (dist p q) * Real.cosh (dist q r)) :
    dist p q ≤ dist p r := by
  rcases eq_or_ne q r with rfl | hqr
  · exact le_rfl
  · exact (dist_lt_of_perpendicular hqr h).le

/-- The nearest point of a geodesic line. -/
theorem existsUnique_nearest {L : Set UpperHalfSpace} (hL : IsGeodesicLine L) (p : UpperHalfSpace) :
    ∃! q, q ∈ L ∧ ∀ r ∈ L, dist p q ≤ dist p r := by
  obtain ⟨q, hq, h⟩ := exists_perpendicular hL p
  refine ⟨q, ⟨hq, fun r hr => dist_le_of_perpendicular (h r hr)⟩, fun r ⟨hr, hr'⟩ => ?_⟩
  by_contra hne
  exact (dist_lt_of_perpendicular (Ne.symm hne) (h r hr)).not_ge (hr' q hq)

end Published2.Hyperbolic
