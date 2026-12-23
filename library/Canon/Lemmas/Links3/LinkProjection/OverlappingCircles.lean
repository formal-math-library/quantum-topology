/-
Two horizontal circles at different heights whose projections cross at a maximum and at a minimum.
-/
import Canon.Lemmas.Links3.LinkProjection.DrawnKnots

/-!
# Two circles that cross at a maximum and at a minimum

* `Published3.LinkProjection.overlappingCircles`: the circles `t ↦ (cos t, sin t, 0)` and
  `t ↦ (1 + cos t, sin t - 1, 1)`.  In the plane they cross in the lowest point `(0, -1)` of the
  first circle and in the highest point `(1, 0)` of the second one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.LinkProjection

open Knot

/-- The circle `t ↦ (i + cos t, sin t - i, i)`. -/
def overlappingCurve (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[i + Real.cos t, Real.sin t - i, i]

theorem hasDerivAt_overlappingCurve (i : ℕ) (t : ℝ) : HasDerivAt (overlappingCurve i)
    (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact (Real.hasDerivAt_cos t).const_add _
  · exact (Real.hasDerivAt_sin t).sub_const _
  · exact hasDerivAt_const t _

theorem overlappingCurve_injective {i j : ℕ} {s t : ℝ}
    (h : overlappingCurve i s = overlappingCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (i : ℝ) + Real.cos s = j + Real.cos t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : Real.sin s - (i : ℝ) = Real.sin t - j :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : (i : ℝ) = j := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  exact ⟨by exact_mod_cast h2, exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)⟩

/-- The link of the circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, sin t - 1, 1)`. -/
def overlappingCircles :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (fun i => overlappingCurve i)
    (fun _ => by
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · exact contDiff_const.add Real.contDiff_cos
      · exact Real.contDiff_sin.sub contDiff_const
      · exact contDiff_const)
    (fun _ t => by simp only [overlappingCurve, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun _ t => by
      rw [(hasDerivAt_overlappingCurve _ t).deriv]
      intro h0
      have h1 : -Real.sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      have h2 : Real.cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
      nlinarith [Real.sin_sq_add_cos_sq t])
    (fun _ _ _ _ hst =>
      ⟨Fin.ext (overlappingCurve_injective hst).1, (overlappingCurve_injective hst).2⟩)

theorem shadow_overlappingCircles (i : Fin 2) (t : ℝ) :
    shadow overlappingCircles i t = !₂[(i : ℕ) + Real.cos t, Real.sin t - (i : ℕ)] := rfl

theorem deriv_shadow_overlappingCircles (i : Fin 2) (t : ℝ) :
    deriv (shadow overlappingCircles i) t = !₂[-Real.sin t, Real.cos t] :=
  deriv_vertProj_mk (hasDerivAt_overlappingCurve _ t)

/-- Where the two circles cross in the plane. -/
theorem overlappingCircles_cross {s t : ℝ}
    (h : shadow overlappingCircles 0 s = shadow overlappingCircles 1 t) :
    (Real.cos s = 0 ∧ Real.sin s = -1 ∧ Real.cos t = -1 ∧ Real.sin t = 0) ∨
      (Real.cos s = 1 ∧ Real.sin s = 0 ∧ Real.cos t = 0 ∧ Real.sin t = 1) := by
  obtain ⟨h1, h2⟩ : ((0 : ℕ) : ℝ) + Real.cos s = ((1 : ℕ) : ℝ) + Real.cos t ∧
    Real.sin s - ((0 : ℕ) : ℝ) = Real.sin t - ((1 : ℕ) : ℝ) := mk_eq_mk_iff.1 h
  push_cast at h1 h2
  have h3 := Real.sin_sq_add_cos_sq s
  have h4 := Real.sin_sq_add_cos_sq t
  have h5 : Real.cos s = 1 + Real.cos t := by linarith
  have h6 : Real.sin s = Real.sin t - 1 := by linarith
  rw [h5, h6] at h3
  have h7 : Real.sin t = 1 + Real.cos t := by linarith
  have h8 : Real.cos t * (Real.cos t + 1) = 0 := by
    rw [h7] at h4
    linarith
  rcases mul_eq_zero.1 h8 with h9 | h9
  · right
    refine ⟨?_, ?_, h9, ?_⟩ <;> linarith
  · left
    have h10 : Real.cos t = -1 := by linarith
    refine ⟨?_, ?_, h10, ?_⟩ <;> linarith

theorem overlappingCircles_ne (s t : ℝ) : overlappingCircles 0 s ≠ overlappingCircles 1 t :=
  fun h => absurd (overlappingCurve_injective h).1 (by decide)

/-- Each of the two circles is embedded in the plane. -/
theorem overlappingCircles_eq {i : Fin 2} {s t : ℝ}
    (h : shadow overlappingCircles i s = shadow overlappingCircles i t) :
    overlappingCircles i s = overlappingCircles i t := by
  obtain ⟨h1, h2⟩ : ((i : ℕ) : ℝ) + Real.cos s = (i : ℕ) + Real.cos t ∧
    Real.sin s - ((i : ℕ) : ℝ) = Real.sin t - (i : ℕ) := mk_eq_mk_iff.1 h
  show (!₂[((i : ℕ) : ℝ) + Real.cos s, Real.sin s - (i : ℕ), ((i : ℕ) : ℝ)] :
    EuclideanSpace ℝ (Fin 3)) = !₂[((i : ℕ) : ℝ) + Real.cos t, Real.sin t - (i : ℕ), (i : ℕ)]
  rw [h1, h2]

/-- The crossings of the two circles. -/
theorem mem_multiplePoints_overlappingCircles {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ multiplePoints overlappingCircles) :
    ∃ s t, shadow overlappingCircles 0 s = p ∧ shadow overlappingCircles 1 t = p := by
  obtain ⟨i, j, s, t, h1, h2, h3⟩ := mem_crossings_vertProj_iff.1 hp
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases key i with rfl | rfl <;> rcases key j with rfl | rfl
  · exact absurd (overlappingCircles_eq (h1.trans h2.symm)) h3
  · exact ⟨s, t, h1, h2⟩
  · exact ⟨t, s, h2, h1⟩
  · exact absurd (overlappingCircles_eq (h1.trans h2.symm)) h3

/-- The two circles cross in the lowest point of the first one and in the highest point of the
second one. -/
theorem multiplePoints_overlappingCircles :
    multiplePoints overlappingCircles = {!₂[0, -1], !₂[1, 0]} := by
  ext p
  constructor
  · intro hp
    obtain ⟨s, t, h1, h2⟩ := mem_multiplePoints_overlappingCircles hp
    rw [← h1, shadow_overlappingCircles]
    rcases overlappingCircles_cross (h1.trans h2.symm) with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩
    · left
      rw [h3, h4]
      norm_num
    · right
      rw [h3, h4]
      norm_num
  · rintro (rfl | rfl)
    · refine mem_crossings_vertProj_iff.2
        ⟨0, 1, -(Real.pi / 2), Real.pi, ?_, ?_, overlappingCircles_ne _ _⟩
      · refine (shadow_overlappingCircles _ _).trans ?_
        rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
        norm_num
      · refine (shadow_overlappingCircles _ _).trans ?_
        rw [Real.cos_pi, Real.sin_pi]
        norm_num
    · refine mem_crossings_vertProj_iff.2 ⟨0, 1, 0, Real.pi / 2, ?_, ?_, overlappingCircles_ne _ _⟩
      · refine (shadow_overlappingCircles _ _).trans ?_
        rw [Real.cos_zero, Real.sin_zero]
        norm_num
      · refine (shadow_overlappingCircles _ _).trans ?_
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
        norm_num

theorem isRegular_overlappingCircles : IsRegular overlappingCircles := by
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hdet : ∀ s t, shadow overlappingCircles 0 s = shadow overlappingCircles 1 t →
      -Real.sin s * Real.cos t - Real.cos s * -Real.sin t ≠ 0 := by
    intro s t h
    rcases overlappingCircles_cross h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rw [h1, h2, h3, h4] <;> norm_num
  refine ⟨fun i t h => ?_, ?_, fun p hp => ⟨?_, fun i j s t h1 h2 h3 => ?_⟩⟩
  · rw [deriv_shadow_overlappingCircles, ← mk_zero_zero] at h
    obtain ⟨h1, h2⟩ := mk_eq_mk_iff.1 h
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [multiplePoints_overlappingCircles]
    exact (Set.finite_singleton _).insert _
  · obtain ⟨s, t, h1, h2⟩ := mem_multiplePoints_overlappingCircles hp
    have h3 : pointsOver overlappingCircles p =
        {overlappingCircles 0 s, overlappingCircles 1 t} := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.1 hx
        rcases key k with rfl | rfl
        · exact Or.inl (overlappingCircles_eq (hx'.trans h1.symm))
        · exact Or.inr (overlappingCircles_eq (hx'.trans h2.symm))
      · rintro (rfl | rfl)
        · exact ⟨Set.mem_iUnion.2 ⟨0, s, rfl⟩, h1⟩
        · exact ⟨Set.mem_iUnion.2 ⟨1, t, rfl⟩, h2⟩
    rw [IsDoublePoint, h3, Set.encard_pair (overlappingCircles_ne s t)]
  · rw [deriv_shadow_overlappingCircles, deriv_shadow_overlappingCircles]
    refine linearIndependent_of_det_ne_zero fun h4 => ?_
    rcases key i with rfl | rfl <;> rcases key j with rfl | rfl
    · exact h3 (overlappingCircles_eq (h1.trans h2.symm))
    · exact hdet s t (h1.trans h2.symm) h4
    · exact hdet t s (h2.trans h1.symm) (by linarith)
    · exact h3 (overlappingCircles_eq (h1.trans h2.symm))

theorem overlappingCircles_nondegenerate (i : Fin 2) (t : ℝ)
    (h : deriv (fun s => shadow overlappingCircles i s 1) t = 0) :
    deriv (deriv fun s => shadow overlappingCircles i s 1) t ≠ 0 := by
  have h1 : ∀ s, HasDerivAt (fun s => Real.sin s - ((i : ℕ) : ℝ)) (Real.cos s) s :=
    fun s => (Real.hasDerivAt_sin s).sub_const _
  have h2 : Real.cos t = 0 := (h1 t).deriv.symm.trans h
  have h3 : deriv (deriv fun s => shadow overlappingCircles i s 1) t = -Real.sin t :=
    deriv_deriv_eq h1 Real.hasDerivAt_cos t
  rw [h3]
  intro h4
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The first circle crosses the second one in its lowest point. -/
theorem overlappingCircles_critical :
    shadow overlappingCircles 0 (-(Real.pi / 2)) ∈ multiplePoints overlappingCircles ∧
      deriv (fun s => shadow overlappingCircles 0 s 1) (-(Real.pi / 2)) = 0 := by
  constructor
  · rw [multiplePoints_overlappingCircles, shadow_overlappingCircles]
    left
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · have h1 : HasDerivAt (fun s => Real.sin s - (((0 : Fin 2) : ℕ) : ℝ))
        (Real.cos (-(Real.pi / 2))) (-(Real.pi / 2)) := (Real.hasDerivAt_sin _).sub_const _
    refine h1.deriv.trans ?_
    rw [Real.cos_neg, Real.cos_pi_div_two]

end Published3.LinkProjection
