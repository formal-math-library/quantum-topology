/-
The Moore space of the cyclic group of order two is the projective plane.
-/
import Canon.Lemmas.Links3.CyclicMoore.Cells
import Canon.Surface.ProjectivePlane

/-!
# The Moore space of the group of order two

The quotient of the closed disc in which opposite points of the boundary are identified is the
projective plane: the upper half of the sphere is the disc.

## Main results

* `Published3.CyclicMoore.isProjectivePlane`: the Moore space of `ℤ / 2` is a projective plane.
-/

open Metric Set Topology Function

noncomputable section

namespace Published3.CyclicMoore

/-- The unit sphere of space. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The horizontal part of a point of the sphere. -/
def horizontal (v : Sphere) : ℂ := ⟨v.1 0, v.1 1⟩

theorem continuous_horizontal : Continuous horizontal := by
  have h : horizontal = fun v : Sphere => ((v.1 0 : ℝ) : ℂ) + (v.1 1 : ℝ) * Complex.I :=
    funext fun v => Complex.mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

theorem normSq_horizontal (v : Sphere) : ‖horizontal v‖ ^ 2 + v.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq v.1
  rw [mem_sphere_zero_iff_norm.1 v.2, Fin.sum_univ_three] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change v.1 0 * v.1 0 + v.1 1 * v.1 1 + v.1 2 ^ 2 = 1
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

theorem norm_horizontal_le (v : Sphere) : ‖horizontal v‖ ≤ 1 := by
  have := normSq_horizontal v
  nlinarith [norm_nonneg (horizontal v), sq_nonneg (v.1 2)]

theorem sphere_ext {v w : Sphere} (h : horizontal v = horizontal w) (h2 : v.1 2 = w.1 2) : v = w :=
  Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · exact h2)

theorem horizontal_neg (v : Sphere) : horizontal (-v) = -horizontal v := rfl

/-- The projection of the sphere onto the Moore space: a point of the upper half goes to its
horizontal part, a point of the lower half to the opposite of its horizontal part. -/
def ofSphere (v : Sphere) : Space 2 :=
  if 0 ≤ v.1 2 then proj 2 (clamp (horizontal v)) else proj 2 (clamp (-horizontal v))

theorem proj_clamp_eq_iff {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    proj 2 (clamp z) = proj 2 (clamp w) ↔ z = w ∨ ‖z‖ = 1 ∧ z = -w := by
  rw [proj_eq_iff, coe_clamp hz, coe_clamp hw, Subtype.ext_iff, coe_clamp hz, coe_clamp hw,
    sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | ⟨h, -, h' | h'⟩)
    exacts [Or.inl h, Or.inl h', Or.inr ⟨h, h'⟩]
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [← h, h', norm_neg], Or.inr h'⟩

theorem continuous_ofSphere : Continuous ofSphere := by
  refine Continuous.if_le ((proj 2).continuous.comp (clamp.continuous.comp continuous_horizontal))
    ((proj 2).continuous.comp (clamp.continuous.comp continuous_horizontal.neg)) continuous_const
    (by fun_prop) fun v hv => ?_
  have h := normSq_horizontal v
  rw [← hv] at h
  refine (proj_clamp_eq_iff (norm_horizontal_le v) ((norm_neg _).trans_le (norm_horizontal_le v))).2
    (Or.inr ⟨?_, (neg_neg _).symm⟩)
  nlinarith [norm_nonneg (horizontal v)]

theorem norm_horizontal_eq_one_iff (v : Sphere) : ‖horizontal v‖ = 1 ↔ v.1 2 = 0 := by
  have h := normSq_horizontal v
  constructor
  · intro h1
    rw [h1] at h
    nlinarith
  · intro h2
    rw [h2] at h
    nlinarith [norm_nonneg (horizontal v)]

theorem ofSphere_of_nonneg {v : Sphere} (h : 0 ≤ v.1 2) :
    ofSphere v = proj 2 (clamp (horizontal v)) := if_pos h

theorem ofSphere_neg (v : Sphere) : ofSphere (-v) = ofSphere v := by
  have hn : (-v : Sphere).1 2 = -v.1 2 := rfl
  unfold ofSphere
  rw [hn, horizontal_neg, neg_neg]
  rcases lt_trichotomy (v.1 2) 0 with h | h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]
  · rw [if_pos (by linarith), if_pos (by linarith)]
    have h1 := (norm_horizontal_eq_one_iff v).2 h
    exact (proj_clamp_eq_iff ((norm_neg _).trans h1).le h1.le).2
      (Or.inr ⟨(norm_neg _).trans h1, rfl⟩)
  · rw [if_neg (by linarith), if_pos h.le]

theorem eq_or_eq_neg_of_nonneg {v w : Sphere} (hv : 0 ≤ v.1 2) (hw : 0 ≤ w.1 2)
    (h : ofSphere v = ofSphere w) : v = w ∨ v = -w := by
  rw [ofSphere_of_nonneg hv, ofSphere_of_nonneg hw,
    proj_clamp_eq_iff (norm_horizontal_le v) (norm_horizontal_le w)] at h
  rcases h with h | ⟨h1, h⟩
  · refine Or.inl (sphere_ext h ((pow_left_inj₀ hv hw two_ne_zero).1 ?_))
    have h1 := normSq_horizontal v
    have h2 := normSq_horizontal w
    rw [h] at h1
    linarith
  · have h2 : ‖horizontal w‖ = 1 := by rw [← h1, h, norm_neg]
    refine Or.inr (sphere_ext h ?_)
    change v.1 2 = -w.1 2
    rw [(norm_horizontal_eq_one_iff v).1 h1, (norm_horizontal_eq_one_iff w).1 h2, neg_zero]

theorem exists_nonneg (v : Sphere) : ∃ w : Sphere, 0 ≤ w.1 2 ∧ ofSphere w = ofSphere v ∧
    (v = w ∨ v = -w) := by
  rcases le_total 0 (v.1 2) with h | h
  · exact ⟨v, h, rfl, Or.inl rfl⟩
  · exact ⟨-v, neg_nonneg.2 h, ofSphere_neg v, Or.inr (neg_neg v).symm⟩

theorem ofSphere_eq_iff (v w : Sphere) : ofSphere v = ofSphere w ↔ v = w ∨ v = -w := by
  constructor
  · intro h
    obtain ⟨v', hv', ev, hv⟩ := exists_nonneg v
    obtain ⟨w', hw', ew, hw⟩ := exists_nonneg w
    have h' := eq_or_eq_neg_of_nonneg hv' hw' ((ev.trans h).trans ew.symm)
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases h' with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · rfl
    · exact ofSphere_neg w

/-- **The Moore space of the group of order two is the projective plane.** -/
theorem isProjectivePlane : Surface.IsProjectivePlane (Space 2) := by
  refine ⟨ofSphere, IsQuotientMap.of_surjective_continuous (fun p => ?_) continuous_ofSphere,
    ofSphere_eq_iff⟩
  obtain ⟨z, rfl⟩ := proj_surjective 2 p
  have hz := mem_closedBall_zero_iff.1 z.2
  have h0 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
  refine ⟨⟨!₂[(z : ℂ).re, (z : ℂ).im, √(1 - ‖(z : ℂ)‖ ^ 2)], ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + √(1 - ‖(z : ℂ)‖ ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt h0, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · rw [ofSphere_of_nonneg (Real.sqrt_nonneg _)]
    exact congrArg (proj 2) (clamp_coe z)

end Published3.CyclicMoore

end
