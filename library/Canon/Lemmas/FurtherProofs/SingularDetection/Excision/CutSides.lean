/-
The sides of the tori under the map that cuts the exterior of a knot from the tubes.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.CutCollars

/-!
# The sides of the tori

## Main results

* `SingularDetection.coreTori_tubeChart`, `SingularDetection.coreTori_closureChart`: the tori.
* `SingularDetection.cutMap_tubeChart_of_one_lt`,
  `SingularDetection.cutMap_tubeChart_of_lt_one`: their two sides.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Lasagna.SphereSquare
open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {m δ : ℝ} {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {k : ℝ → ℝ} {z : ℂ}

/-- Inverse factors. -/
theorem exp_mul_exp_neg_mul (r : ℝ) (z : ℂ) : (rexp r : ℂ) * ((rexp (-r) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

/-- The points of a circle about the origin. -/
theorem exists_circle_eq {r : ℝ} {η : ℂ} (h : ‖η‖ = rexp r) :
    ∃ b : Circle, -((rexp r : ℂ) * b) = η := by
  refine ⟨-phase η, ?_⟩
  have h0 : η ≠ 0 := norm_pos_iff.1 (h ▸ exp_pos r)
  rw [← h, Circle.coe_neg, coe_phase h0, mul_neg, neg_neg,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]

/-- The tori about the knot and its meridian. -/
theorem coreTori_tubeChart (hk : k 0 = 0) :
    (coreTori fun i (q : TorusLine) => tubeChart T m i q.1.1 (rexp (-k q.2) * q.1.2)) =
      cutTori T m := by
  ext y
  simp only [coreTori, mem_iUnion, mem_range, Fin.exists_fin_two, hk, neg_zero, Real.exp_zero,
    Complex.ofReal_one, one_mul, Prod.exists]
  constructor
  · rintro (⟨p, b, rfl⟩ | ⟨p, b, rfl⟩)
    · exact ⟨p, _, Or.inl (by rw [norm_neg_exp_mul, Circle.norm_coe, mul_one]), rfl⟩
    · exact ⟨p, _, Or.inr (by rw [sub_add_cancel, norm_neg_exp_mul, Circle.norm_coe, mul_one]), rfl⟩
  · rintro ⟨p, ξ, h | h, rfl⟩
    · obtain ⟨b, rfl⟩ := exists_circle_eq h
      exact Or.inl ⟨p, b, rfl⟩
    · obtain ⟨b, hb⟩ := exists_circle_eq h
      exact Or.inr ⟨p, b, congrArg (meridianPoint T p) (by rw [hb, add_sub_cancel_right])⟩

/-- The tori between the great circles and in the closure. -/
theorem coreTori_closureChart (hk : k 0 = 0) :
    (coreTori fun i (q : TorusLine) => closureChart T m i q.1.1 (rexp (-k q.2) * q.1.2)) =
      cutTori' T m := by
  ext y
  simp only [coreTori, mem_iUnion, mem_range, Fin.exists_fin_two, hk, neg_zero, Real.exp_zero,
    Complex.ofReal_one, one_mul, Prod.exists]
  constructor
  · rintro (⟨p, b, rfl⟩ | ⟨p, b, rfl⟩)
    · exact Or.inl ⟨b, p, rfl⟩
    · exact Or.inr ⟨p, _, by rw [norm_neg_exp_mul, Circle.norm_coe, mul_one], rfl⟩
  · rintro (⟨a, b, rfl⟩ | ⟨p, η, h, rfl⟩)
    · exact Or.inl ⟨b, a, rfl⟩
    · obtain ⟨b, rfl⟩ := exists_circle_eq h
      exact Or.inr ⟨p, b, rfl⟩

/-- The collar between the great circles. -/
theorem closureChart_zero_eq (k : ℝ → ℝ) (q : TorusLine) :
    closureChart T m 0 q.1.1 (rexp (-k q.2) * q.1.2) = .inl (hopfCollar k q) := by
  refine congrArg Sum.inl ((congrArg unitPoint (Prod.ext ?_ ?_)).trans
    (unitPoint_smul (exp_pos (-k q.2)) ((q.1.2 : ℂ), (rexp (k q.2) : ℂ) * q.1.1)))
  · exact (Complex.real_smul).symm
  · refine Eq.trans ?_ (Complex.real_smul).symm
    simpa using (exp_mul_exp_neg_mul (-k q.2) (q.1.1 : ℂ)).symm

/-- The collar in the closure. -/
theorem closureChart_one_eq (hm : m ≠ 0) (k : ℝ → ℝ) (q : TorusLine) :
    closureChart T m 1 q.1.1 (rexp (-k q.2) * q.1.2) =
      .inr (closureCollar T (fun s => k s / m) q) := by
  refine congrArg Sum.inr ?_
  have h1 : -((rexp (-m) : ℂ) * (rexp (-k q.2) * q.1.2)) =
      (rexp (-m - k q.2) : ℂ) * (-q.1.2 : Circle) := by
    rw [sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul, Circle.coe_neg]
    ring
  rw [closurePlanePoint, h1, phase_ofReal_mul (exp_pos _), norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, Real.log_exp, closureCollar]
  refine congrArg _ (Eq.trans ?_ (neg_one_mul _))
  rw [← circleExp_pi, ← Circle.exp_add]
  congr 1
  field_simp
  ring

/-- A point of the closure has two places in the plane. -/
theorem closurePlanePoint_exp (hm : m ≠ 0) (p : Circle) (hz : z ≠ 0) :
    closurePlanePoint T m p (-(rexp m * z)) = closurePlanePoint T m p (-(rexp (-m) * z)) := by
  have h1 (r : ℝ) : phase (-((rexp r : ℂ) * z)) = phase (-z) := by
    rw [← mul_neg]
    exact congrArg Circle.exp (Complex.arg_real_mul (-z) (exp_pos r))
  rw [closurePlanePoint, closurePlanePoint, h1, h1, log_norm_neg_exp_mul _ hz,
    log_norm_neg_exp_mul _ hz]
  refine congrArg _ (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
  field_simp
  push_cast
  ring

/-- **The negative sides of the tori.** -/
theorem cutMap_tubeChart_of_one_lt (h : IsPlaneMap m δ G) (i : Fin 2) (p : Circle)
    (hz : z ∈ thinAnnulus m δ) (h1 : 1 < ‖z‖) :
    cutMap T m G (tubeChart T m i p z) = closureChart T m i p z := by
  fin_cases i
  · refine (cutMap_meridianPoint_of_lt h.pos G p ?_).trans ?_
    · rw [norm_neg_exp_mul]
      exact lt_mul_of_one_lt_right (exp_pos m) h1
    · refine congrArg (fun z : ℂ => Sum.inl (unitPoint (z, (p : ℂ)))) ?_
      rw [mul_neg, neg_neg]
      simpa using exp_mul_exp_neg_mul (-m) z
  · have h2 : ‖-((rexp (-m) : ℂ) * z) - 1 + 1‖ ≤ rexp (-m) + δ := by
      rw [sub_add_cancel, norm_neg_exp_mul]
      exact hz.2.2.2
    refine (cutMap_of_mem_cutPlane G p ⟨h.half_lt_norm_of_mem_thinAnnulus hz,
      (h.norm_lt_of_norm_add_one_le h2).trans (sub_lt_self _ h.delta_pos), ?_⟩).trans ?_
    · rw [sub_add_cancel, norm_neg_exp_mul]
      exact lt_mul_of_one_lt_right (exp_pos (-m)) h1
    · rw [h.eq_add_one _ h2, sub_add_cancel]
      rfl

/-- **The positive sides of the tori.** -/
theorem cutMap_tubeChart_of_lt_one (h : IsPlaneMap m δ G) (i : Fin 2) (p : Circle)
    (hz : z ∈ thinAnnulus m δ) (h1 : ‖z‖ < 1) :
    cutMap T m G (tubeChart T m i p z) = closureChart T m i.rev p z := by
  fin_cases i
  · have h2 : rexp m - δ ≤ ‖-((rexp m : ℂ) * z)‖ := by
      rw [norm_neg_exp_mul]
      exact hz.2.2.1
    refine (cutMap_of_mem_cutPlane G p ⟨?_, ?_, not_le.1 fun h3 => ?_⟩).trans ?_
    · rw [norm_neg]
      linarith [one_lt_norm_of_mem_thinAnnulus hz]
    · rw [norm_neg_exp_mul]
      exact mul_lt_of_lt_one_right (exp_pos m) h1
    · exact (h.norm_lt_of_norm_add_one_le (by linarith [h.delta_pos])).not_ge h2
    · rw [h.eq_self _ h2, closurePlanePoint_exp h.pos.ne' p hz.1]
      rfl
  · refine (cutMap_of_norm_add_one_lt h p ?_).trans ?_
    · rw [sub_add_cancel, norm_neg_exp_mul]
      exact mul_lt_of_lt_one_right (exp_pos (-m)) h1
    · refine congrArg (fun z : ℂ => Sum.inl (unitPoint (z, (p : ℂ)))) ?_
      rw [sub_add_cancel, mul_neg, neg_neg, exp_mul_exp_neg_mul]

end FurtherProofs.SingularDetection
