/-
The meridian of one puncture is the class of a positive turn around it.
-/
import Canon.Lemmas.LinkHomotopy.Plane.Straight
import Canon.Lemmas.LinkHomotopy.Plane.Meridian

/-!
# A positive turn around one puncture

For one puncture at `0` and the base point `1 / 2`, a loop that turns once in the positive sense
around the circle of radius `1 / 2` represents the meridian along the straight arc.
-/

noncomputable section

namespace LinkHomotopy.Plane

open Set unitInterval
open DiscStringLink (puncturedDisc meridianCurve IsArcSystem IsMeridianHom)

/-- For one puncture at `0` and the base point `1 / 2`, every loop that turns once in the
positive sense around the circle of radius `1 / 2` represents the meridian. -/
theorem meridianHom_of_positive_turn {q : Fin 1 → ℂ} (hq : q 0 = 0) {b : puncturedDisc q}
    (hb : (b : ℂ) = 1 / 2) {e : FreeGroup (Fin 1) →* (FundamentalGroup (puncturedDisc q) b)ᵐᵒᵖ}
    (he : IsMeridianHom (fun _ => straightArc (1 / 2) 0) e) (θ : I → ℝ) (hθ : Continuous θ)
    (h0 : θ 0 = 0) (h1 : θ 1 = 2 * Real.pi) (l : Path b b)
    (hl : ∀ t, (l t : ℂ) = 1 / 2 * Circle.exp (θ t)) :
    e (FreeGroup.of 0) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) := by
  have ha : IsArcSystem q (b : ℂ) fun _ => straightArc (1 / 2) 0 := by
    have hS : IsStar q (b : ℂ) (1 / 2) := ⟨by norm_num, by rw [hb]; norm_num,
      fun j => by rw [Subsingleton.elim j 0, hq]; simp,
      fun j => by rw [Subsingleton.elim j 0, hq, hb]; norm_num,
      fun i j _ => Subsingleton.elim i j⟩
    have := hS.isArcSystem
    simpa [hb, Subsingleton.elim _ (0 : Fin 1), hq] using this
  have hτ : ∀ j, IsMeridianAt q (straightArc (1 / 2) 0) j 0 := fun j => by
    rw [Subsingleton.elim j 0, IsMeridianAt, hq]
    refine ⟨by norm_num [straightArc], fun z hz => ?_, fun i hi => absurd (Subsingleton.elim i 0) hi,
      fun t _ => ?_⟩
    · simp [straightArc] at hz ⊢
      linarith
    · simp only [straightArc, ContinuousMap.coe_mk, Metric.mem_closedBall, dist_zero_right,
        sub_zero, Icc.coe_zero, zero_smul, add_zero, zero_sub,
        show (1 / 2 : ℂ) + (t : ℝ) • -(1 / 2) = ((1 - (t : ℝ)) : ℝ) • (1 / 2 : ℂ) by module]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])
  rw [(isMeridianHom_iff ha hτ).1 he 0]
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2 ?_))
  let ψ : I → ℝ := fun t => 2 * Real.pi * (max 0 (min 1 (3 * (t : ℝ) - 1)))
  have hψ : Continuous ψ := by fun_prop
  have hm : ∀ t : I, meridianCurve (straightArc (1 / 2) 0) (q 0) 0 t =
      1 / 2 * Circle.exp (ψ t) := fun t => by
    simp only [meridianCurve, hq, straightArc, ContinuousMap.coe_mk, Icc.coe_zero, mul_zero,
      Set.projIcc_left, zero_smul, add_zero, sub_zero, zero_add]
    split_ifs with u v
    · simp [ψ, max_eq_left ((min_le_right _ _).trans (by linarith : 3 * (t : ℝ) - 1 ≤ 0))]
    · simp [ψ, min_eq_right (by linarith : 3 * (t : ℝ) - 1 ≤ 1),
        max_eq_right (by linarith : 0 ≤ 3 * (t : ℝ) - 1)]
    · simp [ψ, min_eq_left (by linarith : (1 : ℝ) ≤ 3 * (t : ℝ) - 1)]
  have hmem : ∀ x : ℝ, (1 / 2 : ℂ) * Circle.exp x ∈ puncturedDisc q := fun x => by
    refine ⟨by simp; norm_num, fun ⟨j, e⟩ => ?_⟩
    rw [Subsingleton.elim j 0, hq] at e
    simpa [eq_comm] using e
  refine ⟨{ toFun := fun w => ⟨1 / 2 * Circle.exp ((1 - (w.1 : ℝ)) * ψ w.2 + (w.1 : ℝ) * θ w.2),
              hmem _⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun t => Subtype.ext (by
              simpa [meridianPath_apply] using (hm t).symm)
            map_one_left := fun t => Subtype.ext (by simp [hl])
            prop' := fun w t ht => Subtype.ext ?_ }⟩
  rcases ht with rfl | rfl
  · simp [ψ, h0, hb]
  · have hψ1 : ψ 1 = 2 * Real.pi := by norm_num [ψ]
    show (1 / 2 : ℂ) * Circle.exp ((1 - (w : ℝ)) * ψ 1 + (w : ℝ) * θ 1) =
      meridianCurve (straightArc (1 / 2) 0) (q 0) 0 ((1 : I) : ℝ)
    rw [hm, h1, hψ1, show (1 - (w : ℝ)) * (2 * Real.pi) + (w : ℝ) * (2 * Real.pi) = 2 * Real.pi by ring,
      Circle.exp_two_pi]

end LinkHomotopy.Plane

end
