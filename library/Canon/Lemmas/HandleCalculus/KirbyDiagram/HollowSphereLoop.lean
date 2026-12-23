/-
The boundary of a hollow ball with a hole is not simply connected.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Kirby.DottedBasic

/-!
# The boundary of a hollow ball with a hole is not simply connected

* `HandleCalculus.exists_infinite_fundamentalGroup_hollowSphere`: with a hole, the fundamental
  group of a hollow sphere is infinite, since it retracts onto a circle round the hole.
* `HandleCalculus.eq_empty_of_simplyConnectedSpace_hollowSphere`: a hollow sphere that is simply
  connected has no hole.
-/

open Metric Set
open scoped Manifold

namespace HandleCalculus

/-- With a hole, the fundamental group of a hollow sphere is infinite at some point. -/
theorem exists_infinite_fundamentalGroup_hollowSphere {S : Set ℂ} {ε : ℝ}
    (hS : Kirby.IsDotConfiguration S ε) (hne : S.Nonempty) :
    ∃ x, Infinite (FundamentalGroup (Kirby.hollowSphere S ε) x) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨-, hε, hlt, hsep⟩ := hS
  let z : Kirby.hollowSphere S ε → ℂ := fun x => Kirby.secondCoord x - a
  have hz : ∀ x, z x ≠ 0 := fun x h => by
    have h1 := x.2.1.2 a ha
    rw [show Kirby.secondCoord x - a = z x from rfl, h, norm_zero] at h1
    linarith
  have hzc : Continuous z :=
    (Kirby.continuous_secondCoord.comp continuous_subtype_val).sub continuous_const
  let r : C(Kirby.hollowSphere S ε, Circle) := ⟨fun x => ⟨z x / (‖z x‖ : ℂ),
    mem_sphere_zero_iff_norm.2 (by simp [hz x])⟩, Continuous.subtype_mk (hzc.div
      (Complex.continuous_ofReal.comp hzc.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hz x))) _⟩
  let q : Circle → EuclideanSpace ℝ (Fin 4) := fun u =>
    !₂[0, 0, (a + ε * u).re, (a + ε * u).im]
  have hqw : ∀ u, Kirby.secondCoord (q u) = a + ε * u := fun u => by
    apply Complex.ext <;> simp [q, Kirby.secondCoord]
  have hqn : ∀ u, ‖q u‖ ≤ 1 := fun u => by
    have h1 : ‖a + ε * (u : ℂ)‖ ≤ 1 := (norm_add_le _ _).trans (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hε.le]
      exact (hlt a ha).le)
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at h1
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp [q] at h1 ⊢
    nlinarith
  have hqS : ∀ u, q u ∈ Kirby.hollowSphere S ε := fun u => by
    have h1 : ‖Kirby.secondCoord (q u) - a‖ = ε := by
      rw [hqw, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hε.le]
    refine ⟨⟨hqn u, fun b hb => ?_⟩, Or.inr ⟨a, ha, h1⟩⟩
    by_cases hab : b = a
    · exact hab ▸ h1.ge
    · have h2 := norm_sub_le_norm_sub_add_norm_sub b (Kirby.secondCoord (q u)) a
      rw [h1, norm_sub_rev b (Kirby.secondCoord (q u))] at h2
      linarith [hsep b hb a ha hab]
  let ι : C(Circle, Kirby.hollowSphere S ε) := ⟨fun u => ⟨q u, hqS u⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop⟩
  have hid : ∀ u, r (ι u) = u := fun u => by
    have e1 : z (ι u) = ε * u := by
      show Kirby.secondCoord (q u) - a = _
      rw [hqw, add_sub_cancel_left]
    apply Subtype.ext
    show z (ι u) / (‖z (ι u)‖ : ℂ) = (u : ℂ)
    rw [e1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hε.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hε.ne')]
  have hinj : Function.Injective (FundamentalGroup.map ι (1 : Circle)) := by
    refine Function.LeftInverse.injective (g := FundamentalGroup.mapOfEq r (hid 1)) fun γ => ?_
    induction γ using Quotient.inductionOn with
    | h γ =>
      rw [FundamentalGroup.mapOfEq_apply]
      show ((Path.Homotopic.Quotient.mk γ).map ι |>.map r).cast _ _ = Path.Homotopic.Quotient.mk γ
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast _ (hid 1).symm (hid 1).symm]
      refine congrArg _ ?_
      apply Path.ext
      funext t
      exact hid (γ t)
  have : Infinite (FundamentalGroup Circle 1) :=
    Infinite.of_injective _ (Circle.fundamentalGroupEquiv 1).symm.injective
  exact ⟨ι 1, Infinite.of_injective _ hinj⟩

/-- A hollow sphere that is simply connected has no hole. -/
theorem eq_empty_of_simplyConnectedSpace_hollowSphere {S : Set ℂ} {ε : ℝ}
    (hS : Kirby.IsDotConfiguration S ε) [SimplyConnectedSpace (Kirby.hollowSphere S ε)] :
    S = ∅ := by
  by_contra hne
  obtain ⟨x, _⟩ :=
    exists_infinite_fundamentalGroup_hollowSphere hS (nonempty_iff_ne_empty.2 hne)
  exact not_subsingleton (FundamentalGroup (Kirby.hollowSphere S ε) x) inferInstance

end HandleCalculus
