/-
No isotopy of the plane turns the unit circle round.
-/
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.FundamentalGroup.CircleIndex

/-!
# The unit circle of the plane and its reverse

A homeomorphism of the plane that is isotopic to the identity cannot carry the unit circle onto
itself with the direction reversed.  Along the isotopy the direction from the image of the origin
to the image of a point of the circle has degree one as a map of the circle, while at the end it
would have degree minus one or zero.

## Main results

* `Knot.not_isotopic_plane_circle_reverse`: for a homeomorphism `g` of `ℂ` isotopic to the
  identity and a continuous surjective `θ : ℝ → ℝ` that commutes with the translation by `2π`,
  the equations `g (exp (i t)) = exp (-i θ(t))` do not all hold.
-/

namespace Knot

open scoped unitInterval

/-- **The plane circle cannot be turned round.**  Let `g` be a homeomorphism of the plane
isotopic to the identity and `θ` a continuous surjective map of the line to itself that commutes
with the translation by `2π`.  Then `g` does not carry the point of the unit circle at the angle
`t` to the point at the angle `-θ(t)` for every `t`. -/
theorem not_isotopic_plane_circle_reverse {g : ℂ ≃ₜ ℂ} (hg : (Homeomorph.refl ℂ).IsotopicB g)
    {θ : ℝ → ℝ} (hθc : Continuous θ) (hθs : Function.Surjective θ)
    (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) :
    ¬ ∀ t : ℝ, g ((Circle.exp t : Circle) : ℂ) = ((Circle.exp (-θ t) : Circle) : ℂ) := by
  intro h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  -- the direction from the image of the origin to the image of a point of the circle
  have hne : ∀ p : I × Circle, F (p.1, (p.2 : ℂ)) - F (p.1, 0) ≠ 0 := by
    intro p e
    exact Circle.coe_ne_zero p.2 ((hF p.1).injective (sub_eq_zero.1 e))
  have hcont : Continuous fun p : I × Circle => F (p.1, (p.2 : ℂ)) - F (p.1, 0) := by fun_prop
  have hne1 : ∀ z : Circle, g (z : ℂ) - g 0 ≠ 0 := by
    intro z e
    exact Circle.coe_ne_zero z (g.injective (sub_eq_zero.1 e))
  have hcont1 : Continuous fun z : Circle => g (z : ℂ) - g 0 := by fun_prop
  have d1 : Circle.degree (Circle.unitVectorMap _ hcont1 hne1) = 1 := by
    rw [← Circle.degree_id]
    refine (Circle.degree_eq_of_homotopic ⟨⟨Circle.unitVectorMap _ hcont hne, fun z => ?_,
      fun z => ?_⟩⟩).symm
    · exact Circle.ext (by simp [Circle.coe_unitVector, h0, Circle.norm_coe])
    · exact Circle.ext (by simp [Circle.coe_unitVector, h1])
  -- the image of the origin is off the circle
  have hc : ‖g 0‖ ≠ 1 := by
    intro hc
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = g 0 := ⟨⟨g 0, mem_sphere_zero_iff_norm.2 hc⟩, rfl⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective w
    obtain ⟨t, ht⟩ := hθs (-u)
    have e : g ((Circle.exp t : Circle) : ℂ) = g 0 := by
      rw [h, ht, neg_neg, hw]
    exact Circle.coe_ne_zero _ (g.injective e)
  have hψ : ∀ w : Circle, (w : ℂ) - g 0 ≠ 0 := by
    intro w e
    apply hc
    rw [← sub_eq_zero.1 e, Circle.norm_coe]
  have hcontψ : Continuous fun w : Circle => (w : ℂ) - g 0 := by fun_prop
  -- its direction seen from the circle has degree one or zero
  have dψ : Circle.degree (Circle.unitVectorMap _ hcontψ hψ) = 1 ∨
      Circle.degree (Circle.unitVectorMap _ hcontψ hψ) = 0 := by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · left
      have hne' : ∀ p : I × Circle, (p.2 : ℂ) - (p.1 : ℝ) * g 0 ≠ 0 := by
        intro p e
        have e' : ‖(p.2 : ℂ)‖ = ‖((p.1 : ℝ) : ℂ) * g 0‖ := by rw [sub_eq_zero.1 e]
        rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.2.1] at e'
        nlinarith [p.1.2.1, p.1.2.2, norm_nonneg (g 0)]
      have hcont' : Continuous fun p : I × Circle => (p.2 : ℂ) - (p.1 : ℝ) * g 0 := by fun_prop
      rw [← Circle.degree_id]
      refine (Circle.degree_eq_of_homotopic ⟨⟨Circle.unitVectorMap _ hcont' hne', fun z => ?_,
        fun z => ?_⟩⟩).symm
      · exact Circle.ext (by simp [Circle.coe_unitVector, Circle.norm_coe])
      · exact Circle.ext (by simp [Circle.coe_unitVector])
    · right
      have hne' : ∀ p : I × Circle, (p.1 : ℝ) * (p.2 : ℂ) - g 0 ≠ 0 := by
        intro p e
        have e' : ‖((p.1 : ℝ) : ℂ) * (p.2 : ℂ)‖ = ‖g 0‖ := by rw [sub_eq_zero.1 e]
        rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg p.1.2.1] at e'
        nlinarith [p.1.2.1, p.1.2.2]
      have hcont' : Continuous fun p : I × Circle => (p.1 : ℝ) * (p.2 : ℂ) - g 0 := by fun_prop
      have hg0 : (0 : ℂ) - g 0 ≠ 0 := by
        intro e
        rw [zero_sub, neg_eq_zero] at e
        rw [e, norm_zero] at hgt
        linarith
      rw [← Circle.degree_const (Circle.unitVector _ hg0)]
      refine (Circle.degree_eq_of_homotopic ⟨⟨Circle.unitVectorMap _ hcont' hne', fun z => ?_,
        fun z => ?_⟩⟩).symm
      · exact Circle.ext (by simp [Circle.coe_unitVector])
      · exact Circle.ext (by simp [Circle.coe_unitVector])
  -- a lift of the second direction gives a lift of the first, run backwards
  obtain ⟨Φ, hΦ⟩ := Circle.exists_lift (Circle.unitVectorMap _ hcontψ hψ)
  have hlift : ∀ t, Circle.exp (Φ (-θ t)) = Circle.unitVectorMap _ hcont1 hne1 (Circle.exp t) := by
    intro t
    rw [hΦ, Circle.unitVectorMap_apply, Circle.unitVectorMap_apply]
    exact Circle.unitVector_congr (by rw [h t]) _ _
  have hcl : Continuous fun t => Φ (-θ t) := Φ.continuous.comp hθc.neg
  have hstep : Φ (-θ (0 + 2 * Real.pi)) = Φ (-θ 0) +
      ((-Circle.degree (Circle.unitVectorMap _ hcontψ hψ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have e := Circle.lift_add_int_mul Φ.continuous hΦ (-θ 0) (-1)
    rw [hθ]
    push_cast at e ⊢
    rw [show -(θ 0 + 2 * Real.pi) = -θ 0 + -1 * (2 * Real.pi) by ring, e]
    ring
  have d2 := Circle.degree_eq_of_lift hcl hlift hstep
  rw [d1] at d2
  rcases dψ with dψ | dψ
  · rw [dψ] at d2
    norm_num at d2
  · rw [dψ] at d2
    norm_num at d2

end Knot
