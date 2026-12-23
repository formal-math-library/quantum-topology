import Canon.Lemmas.FundamentalGroup.GreatCircle

/-!
# Loops in the complement of a great circle

The fundamental group of the complement of the great circle `x 2 = x 3 = 0` of the 3-sphere is
infinite cyclic (`Sphere3.fundamentalGroupGreatCircleCompl`).  This file computes the integer of
a loop: it is the winding number of the last two coordinates around the origin, and it can be read
off from any continuous choice of the angle of `(x 2, x 3)` along the loop.

* `FurtherProofs.DInvariant.Sphere3.fundamentalGroupGreatCircleCompl_mk`: the integer of a loop is
  the winding number of its projection to the circle.
* `FurtherProofs.DInvariant.Sphere3.fundamentalGroupGreatCircleCompl_eq_iff`: the integer of a
  loop from a lift of the angle.
* `FurtherProofs.DInvariant.Sphere3.toCircle_eq_exp`: the projection of a point given in polar
  form.
* `FurtherProofs.DInvariant.Sphere3.groupEquivOfEq`: the same identification with the integers for
  the complement of any set that is equal to the great circle, with the corresponding evaluation
  lemmas. -/

open unitInterval

namespace FurtherProofs.DInvariant.Sphere3

open _root_.Sphere3

open Metric

/-- The integer of a loop in the complement of the great circle is the winding number of its
projection to the unit circle. -/
theorem fundamentalGroupGreatCircleCompl_mk (x : ↥(greatCircleᶜ)) (γ : Path x x) :
    fundamentalGroupGreatCircleCompl x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Circle.fundamentalGroupEquiv (toCircle x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map toCircle.continuous))) :=
  rfl

/-- The integer of a loop `γ` in the complement of the great circle, from a continuous choice
`Θ` of the angle of the last two coordinates along the loop: it is `k` exactly when
`Θ 1 = Θ 0 + k * 2π`. -/
theorem fundamentalGroupGreatCircleCompl_eq_iff {x : ↥(greatCircleᶜ)} (γ : Path x x)
    (Θ : C(I, ℝ)) (hΘ : ∀ s, Circle.exp (Θ s) = toCircle (γ s)) (k : ℤ) :
    fundamentalGroupGreatCircleCompl x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Θ 1 = Θ 0 + k * (2 * Real.pi) := by
  rw [fundamentalGroupGreatCircleCompl_mk]
  exact Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map toCircle.continuous) Θ hΘ k

/-- The projection to the unit circle of a point of the complement of the great circle whose
last two coordinates are `ρ cos θ` and `ρ sin θ` with `ρ > 0` is `exp θ`. -/
theorem toCircle_eq_exp (x : ↥(greatCircleᶜ)) {ρ θ : ℝ} (hρ : 0 < ρ)
    (h2 : x.1.1 2 = ρ * Real.cos θ) (h3 : x.1.1 3 = ρ * Real.sin θ) :
    toCircle x = Circle.exp θ := by
  apply Circle.ext
  show ((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = Circle.exp θ
  have h : x.1.1 2 ^ 2 + x.1.1 3 ^ 2 = ρ ^ 2 := by
    rw [h2, h3]
    have := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [h, Real.sqrt_sq hρ.le, h2, h3, Circle.coe_exp]
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re]
    field_simp
  · simp [Complex.exp_ofReal_mul_I_im]
    field_simp

/-- The complement of the great circle is path connected. -/
instance : PathConnectedSpace ↥(greatCircleᶜ) := by
  refine ⟨⟨ofCircle 1⟩, fun x y => ?_⟩
  have h : ∀ x : ↥(greatCircleᶜ), Joined (ofCircle (toCircle x)) x := fun x =>
    ⟨{ toFun := fun t => deformation (t, x)
       continuous_toFun := by fun_prop
       source' := deformation_zero x
       target' := deformation_one x }⟩
  have hc : Joined (ofCircle (toCircle x)) (ofCircle (toCircle y)) :=
    ⟨(PathConnectedSpace.somePath (toCircle x) (toCircle y)).map ofCircle.continuous⟩
  exact ((h x).symm.trans hc).trans (h y)

variable {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The complement of a set equal to the great circle, identified with the complement of the
great circle (the identity on points). -/
def complHomeomorph (hA : A = greatCircle) : ↥(Aᶜ) ≃ₜ ↥(greatCircleᶜ) :=
  Homeomorph.setCongr (congrArg compl hA)

/-- The complement of a set equal to the great circle is path connected. -/
theorem pathConnectedSpace_compl (hA : A = greatCircle) : PathConnectedSpace ↥(Aᶜ) :=
  (complHomeomorph hA).symm.surjective.pathConnectedSpace (complHomeomorph hA).symm.continuous

/-- The fundamental group of the complement of a set equal to the great circle is infinite
cyclic, at every base point. -/
noncomputable def groupEquivOfEq (hA : A = greatCircle) (x : ↥(Aᶜ)) :
    FundamentalGroup ↥(Aᶜ) x ≃* Multiplicative ℤ :=
  (FundamentalGroup.mulEquivOfHomotopyEquiv (complHomeomorph hA).toHomotopyEquiv x).trans
    (fundamentalGroupGreatCircleCompl _)

theorem groupEquivOfEq_mk (hA : A = greatCircle) {x : ↥(Aᶜ)} (γ : Path x x) :
    groupEquivOfEq hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      fundamentalGroupGreatCircleCompl (complHomeomorph hA x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (γ.map (complHomeomorph hA).continuous))) :=
  rfl

/-- The integer of a loop in the complement, from a polar form of its last two coordinates:
if they are `ρ cos Θ` and `ρ sin Θ` along the loop, with `ρ > 0` and `Θ` continuous, the integer
is `k` exactly when `Θ 1 = Θ 0 + k * 2π`. -/
theorem groupEquivOfEq_eq_iff (hA : A = greatCircle) {x : ↥(Aᶜ)} (γ : Path x x) (Θ : C(I, ℝ))
    (ρ : I → ℝ) (hρ : ∀ s, 0 < ρ s) (h2 : ∀ s, (γ s).1.1 2 = ρ s * Real.cos (Θ s))
    (h3 : ∀ s, (γ s).1.1 3 = ρ s * Real.sin (Θ s)) (k : ℤ) :
    groupEquivOfEq hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Θ 1 = Θ 0 + k * (2 * Real.pi) := by
  rw [groupEquivOfEq_mk]
  exact fundamentalGroupGreatCircleCompl_eq_iff _ Θ
    (fun s => (toCircle_eq_exp _ (hρ s) (h2 s) (h3 s)).symm) k

/-- The commutator subgroup of the fundamental group of the complement of a set equal to the
great circle is trivial: the group is abelian. -/
theorem commutator_eq_bot (hA : A = greatCircle) (x : ↥(Aᶜ)) :
    commutator (FundamentalGroup ↥(Aᶜ) x) = ⊥ := by
  rw [commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff']
  intro a
  rw [Subgroup.mem_center_iff]
  intro b
  apply (groupEquivOfEq hA x).injective
  rw [map_mul, map_mul, mul_comm]

end FurtherProofs.DInvariant.Sphere3
