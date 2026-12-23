/-
Values of loops in the fundamental group of the complement of a great circle of the 3-sphere.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.CircleIndex

/-!
# Loops in the complement of a great circle

The fundamental group of the complement of the great circle `x 2 = x 3 = 0` of the 3-sphere is
infinite cyclic (`Sphere3.fundamentalGroupGreatCircleCompl`).  This file computes the integer of
a loop: it is the winding number of the last two coordinates around the origin, and it can be read
off from any continuous choice of the angle of `(x 2, x 3)` along the loop.

* `Sphere3.fundamentalGroupGreatCircleCompl_mk`: the integer of a loop is the winding number of
  its projection to the circle.
* `Sphere3.fundamentalGroupGreatCircleCompl_eq_iff`: the integer of a loop from a lift of the
  angle.
* `Sphere3.toCircle_eq_exp`: the projection of a point given in polar form.
* `Sphere3.fundamentalGroupGreatCircleCompl_transport`: independence of the base point.
* `Sphere3.groupEquivOfEq`: the same identification with the integers for the complement of any
  set that is equal to the great circle, with the corresponding evaluation lemmas.
* `Sphere3.fundamentalGroupGreatCircleCompl_of_hasFDerivAt_pos`,
  `Sphere3.fundamentalGroupGreatCircleCompl_of_hasFDerivAt_neg`: the integer of the image of the
  unit circle under a map of the plane that meets the great circle only at the origin, from the
  sign of the determinant of its derivative there.
-/

open unitInterval

namespace Sphere3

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

/-- The identification of the fundamental group of the complement of the great circle with the
integers does not depend on the base point: moving a class along a path keeps its integer. -/
theorem fundamentalGroupGreatCircleCompl_transport {x y : ↥(greatCircleᶜ)} (δ : Path x y)
    (g : FundamentalGroup ↥(greatCircleᶜ) x) :
    fundamentalGroupGreatCircleCompl y (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      fundamentalGroupGreatCircleCompl x g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, fundamentalGroupGreatCircleCompl_mk,
    fundamentalGroupGreatCircleCompl_mk]
  have h : (δ.symm.trans (γ.trans δ)).map toCircle.continuous =
      (δ.map toCircle.continuous).symm.trans
        ((γ.map toCircle.continuous).trans (δ.map toCircle.continuous)) := by
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rw [h, ← FundamentalGroup.fundamentalGroupMulEquivOfPath_mk,
    Circle.fundamentalGroupEquiv_transport]

/-- The last two coordinates of a point of the complement of the great circle, read as a complex
number, are a positive multiple of its projection to the unit circle. -/
theorem coord_eq_radius_mul_toCircle (x : ↥(greatCircleᶜ)) :
    (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = (radius x : ℝ) * (toCircle x : ℂ) := by
  have hr : ((radius x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (radius_pos x).ne'
  show (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = (radius x : ℝ) *
    (((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) * (⟨x.1.1 2, x.1.1 3⟩ : ℂ))
  rw [← mul_assoc]
  have : ((radius x : ℝ) : ℂ) * ((Real.sqrt (x.1.1 2 ^ 2 + x.1.1 3 ^ 2))⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul]
    show ((radius x * (radius x)⁻¹ : ℝ) : ℂ) = 1
    rw [mul_inv_cancel₀ (radius_pos x).ne', Complex.ofReal_one]
  rw [this, one_mul]

/-- The meridian of a disc transverse to the great circle, positive case.  Let `γ` be a loop in
the complement of the great circle whose last two coordinates, read as a complex number, are
`h (e^{2πis})`, where `h` is a continuous map of the plane that vanishes in the closed unit disc
only at the origin and is real-differentiable there with a derivative of positive determinant.
Then the integer of `γ` is `1`. -/
theorem fundamentalGroupGreatCircleCompl_of_hasFDerivAt_pos {h : ℂ → ℂ} (hc : Continuous h)
    (h0 : h 0 = 0) (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) {A : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt h A 0)
    (hdet : 0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re)
    {x : ↥(greatCircleᶜ)} (γ : Path x x)
    (hγ : ∀ s : I, (⟨(γ s).1.1 2, (γ s).1.1 3⟩ : ℂ) =
      h (Complex.exp (2 * Real.pi * s * Complex.I))) :
    fundamentalGroupGreatCircleCompl x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  rw [fundamentalGroupGreatCircleCompl_mk]
  refine Circle.winding_of_hasFDerivAt_pos hc h0 hne hA hdet _ fun s => ?_
  exact ⟨radius (γ s), radius_pos _, (hγ s).symm.trans (coord_eq_radius_mul_toCircle _)⟩

/-- The meridian of a disc transverse to the great circle, negative case: as
`fundamentalGroupGreatCircleCompl_of_hasFDerivAt_pos`, with a derivative of negative
determinant; the integer of the loop is then `-1`. -/
theorem fundamentalGroupGreatCircleCompl_of_hasFDerivAt_neg {h : ℂ → ℂ} (hc : Continuous h)
    (h0 : h 0 = 0) (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) {A : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt h A 0)
    (hdet : (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re < 0)
    {x : ↥(greatCircleᶜ)} (γ : Path x x)
    (hγ : ∀ s : I, (⟨(γ s).1.1 2, (γ s).1.1 3⟩ : ℂ) =
      h (Complex.exp (2 * Real.pi * s * Complex.I))) :
    fundamentalGroupGreatCircleCompl x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (-1) := by
  rw [fundamentalGroupGreatCircleCompl_mk]
  refine Circle.winding_of_hasFDerivAt_neg hc h0 hne hA hdet _ fun s => ?_
  exact ⟨radius (γ s), radius_pos _, (hγ s).symm.trans (coord_eq_radius_mul_toCircle _)⟩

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

@[simp]
theorem coe_complHomeomorph (hA : A = greatCircle) (x : ↥(Aᶜ)) :
    ((complHomeomorph hA x : ↥(greatCircleᶜ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x :=
  rfl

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

/-- The identification with the integers does not depend on the base point. -/
theorem groupEquivOfEq_transport (hA : A = greatCircle) {x y : ↥(Aᶜ)} (δ : Path x y)
    (g : FundamentalGroup ↥(Aᶜ) x) :
    groupEquivOfEq hA y (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      groupEquivOfEq hA x g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, groupEquivOfEq_mk]
  have h : (δ.symm.trans (γ.trans δ)).map (complHomeomorph hA).continuous =
      (δ.map (complHomeomorph hA).continuous).symm.trans
        ((γ.map (complHomeomorph hA).continuous).trans
          (δ.map (complHomeomorph hA).continuous)) := by
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rw [h, ← FundamentalGroup.fundamentalGroupMulEquivOfPath_mk,
    fundamentalGroupGreatCircleCompl_transport]
  rfl

/-- The meridian of a disc transverse to the great circle, positive case, in the complement of
a set equal to the great circle: see `fundamentalGroupGreatCircleCompl_of_hasFDerivAt_pos`. -/
theorem groupEquivOfEq_of_hasFDerivAt_pos (hA : A = greatCircle) {h : ℂ → ℂ}
    (hc : Continuous h) (h0 : h 0 = 0) (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0)
    {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt h D 0)
    (hdet : 0 < (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re)
    {x : ↥(Aᶜ)} (γ : Path x x)
    (hγ : ∀ s : I, (⟨(γ s).1.1 2, (γ s).1.1 3⟩ : ℂ) =
      h (Complex.exp (2 * Real.pi * s * Complex.I))) :
    groupEquivOfEq hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  rw [groupEquivOfEq_mk]
  exact fundamentalGroupGreatCircleCompl_of_hasFDerivAt_pos hc h0 hne hD hdet _ hγ

/-- The meridian of a disc transverse to the great circle, negative case, in the complement of
a set equal to the great circle: see `fundamentalGroupGreatCircleCompl_of_hasFDerivAt_neg`. -/
theorem groupEquivOfEq_of_hasFDerivAt_neg (hA : A = greatCircle) {h : ℂ → ℂ}
    (hc : Continuous h) (h0 : h 0 = 0) (hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0)
    {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt h D 0)
    (hdet : (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re < 0)
    {x : ↥(Aᶜ)} (γ : Path x x)
    (hγ : ∀ s : I, (⟨(γ s).1.1 2, (γ s).1.1 3⟩ : ℂ) =
      h (Complex.exp (2 * Real.pi * s * Complex.I))) :
    groupEquivOfEq hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (-1) := by
  rw [groupEquivOfEq_mk]
  exact fundamentalGroupGreatCircleCompl_of_hasFDerivAt_neg hc h0 hne hD hdet _ hγ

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

/-- Two loops with the same underlying points, in the complements of two sets that are both
equal to the great circle, have the same integer. -/
theorem groupEquivOfEq_congr {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : A = greatCircle) (hB : B = greatCircle) {x : ↥(Aᶜ)} {y : ↥(Bᶜ)} (γ : Path x x)
    (δ : Path y y) (h : ∀ s, ((γ s : ↥(Aᶜ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = δ s) :
    groupEquivOfEq hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      groupEquivOfEq hB y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
  subst hA
  subst hB
  have hxy : x = y := by
    apply Subtype.ext
    have := h 0
    rwa [γ.source, δ.source] at this
  subst hxy
  have hγδ : γ = δ := Path.ext (funext fun s => Subtype.ext (h s))
  rw [hγδ]

end Sphere3
