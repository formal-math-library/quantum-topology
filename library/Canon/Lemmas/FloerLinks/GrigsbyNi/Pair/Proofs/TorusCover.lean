/-
Lemmas only: the covers of the solid torus around a great circle by the plane times the height.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# The plane times the height over the complement of a great circle

The `a` times twisted tube of the great circle, read at the angle `2π t`, covers the complement
of the other great circle by `ℂ × ℝ`, the whole raises of the height being the deck
transformations.  The covers for different `a` differ by twists of the plane along the height, so
one is carried to another by a twist of this complement.

## Main definitions

* `FloerLinks.GrigsbyNi.torusProj`, `FloerLinks.GrigsbyNi.twistCover`
* `FloerLinks.GrigsbyNi.offAxis`, `FloerLinks.GrigsbyNi.twistMap`

## Main results

* `FloerLinks.GrigsbyNi.torusProj_eq_iff`
* `FloerLinks.GrigsbyNi.twistMap_torusProj`, `FloerLinks.GrigsbyNi.contMDiffAt_twistMap`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- The height as an angle, put in front of the point of the plane. -/
def angleCoords : (ℂ × ℝ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).trans
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π) Real.two_pi_pos.ne')).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ))

/-- The coordinates are the height as an angle and the point of the plane. -/
@[simp] theorem angleCoords_apply (p : ℂ × ℝ) : angleCoords p = (2 * π * p.2, p.1) := rfl

/-- The point `(z, t)` of the `a` times twisted tube of the great circle at the angle `2π t`. -/
def torusProj (a : ℤ) (p : ℂ × ℝ) : SphereThree := SphereTube.tubeMap a (angleCoords p)

/-- The twist of `a` turns in each height. -/
def twistCover (a : ℤ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (((Circle.exp (2 * π * (a * p.2)) : Circle) : ℂ) * p.1, p.2)

/-- A twist keeps the distance from the axis. -/
@[simp] theorem norm_twistCover_fst (a : ℤ) (p : ℂ × ℝ) : ‖(twistCover a p).1‖ = ‖p.1‖ := by
  rw [twistCover, norm_mul, Circle.norm_coe, one_mul]

/-- Twists add in the covers. -/
theorem torusProj_twistCover (a b : ℤ) (p : ℂ × ℝ) :
    torusProj b (twistCover a p) = torusProj (a + b) p := by
  refine Subtype.ext ?_
  show SphereTube.tubeFun b (angleCoords (twistCover a p)) =
    SphereTube.tubeFun (a + b) (angleCoords p)
  have hρ : SphereTube.rho (angleCoords (twistCover a p)) = SphereTube.rho (angleCoords p) := by
    unfold SphereTube.rho
    simp
  have hw : SphereTube.twist b (angleCoords (twistCover a p)) =
      SphereTube.twist (a + b) (angleCoords p) := by
    simp only [SphereTube.twist, angleCoords_apply, twistCover, Circle.coe_exp]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  unfold SphereTube.tubeFun
  rw [hρ, hw]
  rfl

/-- The covers do not see whole raises. -/
theorem torusProj_add_int (a : ℤ) (p : ℂ × ℝ) (j : ℤ) :
    torusProj a (p.1, p.2 + j) = torusProj a p := by
  have h : Periodic (fun x : ℝ => SphereTube.tubeMap a (x, p.1)) (2 * π) := fun x =>
    SphereTube.tubeMap_add_two_pi a x p.1
  show SphereTube.tubeMap a (2 * π * (p.2 + j), p.1) = _
  rw [mul_add, mul_comm (2 * π) (j : ℝ)]
  exact h.int_mul j _

/-- Two points lie over one exactly when they differ by a whole raise. -/
theorem torusProj_eq_iff (a : ℤ) {p q : ℂ × ℝ} :
    torusProj a p = torusProj a q ↔ ∃ j : ℤ, q = (p.1, p.2 + j) := by
  refine ⟨fun h => ?_, fun ⟨j, hj⟩ => by rw [hj, torusProj_add_int]⟩
  obtain ⟨hw, m, hm⟩ := SphereTube.tubeMap_injective a h
  refine ⟨-m, Prod.ext hw.symm (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)⟩
  simp only [angleCoords_apply] at hm
  push_cast
  linarith

/-- The covers are smooth. -/
theorem contMDiff_torusProj (a : ℤ) : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (torusProj a) := by
  have h := (SphereTube.tube a).contMDiff_self 0
  exact h.comp angleCoords.contDiff.contMDiff

/-- The differential of a cover is bijective. -/
theorem bijective_mfderiv_torusProj (a : ℤ) (p : ℂ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (torusProj a) p) := by
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (SphereTube.tubeMap a) (angleCoords p)) := by
    exact (SphereTube.tube a).mfderiv_self_injective 0 (angleCoords p)
  have hd : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (torusProj a) p =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (SphereTube.tubeMap a) (angleCoords p)).comp
        (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ × ℂ) angleCoords p) :=
    mfderiv_comp p (((SphereTube.tube a).contMDiff_self 0).mdifferentiableAt (by simp))
      angleCoords.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, angleCoords.fderiv] at hd
  have hinj' : Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (torusProj a) p) := by
    rw [hd]
    exact hinj.comp angleCoords.injective
  exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (torusProj a) p).toLinearMap)
    (show Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)).1 hinj'⟩

/-- The covers are local diffeomorphisms. -/
theorem isLocalDiffeomorph_torusProj (a : ℤ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (torusProj a) := fun p =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => (contMDiff_torusProj a).contMDiffAt)
    (bijective_mfderiv_torusProj a p)

/-- The complement of the great circle on which the first two coordinates vanish. -/
def offAxis : Set SphereThree :=
  {x | SphereTube.zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0}

/-- The complement of the great circle is open. -/
theorem isOpen_offAxis : IsOpen offAxis :=
  isOpen_ne_fun (SphereTube.differentiable_zCoord.continuous.comp continuous_subtype_val)
    continuous_const

/-- The covers fill the complement of the great circle. -/
theorem range_torusProj (a : ℤ) : range (torusProj a) = offAxis := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, rfl⟩
    show SphereTube.zCoord (SphereTube.tubeFun a (angleCoords p)) ≠ 0
    rw [← norm_ne_zero_iff, SphereTube.norm_zCoord_tubeFun]
    exact (inv_pos.2 (SphereTube.rho_pos _)).ne'
  · set y : EuclideanSpace ℝ (Fin 4) := (x : EuclideanSpace ℝ (Fin 4))
    set u := SphereTube.zCoord y
    have hu : 0 < ‖u‖ := norm_pos_iff.2 hx
    set θ : ℝ := u.arg / (2 * π)
    set z : ℂ := SphereTube.wCoord y / (‖u‖ : ℂ)
    have hy : ‖u‖ ^ 2 + ‖SphereTube.wCoord y‖ ^ 2 = 1 := by
      have h1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
      have h2 : ‖y‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h2
      simp only [u, SphereTube.zCoord, SphereTube.wCoord, Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine ⟨(((Circle.exp (2 * π * (-a * θ)) : Circle) : ℂ) * z, θ), ?_⟩
    refine Subtype.ext (PiLp.ext ?_)
    have hρ : SphereTube.rho (2 * π * θ, ((Circle.exp (2 * π * (-a * θ)) : Circle) : ℂ) * z) =
        ‖u‖⁻¹ := by
      unfold SphereTube.rho
      rw [norm_mul, Circle.norm_coe, one_mul, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        norm_div, Complex.norm_real, norm_norm, div_pow, inv_pow]
      field_simp
      linarith
    have hang : 2 * π * θ = u.arg := by
      simp only [θ]
      field_simp
    have hz : SphereTube.zCoord (SphereTube.tubeFun a (2 * π * θ,
        ((Circle.exp (2 * π * (-a * θ)) : Circle) : ℂ) * z)) = u := by
      rw [SphereTube.zCoord_tubeFun, hρ, inv_inv, hang, Complex.norm_mul_exp_arg_mul_I]
    have hw : SphereTube.wCoord (SphereTube.tubeFun a (2 * π * θ,
        ((Circle.exp (2 * π * (-a * θ)) : Circle) : ℂ) * z)) = SphereTube.wCoord y := by
      rw [SphereTube.wCoord_tubeFun, hρ, inv_inv, SphereTube.twist, Circle.coe_exp, ← mul_assoc,
        ← mul_assoc, mul_assoc (‖u‖ : ℂ), ← Complex.exp_add]
      rw [show (a : ℂ) * ((2 * π * θ : ℝ) : ℂ) * Complex.I +
          ((2 * π * (-a * θ) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero, mul_one, mul_div_cancel₀]
      exact_mod_cast hu.ne'
    intro i
    have e0 := congrArg Complex.re hz
    have e1 := congrArg Complex.im hz
    have e2 := congrArg Complex.re hw
    have e3 := congrArg Complex.im hw
    fin_cases i
    exacts [e0, e1, e2, e3]

/-- The `a` turns of the complement of the great circle along it. -/
def twistMap (a : ℤ) (x : SphereThree) : SphereThree :=
  torusProj a (invFun (torusProj 0) x)

/-- The turns carry one cover to another. -/
@[simp] theorem twistMap_torusProj (a b : ℤ) (p : ℂ × ℝ) :
    twistMap a (torusProj b p) = torusProj (a + b) p := by
  have h0 : torusProj b p = torusProj 0 (twistCover b p) := by
    rw [torusProj_twistCover, add_zero]
  have h : torusProj 0 (invFun (torusProj 0) (torusProj b p)) = torusProj b p :=
    invFun_eq ⟨_, h0.symm⟩
  obtain ⟨j, hj⟩ := (torusProj_eq_iff 0).1 (h0.symm.trans h.symm)
  rw [twistMap, hj, torusProj_add_int, torusProj_twistCover, add_comm]

/-- A turn keeps the complement of the great circle. -/
theorem mapsTo_twistMap (a : ℤ) : MapsTo (twistMap a) offAxis offAxis := fun x hx => by
  rw [← range_torusProj a]
  exact mem_range_self _

/-- Turns add on the complement of the great circle. -/
theorem twistMap_twistMap (a b : ℤ) {x : SphereThree} (hx : x ∈ offAxis) :
    twistMap a (twistMap b x) = twistMap (a + b) x := by
  obtain ⟨p, rfl⟩ := (range_torusProj 0).ge hx
  simp

/-- No turn is the identity on the complement of the great circle. -/
theorem twistMap_zero {x : SphereThree} (hx : x ∈ offAxis) : twistMap 0 x = x := by
  obtain ⟨p, rfl⟩ := (range_torusProj 0).ge hx
  simp

/-- A turn is smooth off the great circle. -/
theorem contMDiffAt_twistMap (a : ℤ) {x : SphereThree} (hx : x ∈ offAxis) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (twistMap a) x := by
  obtain ⟨p, rfl⟩ := (range_torusProj 0).ge hx
  have hl := isLocalDiffeomorph_torusProj 0 p
  refine ((contMDiff_torusProj a).contMDiffAt.comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
  conv_lhs => rw [← hl.localInverse_right_inv hy]
  simp

end FloerLinks.GrigsbyNi

end
