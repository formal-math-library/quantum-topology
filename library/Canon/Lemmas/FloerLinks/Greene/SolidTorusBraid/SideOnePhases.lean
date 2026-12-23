/-
The two phases of the first side of the splitting of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingGauss
import Canon.Lemmas.FloerLinks.Greene.Recognition.PhaseWinding
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.SideOne

/-!
# The two phases of the side of the tube with the tunnel

The phases around the two missing points of the plane pull back to two maps of `sideOne` to the
circle.  On a knot along a seam path of `n` turns they wind `n` and `n + 1` times.

## Main results

* `sidePhase`: the two maps.
* `hasWinding_sidePhase_seam`: their windings along a seam path.
-/

open Set Complex Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

/-- The two missing points of the plane. -/
def puncture (i : Fin 2) : ℂ := ((i : ℕ) : ℂ)

/-- A point of the twice punctured plane differs from both punctures. -/
theorem sub_puncture_ne_zero (i : Fin 2) (z : ↥twicePuncturedPlane) :
    (z : ℂ) - puncture i ≠ 0 := by
  obtain ⟨h0, h1⟩ := mem_twicePuncturedPlane.1 z.2
  fin_cases i <;> simp [puncture, h0, sub_eq_zero, h1]

/-- The phase around a missing point. -/
def puncturePhase (i : Fin 2) : C(↥twicePuncturedPlane, Circle) where
  toFun z := ⟨(‖(z : ℂ) - puncture i‖ : ℂ)⁻¹ * ((z : ℂ) - puncture i),
    mem_sphere_zero_iff_norm.2 <| by
      rw [norm_mul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_puncture_ne_zero i z))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((Continuous.inv₀ ?_ fun z => ?_).mul (by fun_prop)) _
    · fun_prop
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_puncture_ne_zero i z))

/-- The phases on the first side. -/
def sidePhase (i : Fin 2) : C(↥sideOne, Circle) := (puncturePhase i).comp sideOneMap

/-- A closed curve of the plane without two points winds around one of them as an angle `θ` does
if its direction from that point stays within a right angle of `θ`. -/
theorem hasWinding_puncturePhase {i : Fin 2} {z : C(ℝ, ↥twicePuncturedPlane)}
    (hz : z (2 * Real.pi) = z 0) {θ : ℝ → ℝ} (hθ : Continuous θ) {d : ℤ}
    (hd : θ (2 * Real.pi) = θ 0 + d * (2 * Real.pi))
    (hpos : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      0 < ((z t : ℂ) - puncture i).re * Real.cos (θ t) +
        ((z t : ℂ) - puncture i).im * Real.sin (θ t)) :
    HasWinding (fun t => puncturePhase i (z t)) d := by
  refine hasWinding_of_re_pos (by fun_prop) (congrArg (puncturePhase i) hz)
    (c := fun t => (z t : ℂ) - puncture i) (by fun_prop) (by simp [hz]) (fun t _ => ?_) hθ hd
    fun t ht => ?_
  · show (‖(z t : ℂ) - puncture i‖ : ℂ)⁻¹ * _ * _ = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2
      (norm_ne_zero_iff.2 (sub_puncture_ne_zero i (z t)))), one_mul]
  · refine lt_of_lt_of_eq (hpos t ht) ?_
    rw [show -(θ t : ℂ) * Complex.I = ((-θ t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg]
    ring

/-- The values of the phases on the loops of the model. -/
theorem windingHom_puncturePhase (i : Fin 2) :
    windingHom (puncturePhase i) pantsBase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero)) =
        Multiplicative.ofAdd (if i = 0 then 1 else 0) ∧
      windingHom (puncturePhase i) pantsBase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)) =
        Multiplicative.ofAdd (if i = 0 then 0 else 1) := by
  have key : ∀ (c e : ℂ) (hm : ∀ t : ℝ, c + e * Complex.exp (t * Complex.I) ∈ twicePuncturedPlane)
      (L : Path pantsBase pantsBase),
      (∀ s : I, ((L s : ↥twicePuncturedPlane) : ℂ) =
        c + e * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) →
      ∀ (θ : ℝ → ℝ) (d : ℤ), Continuous θ → θ (2 * Real.pi) = θ 0 + d * (2 * Real.pi) →
      (∀ t : ℝ, 0 < (c + e * Complex.exp (t * Complex.I) - puncture i).re * Real.cos (θ t) +
        (c + e * Complex.exp (t * Complex.I) - puncture i).im * Real.sin (θ t)) →
      windingHom (puncturePhase i) pantsBase
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) = Multiplicative.ofAdd d := by
    intro c e hm L hL θ d hθ hd hpos
    let z : C(ℝ, ↥twicePuncturedPlane) :=
      ⟨fun t => ⟨c + e * Complex.exp (t * Complex.I), hm t⟩, by fun_prop⟩
    exact (hasWinding_iff_fundamentalGroupEquiv ((puncturePhase i).continuous.comp z.continuous)
      (L.map (puncturePhase i).continuous)
      (fun s => congrArg (puncturePhase i) (Subtype.ext (hL s))) d).1
      (hasWinding_puncturePhase (Subtype.ext (by simp [z])) hθ hd fun t _ => hpos t)
  have norm_e : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hm0 : ∀ t : ℝ, 0 + 1 / 2 * Complex.exp (t * Complex.I) ∈ twicePuncturedPlane := fun t => by
    refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩ <;>
      simpa [norm_e] using congrArg norm h
  have hm1 : ∀ t : ℝ,
      1 + -(1 / 2) * Complex.exp (t * Complex.I) ∈ twicePuncturedPlane := fun t => by
    refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩
    · have h' := congrArg norm (show -(1 / 2) * Complex.exp (t * Complex.I) = -1 by
        linear_combination h)
      simp [norm_e] at h'
    · have h' := congrArg norm (show -(1 / 2) * Complex.exp (t * Complex.I) = 0 by
        linear_combination h)
      simp [norm_e] at h'
  have hl0 := fun s : I => (coe_pantsLoopZero s).trans (zero_add _).symm
  have hl1 : ∀ s : I, ((pantsLoopOne s : ↥twicePuncturedPlane) : ℂ) =
      1 + -(1 / 2) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := fun s => by
    rw [coe_pantsLoopOne]; ring
  have hre : ∀ t : ℝ, (Complex.exp (t * Complex.I)).re = Real.cos t ∧
      (Complex.exp (t * Complex.I)).im = Real.sin t := exp_mul_I_re_im
  fin_cases i
  · refine ⟨key 0 (1 / 2) hm0 _ hl0 id 1 continuous_id (by simp) fun t => ?_,
      key 1 (-(1 / 2)) hm1 _ hl1 (fun _ => 0) 0 continuous_const (by simp) fun t => ?_⟩
    · simp [puncture, (hre t).1, (hre t).2]
      nlinarith [Real.cos_sq_add_sin_sq t]
    · simp [puncture, (hre t).1]
      linarith [Real.cos_le_one t]
  · refine ⟨key 0 (1 / 2) hm0 _ hl0 (fun _ => Real.pi) 0 continuous_const (by simp) fun t => ?_,
      key 1 (-(1 / 2)) hm1 _ hl1 (fun t => t + Real.pi) 1 (by fun_prop) (by simp; ring)
        fun t => ?_⟩
    · simp [puncture, (hre t).1]
      linarith [Real.cos_le_one t]
    · simp [puncture, (hre t).1, (hre t).2, Real.cos_add_pi, Real.sin_add_pi]
      nlinarith [Real.cos_sq_add_sin_sq t]

variable {a x : ℝ → ℝ} {n w : ℤ}

/-- **The windings of the phases along a seam path.** -/
theorem hasWinding_sidePhase_seam (h : IsSeamPath a x n w) {κ : C(ℝ, ↥sideOne)}
    (hκ : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), (κ t : S3) = surfacePoint (a t) (x t)) (i : Fin 2) :
    HasWinding (fun t => sidePhase i (κ t)) (if i = 0 then n else n + 1) := by
  let W := (windingHom (puncturePhase i) pantsBase).comp pantsEquiv.symm.toMonoidHom
  obtain ⟨e0, e1⟩ := exists_mulEquiv_freeGroup_pantsLoop.choose_spec
  have w0 : W (FreeGroup.of 0) = Multiplicative.ofAdd (if i = 0 then 1 else 0) := by
    rw [← (windingHom_puncturePhase i).1]
    exact congrArg (windingHom (puncturePhase i) pantsBase) (pantsEquiv.symm_apply_eq.2 e0.symm)
  have w1 : W (FreeGroup.of 1) = Multiplicative.ofAdd (if i = 0 then 0 else 1) := by
    rw [← (windingHom_puncturePhase i).2]
    exact congrArg (windingHom (puncturePhase i) pantsBase) (pantsEquiv.symm_apply_eq.2 e1.symm)
  have hW : W (seamWord n) = Multiplicative.ofAdd (if i = 0 then n else n + 1) := by
    rw [seamWord, map_mul, map_zpow, map_mul, w0, w1]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    split_ifs <;> ring
  rw [← sideOneHom_seamLoop h, sideOneHom, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    FundamentalGroup.mapOfEq_apply] at hW
  refine (hasWinding_iff_fundamentalGroupEquiv ((sidePhase i).continuous.comp κ.continuous)
    ((((seamLoop h).map sideOneMap.continuous).cast sideOneMap_seamPoint.symm
      sideOneMap_seamPoint.symm).map (puncturePhase i).continuous) (fun s => ?_) _).2 hW
  refine congrArg (fun y => puncturePhase i (sideOneMap y)) (Subtype.ext ?_)
  rw [hκ _ ⟨by have := s.2.1; positivity, by nlinarith [s.2.2, Real.pi_pos]⟩]
  rfl

end FloerLinks.Greene.SolidTorusBraid

end
