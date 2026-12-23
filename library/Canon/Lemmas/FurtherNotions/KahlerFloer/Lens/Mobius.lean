/-
A Möbius transformation from a half disc to a lens.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Region
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Naturality

/-!
# The lens and the half disc

The circles with the centres `-1` and `1` through `i` and `-i` are the images of the real axis and
of the unit circle under a Möbius transformation.  It is a diffeomorphism between two open subsets
of the plane and carries the lens between the circles to the upper half of the disc.

## Main definitions and results

* `FurtherNotions.KahlerFloer.Lens.toHalf`, `FurtherNotions.KahlerFloer.Lens.fromHalf`: the transformation.
* `FurtherNotions.KahlerFloer.Lens.mobius`: the diffeomorphism.
* `FurtherNotions.KahlerFloer.Lens.intertwines_mobius`: it is holomorphic.
-/

open Complex Set HeegaardFloer HeegaardFloer.ModuliTransport FarFloer.Sutured
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KahlerFloer.Lens

/-- The transformation from the lens to the half disc. -/
def toHalf (ζ : ℂ) : ℂ := -I * ((2 - I) * ζ - 1) / (ζ + (2 - I))

/-- The transformation from the half disc to the lens. -/
def fromHalf (w : ℂ) : ℂ := (1 + I * (2 - I) * w) / ((2 - I) - I * w)

theorem fromHalf_add {w : ℂ} (h : (2 - I) - I * w ≠ 0) :
    fromHalf w + (2 - I) = (4 - 4 * I) / ((2 - I) - I * w) := by
  rw [fromHalf, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
  linear_combination I_sq

theorem sub_toHalf {ζ : ℂ} (h : ζ + (2 - I) ≠ 0) :
    (2 - I) - I * toHalf ζ = (4 - 4 * I) / (ζ + (2 - I)) := by
  rw [toHalf, eq_div_iff h, sub_mul, mul_assoc I, div_mul_cancel₀ _ h]
  linear_combination (2 * ζ - I * ζ) * I_sq

theorem four_sub_ne_zero : (4 - 4 * I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h

theorem toHalf_fromHalf {w : ℂ} (h : (2 - I) - I * w ≠ 0) : toHalf (fromHalf w) = w := by
  rw [toHalf, fromHalf_add h, div_div_eq_mul_div, div_eq_iff four_sub_ne_zero, fromHalf]
  field_simp
  linear_combination (-4 * w + 4 * I * w - I ^ 2 * w) * I_sq

theorem fromHalf_toHalf {ζ : ℂ} (h : ζ + (2 - I) ≠ 0) : fromHalf (toHalf ζ) = ζ := by
  rw [fromHalf, sub_toHalf h, div_div_eq_mul_div, div_eq_iff four_sub_ne_zero, toHalf]
  field_simp
  linear_combination (2 - I + ζ * (-3 + 4 * I - I ^ 2)) * I_sq

theorem fromHalf_neg_one : fromHalf (-1) = -I := by
  rw [fromHalf, div_eq_iff (fun h => by simpa using congrArg Complex.re h)]
  linear_combination I_sq

theorem fromHalf_one : fromHalf 1 = I := by
  rw [fromHalf, div_eq_iff (fun h => by simpa using congrArg Complex.re h)]
  linear_combination I_sq

theorem contDiffAt_fromHalf {w : ℂ} (h : (2 - I) - I * w ≠ 0) : ContDiffAt ℂ ∞ fromHalf w :=
  ContDiffAt.div (by fun_prop) (by fun_prop) h

theorem contDiffAt_toHalf {ζ : ℂ} (h : ζ + (2 - I) ≠ 0) : ContDiffAt ℂ ∞ toHalf ζ :=
  ContDiffAt.div (by fun_prop) (by fun_prop) h

/-- The first circle goes to the real axis, its inner side up. -/
theorem im_toHalf {ζ : ℂ} (h : ζ + (2 - I) ≠ 0) :
    (toHalf ζ).im * normSq (ζ + (2 - I)) = -2 * power (-1) ζ := by
  have h1 := (normSq_pos.2 h).ne'
  have h2 : (toHalf ζ).im * normSq (ζ + (2 - I)) =
      (-I * ((2 - I) * ζ - 1) * (starRingEnd ℂ) (ζ + (2 - I))).im := by
    rw [toHalf, div_eq_mul_inv, inv_def, ← mul_assoc, im_mul_ofReal, inv_mul_cancel_right₀ h1]
  rw [h2]
  simp [power]
  ring

/-- The second circle goes to the unit circle. -/
theorem normSq_toHalf {ζ : ℂ} (h : ζ + (2 - I) ≠ 0) :
    normSq (toHalf ζ) * normSq (ζ + (2 - I)) = normSq (ζ + (2 - I)) + 4 * power 1 ζ := by
  rw [toHalf, normSq_div, div_mul_cancel₀ _ (normSq_pos.2 h).ne']
  simp [normSq_apply, power]
  ring

/-! ### The diffeomorphism -/

/-- The plane without two points of the lower half plane. -/
def halfPlane : TopologicalSpace.Opens (Fin 1 → ℂ) where
  carrier := {w | (2 - I) - I * w 0 ≠ 0 ∧ w 0 ≠ -I}
  is_open' := (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

/-- The plane without two points of the circles. -/
def lensPlane : TopologicalSpace.Opens (Fin 1 → ℂ) where
  carrier := {ζ | ζ 0 + (2 - I) ≠ 0 ∧ ζ 0 ≠ 2 + I}
  is_open' := (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

/-- A holomorphic function of the coordinate, as a map between open subsets of the plane. -/
theorem contMDiff_of_coordinate {W Z : TopologicalSpace.Opens (Fin 1 → ℂ)} {f : ℂ → ℂ} {g : W → Z}
    (hg : ∀ w, (g w).1 = fun _ => f (w.1 0)) (hf : ∀ w : W, ContDiffAt ℝ ∞ f (w.1 0)) :
    ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ g := by
  refine Manifold.contMDiff_opens_iff.2 fun w => ?_
  rw [show (fun w => (g w).1) = (fun v : Fin 1 → ℂ => fun _ : Fin 1 => f (v 0)) ∘ Subtype.val from
    funext hg]
  exact ContMDiffAt.comp w (ContDiffAt.contMDiffAt (contDiffAt_pi.2 fun _ =>
    (hf w).comp (w : Fin 1 → ℂ) (contDiff_apply ℝ ℂ 0).contDiffAt)) (contMDiff_subtype_val w)

/-- The derivative of such a map commutes with the complex structures. -/
theorem mfderiv_coordinate {W Z : TopologicalSpace.Opens (Fin 1 → ℂ)} {f : ℂ → ℂ} {g : W → Z}
    (hg : ∀ w, (g w).1 = fun _ => f (w.1 0)) {w : W} (hf : DifferentiableAt ℂ f (w.1 0))
    (hd : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) g w) (v : Fin 1 → ℂ) :
    mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) g w v = fun _ => deriv f (w.1 0) * v 0 := by
  have h1 := DFunLike.congr_fun (mfderiv_comp w ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 1 → ℂ))
    (n := ∞) (g w)).mdifferentiableAt (by simp)) hd) v
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun v : Fin 1 → ℂ => fun _ : Fin 1 => f (v 0))
      (ContinuousLinearMap.pi fun _ => ((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv f (w.1 0))).restrictScalars ℝ).comp (ContinuousLinearMap.proj 0)) w.1 :=
    hasFDerivAt_pi.2 fun _ => (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp w.1
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
  have h3 := DFunLike.congr_fun ((mfderiv_comp_opens_val W
    (fun v : Fin 1 → ℂ => fun _ : Fin 1 => f (v 0)) w).trans (mfderiv_eq_fderiv.trans h2.fderiv)) v
  rw [show Subtype.val ∘ g = fun b : W => fun _ : Fin 1 => f (b.1 0) from funext hg] at h1
  refine Eq.trans ?_ (h1.symm.trans (h3.trans (funext fun k => ?_)))
  · exact (DFunLike.congr_fun (mfderiv_opens_val Z (g w)) _).symm
  · exact mul_comm (v 0) _

/-- The transformation as a diffeomorphism between the two open subsets. -/
def mobius : halfPlane ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ lensPlane where
  toFun w := ⟨fun _ => fromHalf (w.1 0), by
    show fromHalf (w.1 0) + (2 - I) ≠ 0
    rw [fromHalf_add w.2.1]
    exact div_ne_zero four_sub_ne_zero w.2.1, fun h : fromHalf (w.1 0) = 2 + I => w.2.2 (by
      rw [← toHalf_fromHalf w.2.1, h, toHalf]
      linear_combination (I / 4) * I_sq)⟩
  invFun ζ := ⟨fun _ => toHalf (ζ.1 0), by
    show (2 - I) - I * toHalf (ζ.1 0) ≠ 0
    rw [sub_toHalf ζ.2.1]
    exact div_ne_zero four_sub_ne_zero ζ.2.1, fun h : toHalf (ζ.1 0) = -I => ζ.2.2 (by
      rw [← fromHalf_toHalf ζ.2.1, h, fromHalf, div_eq_iff fun h => by
        simpa using congrArg Complex.im h]
      linear_combination -3 * I_sq)⟩
  left_inv w := Subtype.ext (funext fun k => (toHalf_fromHalf w.2.1).trans
    (congrArg w.1 (Subsingleton.elim 0 k)))
  right_inv ζ := Subtype.ext (funext fun k => (fromHalf_toHalf ζ.2.1).trans
    (congrArg ζ.1 (Subsingleton.elim 0 k)))
  contMDiff_toFun := contMDiff_of_coordinate (fun _ => rfl) fun w =>
    (contDiffAt_fromHalf w.2.1).restrict_scalars ℝ
  contMDiff_invFun := contMDiff_of_coordinate (fun _ => rfl) fun ζ =>
    (contDiffAt_toHalf ζ.2.1).restrict_scalars ℝ

/-- The diffeomorphism is holomorphic. -/
theorem intertwines_mobius :
    Intertwines mobius (complexStructurePath halfPlane) (complexStructurePath lensPlane) := by
  intro s w v
  have h := fun v : Fin 1 → ℂ => mfderiv_coordinate (g := mobius) (fun _ => rfl)
    ((contDiffAt_fromHalf w.2.1).differentiableAt (by simp))
    (mobius.contMDiff.mdifferentiableAt (by simp)) v
  refine (h _).trans ((funext fun k => ?_).trans (congrArg (fun u : Fin 1 → ℂ => I • u) (h v)).symm)
  show deriv fromHalf (w.1 0) * (I * v 0) = I * (deriv fromHalf (w.1 0) * v 0)
  ring

end FurtherNotions.KahlerFloer.Lens
