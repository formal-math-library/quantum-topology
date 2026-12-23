/-
Explicit endomorphism fields on pairs of a point and a covector, for tests of cylindrical
almost complex structures.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Model endomorphism fields

`standard` is `(v, w) ↦ (w / ‖p‖, -‖p‖ v)`; `squeezed a` squeezes it by `a` across the covector;
`jumping` passes from one to the other on a hyperplane; `tilted` adds a term on the line of the
covector.
-/

noncomputable section

namespace KnotContact.StructureModels

open scoped RealInnerProductSpace ContDiff

/-- A vector of three-space. -/
abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A pair of vectors of three-space. -/
abbrev P6 : Type := V3 × V3

/-- The first unit vector. -/
abbrev e0 : V3 := EuclideanSpace.single 0 1

/-- The second unit vector. -/
abbrev e1 : V3 := EuclideanSpace.single 1 1

/-- The standard structure `(v, w) ↦ (w / ‖p‖, -‖p‖ v)`. -/
def standard (x : P6) : P6 →L[ℝ] P6 :=
  (‖x.2‖⁻¹ • ContinuousLinearMap.snd ℝ V3 V3).prod
    (-(‖x.2‖ • ContinuousLinearMap.fst ℝ V3 V3))

theorem standard_apply (x v : P6) :
    standard x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) := rfl

theorem contDiffAt_standard {x : P6} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ standard x := by
  have h : ContDiffAt ℝ ∞ (fun y : P6 => ‖y.2‖) x :=
    (contDiffAt_norm ℝ hx).comp x contDiffAt_snd
  have hi : ContDiffAt ℝ ∞ (fun y : P6 => ‖y.2‖⁻¹) x := h.inv (norm_ne_zero_iff.2 hx)
  rw [show standard = fun y : P6 =>
      (ContinuousLinearMap.inl ℝ V3 V3).comp
          (‖y.2‖⁻¹ • ContinuousLinearMap.snd ℝ V3 V3) +
        (ContinuousLinearMap.inr ℝ V3 V3).comp
          (-(‖y.2‖ • ContinuousLinearMap.fst ℝ V3 V3)) from
    funext fun y => ContinuousLinearMap.ext fun v => by simp [standard_apply]]
  exact (contDiffAt_const.clm_comp (hi.smul contDiffAt_const)).add
    (contDiffAt_const.clm_comp (h.smul contDiffAt_const).neg)

/-- The direction of the covector. -/
def dir (x : P6) : V3 := ‖x.2‖⁻¹ • x.2

/-- The projection to the line of the covector. -/
def along (x : P6) : V3 →L[ℝ] V3 := (innerSL ℝ (dir x)).smulRight (dir x)

/-- The standard field squeezed by the factor `a` across the covector. -/
def squeezed (a : ℝ) (x : P6) : P6 →L[ℝ] P6 :=
  (standard x).comp
    ((a • ContinuousLinearMap.fst ℝ V3 V3 +
        (1 - a) • (along x).comp (ContinuousLinearMap.fst ℝ V3 V3)).prod
      (a⁻¹ • ContinuousLinearMap.snd ℝ V3 V3 +
        (1 - a⁻¹) • (along x).comp (ContinuousLinearMap.snd ℝ V3 V3)))

open Classical in
/-- The standard field on one side of a hyperplane of points, the squeezed one on the other. -/
def jumping (x : P6) : P6 →L[ℝ] P6 :=
  if 0 < x.1 0 then squeezed 2 x else standard x

/-- The standard field with a term added on the line of the covector. -/
def tilted (x : P6) : P6 →L[ℝ] P6 :=
  standard x + (ContinuousLinearMap.inl ℝ V3 V3).comp
    ((along x).comp (ContinuousLinearMap.fst ℝ V3 V3))

theorem along_apply (x : P6) (v : V3) : along x v = ⟪dir x, v⟫ • dir x := rfl

theorem inner_dir (x : P6) (v : V3) : ⟪dir x, v⟫ = ‖x.2‖⁻¹ * ⟪x.2, v⟫ :=
  real_inner_smul_left _ _ _

theorem inner_dir_self {x : P6} (hx : x.2 ≠ 0) : ⟪dir x, dir x⟫ = (1 : ℝ) := by
  rw [inner_dir, dir, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have := norm_ne_zero_iff.2 hx
  field_simp

theorem dir_scale (x : P6) {c : ℝ} (hc : 0 < c) : dir (x.1, c • x.2) = dir x := by
  rw [dir, dir, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

theorem squeezed_apply (a : ℝ) (x v : P6) : squeezed a x v =
    standard x (a • v.1 + (1 - a) • along x v.1, a⁻¹ • v.2 + (1 - a⁻¹) • along x v.2) := rfl

theorem squeezed_one (x : P6) : squeezed 1 x = standard x := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [squeezed_apply]

end KnotContact.StructureModels

end
