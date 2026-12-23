/-
Complex frames of targets, and the linearised equation along a cylinder.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Frame

/-!
# Ends of linearised equations

In strip coordinates at a puncture the linearised equation of a disc tends to that of the cylinder at
the puncture, which is invariant under translations.

## Main definitions

* `KnotContact.FramedTarget.IsComplex`: the frame is a smooth complex one off the zero section.
* `KnotContact.FramedTarget.IsInvariant`: it is invariant under the scaling of covectors.
* `KnotContact.FramedTarget.termOn`, `KnotContact.FramedTarget.endTerm`: the term of order zero of the
  linearised equation at a map of any domain, and that of a cylinder.
* `KnotContact.IsCylinderMap`: the maps of the strip that scale covectors by translation.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace FramedTarget

variable (T : FramedTarget)

/-- Off the zero section the frame is smooth, bijective and complex linear, for a smooth almost complex
structure. -/
structure IsComplex : Prop where
  contDiffOn_acs : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0}
  apply_apply : ∀ x : Phase, x.2 ≠ 0 → ∀ v, T.acs x (T.acs x v) = -v
  contDiffOn_frame : ContDiffOn ℝ ∞ T.frame {x | x.2 ≠ 0}
  bijective : ∀ x : Phase, x.2 ≠ 0 → Function.Bijective (T.frame x)
  map_I_smul : ∀ x : Phase, x.2 ≠ 0 → ∀ ζ : Vec, T.frame x (Complex.I • ζ) = T.acs x (T.frame x ζ)

/-- The structure and the frame are invariant under the scaling of covectors. -/
def IsInvariant : Prop :=
  ∀ (c : ℝ) (x : Phase), 0 < c → x.2 ≠ 0 →
    (∀ v, T.acs (scaleFibre c x) (scaleFibre c v) = scaleFibre c (T.acs x v)) ∧
      ∀ ζ, T.frame (scaleFibre c x) ζ = scaleFibre c (T.frame x ζ)

/-- The term of order zero of the linearised equation at the map `u` of the set `S`. -/
def termOn (S : Set ℂ) (u : ℂ → Phase) (z : ℂ) : Vec →L[ℝ] Vec :=
  (T.frame (u z)).inverse.comp
    (fderivWithin ℝ (fun w => T.frame (u w)) S z 1 +
      (T.acs (u z)).comp (fderivWithin ℝ (fun w => T.frame (u w)) S z Complex.I) +
      ((fderiv ℝ T.acs (u z)).comp (T.frame (u z))).flip (fderivWithin ℝ u S z Complex.I))

/-- The term of order zero of the linearised equation along the cylinder `U` of the strip. -/
def endTerm (U : ℂ → Phase) (θ : ℝ) : Vec →L[ℝ] Vec :=
  T.termOn endStrip U (θ * Complex.I)

theorem potential_eq (u : ℂ → Phase) : T.potential u = T.termOn upperHalf u :=
  rfl

end FramedTarget

/-- A map off the zero section that multiplies covectors by `exp (κ t)` when `w` moves by the real
number `t`. -/
def IsCylinderMap (U : ℂ → Phase) (κ : ℝ) : Prop :=
  ContDiff ℝ ∞ U ∧ (∀ w, (U w).2 ≠ 0) ∧
    ∀ (w : ℂ) (t : ℝ), U (w + t) = scaleFibre (Real.exp (κ * t)) (U w)

end KnotContact

end
