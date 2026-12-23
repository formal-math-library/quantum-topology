/-
Definitions and first lemmas: the flat Hermitian metric of the torus of two angles.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic

/-!
# The flat Hermitian metric of the torus of two angles: definitions and first lemmas
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set

namespace HeegaardFloer

namespace AngleTorus

/-- The bilinear form `Re (conj u * v) = u.re * v.re + u.im * v.im` on the plane. -/
noncomputable def flatForm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM

/-- The formula of the bilinear form. -/
theorem flatForm_apply (u v : ℂ) : flatForm u v = u.re * v.re + u.im * v.im := by
  simp [flatForm]

end AngleTorus

end HeegaardFloer
