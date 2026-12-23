/-
Capping operators that are oriented by equations.
-/
import Canon.KnotContact.CauchyRiemann

/-!
# Capping operators with equations

A capping operator carries an orientation of the space of its solutions.  Signs are computed with
equations for the solutions that carry this orientation, so the lemmas on signs are about operators
with given equations.

## Main definition

* `KnotContact.FramedCapping J c`: a capping operator at a chord with equations that frame it.
-/

open scoped ContDiff

noncomputable section

namespace KnotContact

open SingularInstanton

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

/-- A capping operator at a chord, oriented by equations: as many combinations of evaluations as its
index, with which it has exactly one solution. -/
structure FramedCapping (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K) where
  /-- The boundary condition. -/
  frame : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The term of order zero. -/
  potential : ℂ → Vec →L[ℝ] Vec
  /-- The equations that orient the operator. -/
  forms : Fin (c.degree + 2) → (ℂ → Vec) → ℝ
  /-- The boundary condition is smooth. -/
  contDiff_frame : ContDiff ℝ ∞ frame
  /-- It is Lagrangian. -/
  lagrangian : ∀ s, IsLagrangianFrame (frame s)
  /-- The term of order zero is smooth. -/
  contDiffOn_potential : ContDiffOn ℝ ∞ potential upperHalf
  /-- The structure is cylindrical. -/
  cylindrical : IsCylindrical J
  /-- Far out the boundary condition and the operator are those of the cylinder over the chord. -/
  static : IsStatic J c frame potential
  /-- The equations frame it. -/
  isFraming : Border.IsFraming
    (⟨0, c.degree + 2, Fin.elim0, fun ξ i => forms i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
    (dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential)
    (discSections (Fin.elim0 : Fin 0 → ℝ) frame (radialVector J c))
    (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ))

/-- The boundary condition is totally real. -/
theorem FramedCapping.totallyReal (C : FramedCapping J c) (s : ℝ) :
    LinearIndependent ℂ fun i => C.frame s (Pi.single i 1) :=
  (C.lagrangian s).linearIndependent

end KnotContact

end
