import Canon.Other.Proofs.Lemmas.Skein.FramingParity.SpinorCover
import Canon.Published2.Spinor.IsotropicVector

/-!
# The null vector of a spinor is Cartan's isotropic vector

The covering of the framings of space by spinors is built on the null vector of a pair of complex
numbers. It is the isotropic vector which Cartan attaches to the spinor with these two components.
-/

namespace Published2.Links.SpinorCover

open Canon.Skein.FrameParity

/-- For every pair of complex numbers, the null vector of the pair is the isotropic vector of the
spinor with these components. -/
theorem nullVector_eq_isotropicVector (s : ℂ × ℂ) :
    nullVector s = Published2.Spinor.isotropicVector ![s.1, s.2] :=
  rfl

/-- For every spinor, its isotropic vector is the null vector of the pair of its components. -/
theorem isotropicVector_eq_nullVector (ξ : Fin 2 → ℂ) :
    Published2.Spinor.isotropicVector ξ = nullVector (ξ 0, ξ 1) :=
  rfl

end Published2.Links.SpinorCover
