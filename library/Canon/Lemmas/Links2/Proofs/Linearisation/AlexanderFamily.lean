import Canon.Lemmas.Port.Analysis.AlexanderFamily
import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Canon.Published2.Linearisation

/-!
# The Alexander family and the linearising family

The proofs join a smooth self-map `Φ` of a finite-dimensional space that fixes the origin to its
derivative at the origin by an integral formula, which makes the family smooth at the time `0`.  The
official linearising family is defined piecewise: at a time `t ≠ 0` it is the rescaled map
`x ↦ t⁻¹ Φ (t x)`, and at the time `0` the derivative of `Φ` at the origin.  The two families agree.

## Main results

* `Published2.Links.Linearisation.alexanderFamily_eq_family`: the families agree, at all times and
  points.
-/

open scoped ContDiff

namespace Published2.Links.Linearisation

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : V → V}

/-- The Alexander family of the proofs is the official linearising family, for all smooth self-maps
of a finite-dimensional space that fix the origin. -/
theorem alexanderFamily_eq_family (hΦ : ContDiff ℝ ∞ Φ) (h0 : Φ 0 = 0) :
    Port.alexanderFamily Φ = Published2.Linearisation.family Φ := by
  ext t x
  unfold Published2.Linearisation.family
  split_ifs with h
  · simp [h, Port.alexanderFamily]
  · rw [← Port.smul_alexanderFamily hΦ h0, inv_smul_smul₀ h]

/-- The Alexander family of the second file of proofs is also the official linearising family, for
all smooth self-maps of a finite-dimensional space that fix the origin. -/
theorem canon_alexanderFamily_eq_family (hΦ : ContDiff ℝ ∞ Φ) (h0 : Φ 0 = 0) :
    Canon.alexanderFamily Φ = Published2.Linearisation.family Φ :=
  alexanderFamily_eq_family hΦ h0

end Published2.Links.Linearisation
