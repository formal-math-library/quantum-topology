import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.RelativeRestriction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.SecondBetti

/-!
# Bordisms between rational homology spheres

The boundary of a four-dimensional bordism between rational homology spheres has no rational
cohomology in degrees one and two, so rational classes of degree two lift uniquely relative to the
boundary.  When the second Betti number vanishes there is no relative class but zero: the bordism
is negative definite, and every `c₁²` is zero.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.isRelativeRestrictionBijective_bordism`: unique relative
  lifts.
* `FurtherProofs.DInvariant.FloerAnalysis.isNegativeDefinite_of_finrank_eq_zero`: negative
  definite when `b₂ = 0`.
* `FurtherProofs.DInvariant.FloerAnalysis.IsChernSquare.eq_zero_of_finrank_eq_zero`: `c₁² = 0`
  when `b₂ = 0`. -/

open scoped Manifold ContDiff

open Set AlgebraicTopology Module

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- Rational classes of degree two of a bordism between rational homology spheres lift uniquely
relative to the boundary. -/
theorem isRelativeRestrictionBijective_bordism (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) :
    IsRelativeRestrictionBijective ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2 := by
  have hsum : ∀ n, Subsingleton (singularCohomologyB ℚ M.carrier ℚ n) →
      Subsingleton (singularCohomologyB ℚ N.carrier ℚ n) →
        Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary W.carrier) ℚ n) :=
    fun n _ _ => by
      have : Subsingleton (singularCohomologyB ℚ (M.carrier ⊕ N.carrier) ℚ n) :=
        subsingleton_of_forall_eq 0 fun a =>
          singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℚ ℚ n a
            (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      exact (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ n
        W.boundaryHomeomorph.toHomotopyEquiv).toEquiv.subsingleton
  have := hsum 1 hM.subsingleton_singularCohomologyB_one hN.subsingleton_singularCohomologyB_one
  have := hsum (1 + 1) (hM.subsingleton_singularCohomologyB_two M.orientation)
    (hN.subsingleton_singularCohomologyB_two N.orientation)
  exact isRelativeRestrictionBijective_of_subsingleton ℚ (n := 1)

/-- A bordism between rational homology spheres with vanishing second Betti number has no class
relative to the boundary but zero. -/
theorem subsingleton_relativeCohomology_bordism (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hb : finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0) :
    Subsingleton (relativeCohomology ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2) := by
  have h := isRelativeRestrictionBijective_bordism W hM hN
  have := finite_relativeCohomology_boundary h
  rw [← finrank_zero_iff (R := ℚ), finrank_relativeCohomology_boundary h, hb]

/-- A bordism between rational homology spheres with vanishing second Betti number is negative
definite. -/
theorem isNegativeDefinite_of_finrank_eq_zero (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hb : finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0) :
    IsNegativeDefinite W.orientation := by
  have := subsingleton_relativeCohomology_bordism W hM hN hb
  exact ⟨Manifold.exists_isFundamentalCycle_halfSpace W.orientation,
    fun a ha => (ha (Subsingleton.elim a 0)).elim⟩

/-- On a bordism between rational homology spheres with vanishing second Betti number every
`c₁²` is zero. -/
theorem IsChernSquare.eq_zero_of_finrank_eq_zero {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hb : finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0)
    {s : SpinCStructure W.orientation} {q : ℚ} (h : IsChernSquare W.orientation s q) : q = 0 := by
  have := subsingleton_relativeCohomology_bordism W hM hN hb
  obtain ⟨_, _, _, -, -, -, z, φ, hz, -, rfl⟩ := h
  rw [cupValue_eq_of_mk_eq hz hz (φ := φ) (φ' := 0) (Subsingleton.elim _ _)]
  simp

end FurtherProofs.DInvariant.FloerAnalysis

end
