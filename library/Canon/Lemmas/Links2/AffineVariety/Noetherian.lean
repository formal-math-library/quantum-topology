import Canon.AffineVariety.Zariski
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Constructible

/-!
# The Zariski topology of an affine space is Noetherian

The points of an affine space with finitely many coordinates are prime ideals of the polynomial
ring, with the topology induced from the spectrum.

## Main results

* `AffineVariety.noetherianSpace_zariskiTopology`: the Zariski topology is Noetherian.
* `AffineVariety.isConstructible_setOf_eval_eq_zero`: the zeros of a polynomial are constructible.
-/

namespace AffineVariety

open Topology TopologicalSpace

variable {k : Type*} [Field k] {σ : Type*}

/-- The Zariski topology is induced from the spectrum of the polynomial ring. -/
theorem isInducing_pointToPoint :
    @IsInducing _ _ (zariskiTopology k σ) _
      (MvPolynomial.pointToPoint : (σ → k) → PrimeSpectrum (MvPolynomial σ k)) := by
  have h : ∀ S : Set (MvPolynomial σ k),
      (MvPolynomial.pointToPoint : (σ → k) → PrimeSpectrum (MvPolynomial σ k)) ⁻¹' PrimeSpectrum.zeroLocus S =
        {x | ∀ p ∈ S, MvPolynomial.eval x p = 0} := by
    intro S
    ext x
    exact forall₂_congr fun p _ => MvPolynomial.mem_vanishingIdeal_singleton_iff x p
  refine @IsInducing.mk _ _ (zariskiTopology k σ) _ _ (TopologicalSpace.ext_isClosed fun V => ?_)
  rw [isClosed_iff_isAlgebraicSet, isClosed_induced_iff]
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨_, PrimeSpectrum.isClosed_zeroLocus S, h S⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).1 ht
    exact ⟨S, h S⟩

/-- Hilbert's basis theorem: the Zariski topology of an affine space of finite dimension is
Noetherian. -/
theorem noetherianSpace_zariskiTopology [Finite σ] : @NoetherianSpace (σ → k) (zariskiTopology k σ) :=
  let := zariskiTopology k σ
  isInducing_pointToPoint.noetherianSpace

/-- The set of zeros of a polynomial is constructible. -/
theorem isConstructible_setOf_eval_eq_zero [Finite σ] (p : MvPolynomial σ k) :
    @IsConstructible _ (zariskiTopology k σ) {x | MvPolynomial.eval x p = 0} := by
  let := zariskiTopology k σ
  have : NoetherianSpace (σ → k) := noetherianSpace_zariskiTopology
  have hp : IsClosed {x : σ → k | MvPolynomial.eval x p = 0} :=
    (isClosed_iff_isAlgebraicSet _).2 ⟨{p}, by simp⟩
  exact isConstructible_compl.1 ((NoetherianSpace.isCompact _).isConstructible hp.isOpen_compl)

end AffineVariety
