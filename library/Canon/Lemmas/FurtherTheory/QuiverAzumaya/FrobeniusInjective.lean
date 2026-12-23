/-
The quantum Frobenius embedding is injective.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Assembly
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeIndependence
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveSingle
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The quantum Frobenius embedding is injective

The matrices of `ℓ`-th powers of the generators of `D_q(Mat(Q, d))°` are algebraically independent,
so the homomorphism from the classical coordinate ring is injective.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

/-- **The quantum Frobenius embedding is injective.** -/
theorem frobeniusEmbedding_injective (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) : Function.Injective (frobeniusEmbedding Q d hℓ hℓ1 hq) := by
  have hc := frobMatrix_mem_center hℓ hℓ1 hq
    (isLoopCentral_reflectionCoeff (Q := Q) (d := d) hq hℓ hℓ1)
  have hu := isUnit_powerMatrices_factors (Q := Q) (d := d) hℓ hℓ1 hq
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  let F := framedLift (powerMatrices Q d q ℓ) hc (fun e => (hu e).1) (fun e => (hu e).2)
  have hF : frobeniusEmbedding Q d hℓ hℓ1 hq = L.toAlgHom.comp F := by
    refine Localization.algHom_ext (A := MvPolynomial (Q.Entry d) ℂ)
      (Submonoid.powers (framedDeterminant ℂ Q d)) ?_
    ext g
    exact (frobeniusEmbedding_gen hℓ hℓ1 hq g.1 g.2.1 g.2.2).trans (congrArg L
      ((framedLift_toFramed _ hc (fun e => (hu e).1) (fun e => (hu e).2)
        (QuiverCoordinateRing.gen ℂ Q d g.1 g.2.1 g.2.2)).trans
        (centralLift_gen _ hc g.1 g.2.1 g.2.2)).symm)
  rw [hF]
  exact L.injective.comp (framedLift_injective _ hc (fun e => (hu e).1) (fun e => (hu e).2)
    (injective_frobeniusHom hℓ hℓ1 hq (fun _ _ _ _ => isLoopCentral_reflectionCoeff hq hℓ hℓ1)
      (injective_single hℓ hℓ1 hq (powersIndependent_oneArrow hℓ hℓ1 hq)) Q d _
      fun e => centralLift_gen _ _ e.1 e.2.1 e.2.2))

end FurtherTheory.QuiverAzumaya

end
