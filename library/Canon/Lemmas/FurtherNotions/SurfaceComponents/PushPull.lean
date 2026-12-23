/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceComponents.LevelTubes
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SurfaceOperations

/-!
# Pull-back and push-forward for surfaces with several components

The restrictions of flat connections to the outgoing circles have `K`-orientations, for all surfaces
each of whose components has an outgoing circle, for which pull-back from the incoming circles
followed by push-forward is given by the theory of the Verlinde ring.

## Main results

* `FurtherNotions.SurfaceComponents.exists_pushPull`: the orientations.
-/

noncomputable section

open BordismB CategoryTheory Module KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup FurtherProofs.PushForward
open scoped Matrix.Norms.L2Operator TensorProduct

namespace FurtherNotions.SurfaceComponents

/-- **Orientations of the restrictions to the outgoing circles** for all surfaces, levels and
twistings: pull-back followed by push-forward is given by the theory of the Verlinde ring. -/
theorem exists_pushPull {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) :
    ∃ O : ∀ {p q : ℕ} (T : SurfaceType p q), KOrientation (T.outMap G) (finrank ℂ L * p)
      (finrank ℂ L * q),
    ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
      (b : (rootSystem H).Base) (N : ℕ) (C : CartanDatum (Fin N))
      (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e →
      (∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
        Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) →
    ∀ (h : ℕ) (τ : Twisting G (Conjugation G)),
      HasLevel φ H (fun _ => C) e τ.bundle (fun _ => (h : ℤ) + C.dualCoxeterNumber) →
      (∀ k, Function.Bijective (PiTensorProduct.lift (τ.powerProduct (finrank ℂ L) k))) ∧
      (∀ {p q : ℕ} (T : SurfaceType p q), Nonempty ((O T).Identification (T.inMap G)
        (τ.power p).bundle (τ.power q).bundle)) ∧
      ∀ (R : TQFT 1 (ModuleCat.{0} ℤ)) (ψ : Verlinde.ring C h ≃+ R.obj circle), HasLevelValues R ψ →
        ∃ χ : τ.bundle.TwistedKDegree (finrank ℂ L) ≃ₗ[ℤ] R.obj circle,
          ∀ {p q : ℕ} (T : SurfaceType p q)
            (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)),
            T.IsTypeOf W → ∀ θ v,
              PiTensorProduct.lift (τ.powerProduct (finrank ℂ L) q) (R.operationOn χ W v) =
                (O T).pushPull (T.inMap G) θ
                  (PiTensorProduct.lift (τ.powerProduct (finrank ℂ L) p) v) := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  have h := exists_levelTubes G L φ hG
  obtain ⟨D, hD, hval⟩ := h
  have h := exists_orientations_of_tubes (hasThomProducts_pi hG) hD
  obtain ⟨O, hO⟩ := h
  exact ⟨@O, fun H _ _ b N X e hX hcor l τ hτ => hO τ fun K P Q _ _ _ _ _ _ _ _ τ' κ hK ν T =>
    hval H b N X e hX hcor l K P τ' hK (hasLevel_of_pairing hG hτ ν.some) T⟩

end FurtherNotions.SurfaceComponents
