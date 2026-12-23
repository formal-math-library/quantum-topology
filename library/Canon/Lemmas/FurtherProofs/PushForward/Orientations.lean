/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.SignedOrientation
import Canon.Lemmas.FurtherProofs.PushForward.SurfaceValues

/-!
# Orientations of surfaces for all levels

The restrictions of flat connections to the outgoing circles of surfaces have orientations for which
the push-forwards are the operations of the Verlinde rings, for each level, twisting and torus.

## Main results

* `FurtherProofs.PushForward.exists_orientations`: these orientations.
-/

noncomputable section

open Topology LieAlgebra.IsKilling QuantumGroup Module
open scoped Matrix.Norms.L2Operator TensorProduct

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieStrata PushPull

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction

/-- **Orientations for all levels**: push-forwards along surfaces are known from the values at the
weights of the level. -/
theorem exists_orientations {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ) (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    ∃ O : ∀ g p m : ℕ, NormalSpinors G g p m (finrank ℂ L),
    ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
      (b : (rootSystem H).Base) (N : ℕ) (C : CartanDatum (Fin N))
      (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e →
      (∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
        Gauge.lieAlgebra (matrixSubmonoid G)) →
    ∀ (h : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [Nontrivial K] (P : Type) [TopologicalSpace P] [MulAction G P]
      (τ : CompactOperatorBundle G (Conjugation G) K P),
      HasLevel φ H (fun _ => C) e τ (fun _ => (h : ℤ) + C.dualCoxeterNumber) →
    ∀ T : PowerSystem τ (finrank ℂ L),
      ∃ (Φ : Verlinde.ring C h ≃+ τ.TwistedKDegree (finrank ℂ L))
        (Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree (finrank ℂ L))) ≃+ T.CirclesK k),
        (∀ k x z, T.IsPowerClass k x z ↔ z = Ψ k (PiTensorProduct.tprod ℤ x)) ∧
        ∀ (g p m : ℕ) (v : ⨂[ℤ]^p (τ.TwistedKDegree (finrank ℂ L)))
          (w : ⨂[ℤ]^(m + 1) (τ.TwistedKDegree (finrank ℂ L))) (y : T.CirclesK (m + 1)),
          (∀ σ, tensorValue (fun x => (ringValue C h x).comp Φ.symm.toAddMonoidHom) σ w =
            surfaceValue C h g (fun x => tensorValue
              (fun x => (ringValue C h x).comp Φ.symm.toAddMonoidHom) (fun _ => x) v) σ) →
          IsTubePush T (O g p m) (Ψ p v) y → y = Ψ (m + 1) w := by
  classical
  obtain ⟨H', _, b₁, b', θ, hA, hb, hF⟩ := exists_isCompactFrame hG
  obtain ⟨ε₀, hε₀, hε₁, hε⟩ := exists_circlesTube G (finrank ℂ L)
  have S : ∀ k, SpinorModule (Fin k → G) (Fin k → ThomSpace G (finrank ℂ L)) powerForm := fun k =>
    (nonempty_powerSpinors G L φ hG k).some
  obtain ⟨η, hη⟩ := exists_powers G L φ hG hε₀ hε₁ hε S
  have O₀ : ∀ g p m, NormalSpinors G g p m (finrank ℂ L) := fun g p m =>
    (QuantisationTheory.SurfaceCorrespondence.nonempty_normalSpinors_of_compactForm hG).some
  choose ε hsign using fun g p m => exists_isCharacterSign hG hF hε (S p) (S (m + 1)) (O₀ g p m)
  choose O hO using fun g p m => exists_signedOrientation (O₀ g p m) (η (m + 1) * ε g p m * η p)
  refine ⟨O, fun H _ _ b N C e hC hcor h K _ _ _ _ P _ _ τ hτ T => ?_⟩
  choose t ht using fun w : Point C h => exists_levelPoint hcor (fun _ => C) e (fun _ => h)
    fun _ => w.1
  obtain ⟨Φ, Ψ, E, hΨ, hE, hgen, hval⟩ := hη H b N C e hC hcor h K P τ hτ T t ht
  refine ⟨Φ, Ψ, hΨ, fun g p m v w y hw hy => ?_⟩
  have hy' := (hO g p m T _ y).1 hy
  obtain ⟨w', hw'⟩ := (Ψ (m + 1)).surjective (((η (m + 1) * ε g p m * η p : ℤˣ) : ℤ) • y)
  obtain ⟨r, hr⟩ := hgen p v
  obtain ⟨r', hr'⟩ := hgen (m + 1) w'
  exact eq_of_values (hC.isFiniteType ()) (hC.isIndecomposable ()) Φ (Ψ (m + 1)) hw'
    (fun x => hval p v r hr fun _ => x) (hval (m + 1) w' r' hr')
    ((hsign g p m).character_eq hA hb hε₀ hε₁ hC hcor hτ ht (hE p) hr (hE (m + 1))
      ((congrArg Subtype.val hw').symm.trans hr') hy') hw

end FurtherProofs.PushForward
