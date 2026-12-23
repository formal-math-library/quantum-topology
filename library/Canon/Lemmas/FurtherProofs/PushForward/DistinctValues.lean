/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.CirclesTube
import Canon.Lemmas.FurtherProofs.PushForward.OutgoingRepresentations
import Canon.Lemmas.FurtherProofs.PushForward.PowerUnit
import Canon.Lemmas.FurtherProofs.PushForward.RingValues
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.InfiniteFibre

/-!
# Values of surfaces at different weights

A value of a surface is a multiple of the class of the circles whose character vanishes at the
tuples of different weights: representations act in the same way at all outgoing circles, and the
Verlinde ring separates the weights.

## Main results

* `FurtherProofs.PushForward.character_eq_zero_of_ne`: the values at different weights vanish.
-/

noncomputable section

open Topology LieAlgebra.IsKilling QuantumGroup Module
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle PushPull

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ}
  {C : CartanDatum (Fin N)} {e : (Σ _ : Unit, Fin N) ≃ ↥b.support} {K P : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}

set_option maxHeartbeats 1000000 in
/-- **The values of a surface vanish at different weights.** -/
theorem character_eq_zero_of_ne (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hA : IsAdaptedDecomposition G φ H b (fun _ => C) e) {h : ℕ}
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (h : ℤ) + C.dualCoxeterNumber)
    {T : PowerSystem τ (finrank ℂ L)} {g p m : ℕ} {ε : ℝ}
    (hε : IsOpenEmbedding (circlesTube G (finrank ℂ L) ε (m + 1)).1)
    (S : SpinorModule (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G (finrank ℂ L)) powerForm)
    {O : NormalSpinors G g p m (finrank ℂ L)} {x : T.CirclesK p} {y E : T.CirclesK (m + 1)}
    (hE : (T.twisting (m + 1)).IsStablePush hε S.thomClass E.val)
    {q : equivariantK0 (1 : (Fin (m + 1) → G) →* (ℂ →ₐ[ℂ] ℂ))} (hy : y.val = repAct q E.val)
    (hxy : IsTubePush T O x y) {σ : Fin (m + 1) → Point C h} {t : Fin (m + 1) → G}
    (ht : ∀ i, IsLevelPoint φ H (fun _ => C) e (fun _ => h) (fun _ => (σ i).1) (t i))
    {k : Fin (m + 1)} (hk : σ k ≠ σ 0) : equivariantK0.character t q = 0 := by
  have := hG.simplyConnectedSpace
  have hC := hA.isFiniteType ()
  have hI := hA.isIndecomposable ()
  have hK := hτ.not_finiteDimensional (j := ()) hC hI hI.1.some
    (by simp only [CartanDatum.dualCoxeterNumber]; omega)
  obtain ⟨ε₁, hε₁, hε₁', -⟩ := exists_circlesTube G (finrank ℂ L)
  have S₁ : SpinOrientation G (finrank ℂ L) := (Spinors.nonempty_spinOrientation hG).some
  have hx₁ := exists_unitClass (k := fun _ : Unit => h) hA hG hτ hK S₁ hε₁ hε₁'
  have hu := exists_unitRing_addEquiv C h
  obtain ⟨Φ, x₁, -, hgen, hval⟩ := hx₁
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := exists_ringValue_ne hC hI hk
  have hf := hgen (Φ (u v))
  obtain ⟨f, hf⟩ := hf
  have hr (j : Fin (m + 1)) : equivariantK0.character t (repAct (repPull (factorHom G j) f) q) =
      ringValue C h (σ j) v * equivariantK0.character t q := by
    rw [hu, ← Φ.symm_apply_apply (u v), hval _ f hf (fun _ => σ j) _ (ht j)]
    exact (FurtherProofs.CoherentStates.character_k0Product (isCommutingPair_numbers 1) _ _
      _).trans (congrArg (· * _) (character_repPull _ _ _))
  have h7 := (exists_repAct_eq hG hA hτ hK T hε S hE).2.2 _
    (repAct_sub_eq_zero hy (repAct_eq_of_isTubePush hG hxy f k)) σ t ht
  rw [map_sub, hr, hr, ← sub_mul] at h7
  exact (mul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 hv)

end FurtherProofs.PushForward
