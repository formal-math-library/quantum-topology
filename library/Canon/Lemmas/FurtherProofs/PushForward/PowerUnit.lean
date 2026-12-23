/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.LevelPoint
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.LieAlgebra
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.UnitClass
import Canon.Lemmas.FurtherProofs.PushForward.CirclesTube
import Canon.Lemmas.FurtherProofs.PushForward.GroupIsomorphism
import Canon.Lemmas.FurtherProofs.PushForward.UnitClass
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Values

/-!
# The unit class of several circles

The push-forward of the trivial representation from the units of `k` circles generates their twisted
`K`-group over the representations, which has the rank of the Verlinde ring of `k` simple factors:
it is the unit class of the group of block diagonal matrices.

## Main results

* `FurtherProofs.PushForward.exists_blockUnitClass`: the class of the block diagonal matrices.
* `FurtherProofs.PushForward.exists_repAct_eq`: **the unit class of `k` circles generates.**
-/

noncomputable section

open Topology Module LieAlgebra.IsKilling QuantumGroup
open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle
open QuantisationTheory.SurfaceCorrespondence
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open PushPull

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- The unit class of a group whose dimension is `d`. -/
private theorem exists_unitClass_of_finrank_eq {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    {b : (rootSystem H).Base} {J : Type} [Fintype J] [DecidableEq J] {I : J → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
    {e : (Σ j, I j) ≃ ↥b.support} {k : J → ℕ} (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (hK : ¬ FiniteDimensional ℂ K) {d : ℕ} (hd : finrank ℂ L = d) :
    ∃ (S : SpinOrientation G d) (ε : ℝ) (hε : IsOpenEmbedding (unitTube G d ε).1)
      (_ : Verlinde.productRing C k ≃+ τ.TwistedKDegree d) (x₁ : τ.TwistedKDegree d),
      (τ.suspension d).IsStablePush hε S.lie.thomClass x₁.val ∧
      (∀ x : τ.TwistedKDegree d, ∃ r, x.val = repAct r x₁.val) ∧
      ∀ r, repAct r x₁.val = 0 → ∀ (σ : ∀ j, {σ // σ ∈ Verlinde.levelWeights (C j) (k j)}) t,
        IsLevelPoint φ H C e k (fun j => (σ j).1) t → equivariantK0.character t r = 0 := by
  subst hd
  have := hG.simplyConnectedSpace
  have hS : Nonempty (SpinOrientation G (finrank ℂ L)) := Spinors.nonempty_spinOrientation hG
  obtain ⟨S⟩ := hS
  have hε := exists_circlesTube G (finrank ℂ L)
  obtain ⟨ε, hε₀, hε, -⟩ := hε
  have hu := exists_unitClass h hG hτ hK S hε₀ hε
  obtain ⟨Φ, x₁, hx₁, hgen, hval⟩ := hu
  refine ⟨S, ε, hε, Φ, x₁, hx₁, hgen, fun r hr σ t ht => ?_⟩
  rw [← hval 0 r hr.symm σ t ht, map_zero]
  rfl

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ}
  {C : CartanDatum (Fin N)} {e : (Σ _ : Unit, Fin N) ≃ ↥b.support}

/-- **The unit class of the group of block diagonal matrices.** -/
private theorem exists_blockUnitClass (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (h : IsAdaptedDecomposition G φ H b (fun _ => C) e) {κ : ℕ}
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (κ : ℤ) + C.dualCoxeterNumber)
    (hK : ¬ FiniteDimensional ℂ K) (T : PowerSystem τ (finrank ℂ L)) (k : ℕ)
    [CompactSpace (blockGroup G (Fin k))] :
    ∃ (P' : Type) (_ : TopologicalSpace P') (_ : MulAction (blockGroup G (Fin k)) P')
      (τ' : CompactOperatorBundle (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k))) K P')
      (F : τ'.PullbackFrames (EquivariantMap.fst : EquivariantMap (blockGroup G (Fin k))
        (Suspended (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k)))
          (k * finrank ℂ L)) _) → T.Frames k)
      (S' : SpinOrientation (blockGroup G (Fin k)) (k * finrank ℂ L)) (ε' : ℝ)
      (hε' : IsOpenEmbedding (unitTube (blockGroup G (Fin k)) (k * finrank ℂ L) ε').1)
      (_ : Verlinde.productRing (fun _ : Fin k => C) (fun _ => κ) ≃+
        τ'.TwistedKDegree (k * finrank ℂ L)) (x₁ : τ'.TwistedKDegree (k * finrank ℂ L)),
      IsBundleMapAlong (blockEquiv G (Fin k)).symm.toMonoidHom (τ'.suspension (k * finrank ℂ L))
        (T.twisting k) (blockCircles G (finrank ℂ L) k) F ∧
      (τ'.suspension (k * finrank ℂ L)).IsStablePush hε' S'.lie.thomClass x₁.val ∧
      (∀ x : τ'.TwistedKDegree (k * finrank ℂ L), ∃ r, x.val = repAct r x₁.val) ∧
      ∀ r, repAct r x₁.val = 0 → ∀ (σ : Fin k → Point C κ) (t : Fin k → G),
        (∀ i, IsLevelPoint φ H (fun _ => C) e (fun _ => κ) (fun _ => (σ i).1) (t i)) →
          equivariantK0.character (blockEquiv G (Fin k) t) r = 0 := by
  have hB := exists_blockDecomposition hG h k
  obtain ⟨L', _, _, _, _, φ', H', _, _, b', e', hG', h', hd, he'⟩ := hB
  have hT := exists_blockTwisting hτ T k he' hG' h'.toIsFactorDecomposition
  obtain ⟨P', i₁, i₂, τ', F, hτ', hb⟩ := hT
  have hu := exists_unitClass_of_finrank_eq (k := fun _ : Fin k => κ) h' hG' hτ' hK hd
  obtain ⟨S', ε', hε', Φ, x₁, hx₁, hgen, hval⟩ := hu
  exact ⟨P', i₁, i₂, τ', F, S', ε', hε', Φ, x₁, hb, hx₁, hgen, fun r hr σ t ht =>
    hval r hr σ _ (isLevelPoint_blockEquiv hτ he' ht)⟩

set_option maxHeartbeats 1000000 in
/-- **The unit class of `k` circles generates**, their group has the rank of the ring of `k`
simple factors, and what kills the class vanishes at the level points. -/
theorem exists_repAct_eq (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (h : IsAdaptedDecomposition G φ H b (fun _ => C) e) {κ : ℕ}
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (κ : ℤ) + C.dualCoxeterNumber)
    (hK : ¬ FiniteDimensional ℂ K) (T : PowerSystem τ (finrank ℂ L)) {k : ℕ} {ε : ℝ}
    (hε : IsOpenEmbedding (circlesTube G (finrank ℂ L) ε k).1)
    (S : SpinorModule (Fin k → G) (Fin k → ThomSpace G (finrank ℂ L)) powerForm) {E : T.CirclesK k}
    (hE : (T.twisting k).IsStablePush hε S.thomClass E.val) :
    Nonempty (Verlinde.productRing (fun _ : Fin k => C) (fun _ => κ) ≃+ T.CirclesK k) ∧
      (∀ x : T.CirclesK k, ∃ r, x.val = repAct r E.val) ∧
      ∀ r, repAct r E.val = 0 → ∀ (σ : Fin k → Point C κ) (t : Fin k → G),
        (∀ i, IsLevelPoint φ H (fun _ => C) e (fun _ => κ) (fun _ => (σ i).1) (t i)) →
          equivariantK0.character t r = 0 := by
  have := compactSpace_blockGroup (G := G) (ι := Fin k)
  have hu := exists_blockUnitClass hG h hτ hK T k
  obtain ⟨P', _, _, τ', F, S', ε', hε', Φ, x₁, hb, hx₁, hgen, hval⟩ := hu
  have hE' := exists_pullClass_eq hG hb hE hx₁
  obtain ⟨η, hη⟩ := hE'
  have hA := hb.exists_generator continuous_blockEquiv_symm continuous_blockEquiv (E := E)
    (x₁ := x₁) hη hgen
  obtain ⟨⟨A⟩, hgen', h0⟩ := hA
  refine ⟨⟨Φ.trans A⟩, hgen', fun r hr σ t ht => ?_⟩
  obtain ⟨r', hr', hc⟩ := h0 r hr
  exact (hc t).symm.trans (hval r' hr' σ t ht)

end FurtherProofs.PushForward
