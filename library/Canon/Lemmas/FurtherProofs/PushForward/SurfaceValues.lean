/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.DetectedPowers
import Canon.Lemmas.FurtherProofs.PushForward.DistinctValues

/-!
# The values of a surface

A surface takes a class of circles with given values at the weights of a level to one whose values
are those of the Verlinde ring, up to a sign.  The sign does not depend on the level, the twisting
or the torus.

## Main results

* `FurtherProofs.PushForward.IsCharacterSign.character_eq`: this statement.
-/

noncomputable section

open Topology LieAlgebra.IsKilling QuantumGroup Module
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieStrata PushPull

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H H' : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] [H'.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H' L] {b₀ : (rootSystem H).Base} {b₁ : (rootSystem H').Base}
  [DecidableEq b₁.support] {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {N : ℕ}
  {C : CartanDatum (Fin N)}
  {e : (Σ _ : Unit, Fin N) ≃ ↥b₀.support} {h : ℕ} {K P : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {T : PowerSystem τ (finrank ℂ L)}
  {b : LieAlgebra.Basis b₁.support H'} {θ : L →ₛₗ[starRingEnd ℂ] L}

/-- **The values of a surface** are those of the Verlinde ring, up to a sign. -/
theorem IsCharacterSign.character_eq {hF : IsCompactFrame (matrixSubmonoid G) φ b θ}
    (hA : b.A = b₁.cartanMatrix)
    (hb : ∀ i, b.h i = ((coroot ((i : H'.root) : LieModule.Weight ℂ H' L) : H') : L)) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : IsOpenEmbedding (unitTube G (finrank ℂ L) ε₀).1)
    {hε : ∀ k, IsOpenEmbedding (circlesTube G (finrank ℂ L) ε₀ k).1} {g p m : ℕ}
    {S : SpinorModule (Fin p → G) (Fin p → ThomSpace G (finrank ℂ L)) powerForm}
    {S' : SpinorModule (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G (finrank ℂ L)) powerForm}
    {O : NormalSpinors G g p m (finrank ℂ L)} {η : ℤˣ} (hη : IsCharacterSign hF hε S S' O η)
    (hC : IsFactorDecomposition H b₀ (fun _ => C) e)
    (hcor : ∀ a ∈ b₀.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (matrixSubmonoid G))
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (h : ℤ) + C.dualCoxeterNumber)
    {t : Point C h → G}
    (ht : ∀ w, IsLevelPoint φ H (fun _ => C) e (fun _ => h) (fun _ => w.1) (t w))
    {x E : T.CirclesK p} {x' E' : T.CirclesK (m + 1)}
    {r : equivariantK0 (1 : (Fin p → G) →* (ℂ →ₐ[ℂ] ℂ))}
    {r' : equivariantK0 (1 : (Fin (m + 1) → G) →* (ℂ →ₐ[ℂ] ℂ))}
    (hE : (T.twisting p).IsStablePush (hε p) S.thomClass E.val) (hx : x.val = repAct r E.val)
    (hE' : (T.twisting (m + 1)).IsStablePush (hε (m + 1)) S'.thomClass E'.val)
    (hx' : x'.val = repAct r' E'.val) (hxx' : IsTubePush T O x x') (σ : Fin (m + 1) → Point C h) :
    equivariantK0.character (fun i => t (σ i)) r' = (η : ℤ) * surfaceValue C h g
      (fun w => equivariantK0.character (fun _ => t w) r) σ := by
  have hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ := hF.isCompactForm
  rw [surfaceValue]
  split_ifs with hσ
  · obtain ⟨u, e', hC', hlevel, hpoint⟩ := exists_conj_frame hF hb hC hcor
    have hτ' := hlevel K P τ _ hτ
    have hw := hpoint _ _ _ (ht (σ 0))
    obtain ⟨B, -, hB, hlev⟩ := exists_monodromies_prod_rootForms hF hA hb hC' hτ'
    obtain ⟨v, hv, hroots, -, hprod⟩ := hlev (σ 0) _ hw.2
    have hdet : IsDetected hF T (hε (m + 1)) S' ⟨hF.torusElement v, hF.torusElement_mem v⟩ :=
      isDetected hF hA hb hC' hτ' hε₀ hε₁ hε S' (w := σ 0)
        ((congrArg (IsLevelPoint φ H' (fun _ => C) e' (fun _ => h) fun _ => (σ 0).1) hv).mpr hw.2)
    have hval := hη K P τ T B v x E x' E' r r' (not_finiteDimensional_of_hasLevel hC hτ) hB
      hroots hE hx hE' hx' hxx' hdet
    have hconj (k : ℕ) (s : equivariantK0 (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ))) :
        equivariantK0.character (fun _ => hF.torusElement v) s =
          equivariantK0.character (fun _ => t (σ 0)) s := by
      rw [hv]
      exact equivariantK0.character_conj (fun _ => u) (fun _ => t (σ 0)) s
    have hne : ∏ α ∈ rootForms b, (1 - Complex.exp (2 * Real.pi * Complex.I * α v)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun α hα => sub_ne_zero.2 (hroots α hα).symm
    rw [hconj, hconj] at hval
    rw [hprod, Complex.ofReal_mul, Complex.ofReal_intCast] at hval hne
    rw [funext fun i => congrArg t (hσ i)]
    refine mul_left_cancel₀ (pow_ne_zero (g + m) hne) (hval.trans ?_)
    rw [mul_pow, inv_pow]
    field_simp [(mul_ne_zero_iff.1 hne).1]
  · push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    rw [mul_zero]
    exact character_eq_zero_of_ne hG ⟨hC, fun x => hcor _ (e x).2⟩ hτ (hε (m + 1)) S' hE' hx' hxx'
      (fun i => ht (σ i)) hk

end FurtherProofs.PushForward
