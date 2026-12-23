/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.LoopGroup
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeRoundTrip
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Isomorphisms of loop group spaces and of their holonomy manifolds

Two Hamiltonian loop group spaces with proper moment maps are isomorphic exactly when their
holonomy manifolds are: an isomorphism descends along the projections, and conversely lifts
through the identification of a loop group space with the fibre product of its holonomy manifold
and the connections over the group.

## Main results

* `LieGroup.IsHolonomyManifold.exists_diffeomorph_iff`: this equivalence.
-/

open Set Function
open scoped Manifold ContDiff

universe v

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Pull-back along a surjection with surjective differentials is injective on forms. -/
theorem eq_of_pullback_eq_of_surjective {q : N → M} (hsurj : Surjective q)
    (hd : ∀ z, Surjective (mfderiv I J q z))
    {η η' : (m : M) → TangentSpace J m [⋀^Fin k]→L[ℝ] V}
    (h : pullback I J q η = pullback I J q η') : η = η' := by
  funext x
  obtain ⟨z, rfl⟩ := hsurj x
  ext w
  choose v hv using fun i => hd z (w i)
  have h2 := congrArg (fun α : (z : N) → TangentSpace I z [⋀^Fin k]→L[ℝ] V => α z v) h
  simp only [pullback_apply] at h2
  rwa [show (fun i => mfderiv I J q z (v i)) = w from funext hv] at h2

end Manifold

namespace LieGroup

open SobolevLoop

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]

/-- **Isomorphisms.** Two loop group spaces with proper moment maps are isomorphic if and only if
their holonomy manifolds are isomorphic. -/
theorem IsHolonomyManifold.exists_diffeomorph_iff (m : OrthogonalStructure 𝓘(ℝ, E) G)
    {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {N N' : Type v}
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [MulAction (SobolevLoop E G s) N]
    [TopologicalSpace N'] [ChartedSpace F' N'] [IsManifold 𝓘(ℝ, F') ∞ N']
    [MulAction (SobolevLoop E G s) N']
    {d d' : ℕ} {M M' : Type v} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [MulAction G M]
    [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin d')) M'] [IsManifold (𝓡 d') ∞ M'] [MulAction G M']
    {σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : N → LoopConnection E s}
    {σ' : (x : N') → TangentSpace 𝓘(ℝ, F') x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ' : N' → LoopConnection E s}
    {τ : (p : M) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {q : N → M}
    {τ' : (p : M') → TangentSpace (𝓡 d') p [⋀^Fin 2]→L[ℝ] ℝ} {Φ' : M' → G} {q' : N' → M'}
    (hΨ : IsProperMap Ψ) (hΨ' : IsProperMap Ψ')
    (hq : IsHolonomyManifold 𝓘(ℝ, F) (𝓡 d) m σ Ψ Φ q)
    (hτ : Manifold.pullback 𝓘(ℝ, F) (𝓡 d) q τ =
      σ + Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ (loopConnectionForm m))
    (hq' : IsHolonomyManifold 𝓘(ℝ, F') (𝓡 d') m σ' Ψ' Φ' q')
    (hτ' : Manifold.pullback 𝓘(ℝ, F') (𝓡 d') q' τ' =
      σ' + Manifold.pullback 𝓘(ℝ, F') 𝓘(ℝ, LoopConnection E s) Ψ' (loopConnectionForm m)) :
    (∃ e : N ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F')⟯ N', (∀ (γ : SobolevLoop E G s) x, e (γ • x) = γ • e x) ∧
        Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F') e σ' = σ ∧ ∀ x, Ψ' (e x) = Ψ x) ↔
      ∃ f : M ≃ₘ⟮𝓡 d, 𝓡 d'⟯ M', (∀ (g : G) p, f (g • p) = g • f p) ∧
        Manifold.pullback (𝓡 d) (𝓡 d') f τ' = τ ∧ ∀ p, Φ' (f p) = Φ p := by
  have hσ := hq.isHamiltonian
  have hσ' := hq'.isHamiltonian
  let := gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, sec, g, hcov⟩ := exists_gaugeCover (E := E) (G := G) (s := s)
  have hQ := Manifold.isGaugeQuotient_of_submersion (Ω := basedSubgroup E G s)
    (hol := fun a => loopHolonomy a 1) hσ.contMDiffSMul.contMDiff_smul hσ.contMDiff_momentMap hΨ
    (fun u _ z => hσ.momentMap_smul u z) hq.contMDiff hq.surjective hq.surjective_mfderiv
    hq.eq_iff hq.momentMap_eq
  have hQ' := Manifold.isGaugeQuotient_of_submersion (Ω := basedSubgroup E G s)
    (hol := fun a => loopHolonomy a 1) hσ'.contMDiffSMul.contMDiff_smul hσ'.contMDiff_momentMap hΨ'
    (fun u _ z => hσ'.momentMap_smul u z) hq'.contMDiff hq'.surjective hq'.surjective_mfderiv
    hq'.eq_iff hq'.momentMap_eq
  have hdq := hq.contMDiff.mdifferentiable (n := ∞) (by simp)
  have hdq' := hq'.contMDiff.mdifferentiable (n := ∞) (by simp)
  have hdΨ' := hσ'.contMDiff_momentMap.mdifferentiable (n := ∞) (by simp)
  -- the pull-back of the defining equation of `τ'` along a map over the moment maps
  have key : ∀ e : N → N', MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F') e → (∀ x, Ψ' (e x) = Ψ x) →
      Manifold.pullback 𝓘(ℝ, F) (𝓡 d') (q' ∘ e) τ' =
        Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, F') e σ' +
          Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) Ψ (loopConnectionForm m) := by
    intro e he heΨ
    rw [Manifold.pullback_comp_form hdq' he, hτ', Manifold.pullback_add,
      ← Manifold.pullback_comp_form hdΨ' he, show Ψ' ∘ e = Ψ from funext heΨ]
  constructor
  · rintro ⟨e, hsmul, heσ, heΨ⟩
    obtain ⟨f, hfq, hfΦ⟩ := hQ.exists_descendedDiffeomorph hcov hq.contMDiff hq.surjective_mfderiv
      hQ' hq'.contMDiff hq'.surjective_mfderiv e heΨ fun u _ => hsmul u
    refine ⟨f, fun k p => ?_,
      Manifold.eq_of_pullback_eq_of_surjective hq.surjective hq.surjective_mfderiv ?_, hfΦ⟩
    · obtain ⟨c, -, hc⟩ := exists_constLoop (E := E) (G := G) (s := s)
      obtain ⟨z, rfl⟩ := hq.surjective p
      rw [hfq, ← hc k 0, ← hq.map_smul, hfq, hsmul, hq'.map_smul]
    · rw [← Manifold.pullback_comp_form (f.mdifferentiable (by simp)) hdq,
        show ⇑f ∘ q = q' ∘ e from funext hfq, key e (e.mdifferentiable (by simp)) heΨ, heσ,
        hτ]
  · rintro ⟨f, hfG, hfτ, hfΦ⟩
    obtain ⟨e, heq, heΨ, hsmul, -⟩ := hQ.exists_liftedDiffeomorph hcov hq.contMDiff
      hq.surjective_mfderiv hQ' hq'.contMDiff hq'.surjective_mfderiv f hfΦ hσ.momentMap_smul
      hσ'.momentMap_smul fun u z z' hz => by rw [hq'.map_smul, hq.map_smul, hz, hfG]
    refine ⟨e, hsmul, ?_, heΨ⟩
    have h := key e (e.mdifferentiable (by simp)) heΨ
    rw [show q' ∘ ⇑e = f ∘ q from funext heq,
      Manifold.pullback_comp_form (f.mdifferentiable (by simp)) hdq, hfτ, hτ] at h
    exact (add_right_cancel h).symm

end LieGroup
