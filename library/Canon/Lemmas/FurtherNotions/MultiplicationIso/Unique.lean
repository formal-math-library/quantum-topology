/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Square

/-!
# Isomorphisms over the multiplication are unique

For a compact, simply connected group any two isomorphisms over the multiplication of a twisting
are isomorphic: their products of frames differ by an invariant, strongly continuous family of
unitary operators that is natural for changes of frame.

## Main results

* `FurtherNotions.MultiplicationIso.exists_iso`: the isomorphism.
-/

open Set AngleCocycle KTheory
open scoped Topology

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- **Two isomorphisms over the multiplication are isomorphic.** -/
theorem exists_iso (μ μ' : MultiplicationIso τ) :
    ∃ B : P → P → unitary (H →L[ℂ] H),
      (∀ v, Continuous fun x : P × P => (B x.1 x.2 : H →L[ℂ] H) v) ∧
      (∀ p q, τ.act (μ.frame p q) (B p q) = μ'.frame p q) ∧
      (∀ p q (u v : unitary (H →L[ℂ] H)),
        μ.left u * μ.right v * (B (τ.act p u) (τ.act q v) : H →L[ℂ] H) =
          B p q * (μ'.left u * μ'.right v)) ∧
      ∀ (g : G) p q, B (g • p) (g • q) = B p q := by
  obtain ⟨T, hTμ, hTf, hTp, hTs⟩ := exists_square μ
  obtain ⟨T', hTμ', hTf', hTp', hTs'⟩ := exists_square μ'
  have hcG : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have hscG : SimplyConnectedSpace (Conjugation G) := inferInstanceAs (SimplyConnectedSpace G)
  have hlpG : LocallyPathConnectedSpace (Conjugation G) :=
    inferInstanceAs (LocallyPathConnectedSpace G)
  have : ContinuousSMul G P := ⟨τ.continuous_smul⟩
  have h₂ : SimplyConnectedSpace (Conjugation G × Conjugation G) := SimplyConnectedSpace.prod
  have hline : HasTrivialLineBundles (Conjugation G × Conjugation G) :=
    (HasTrivialLineBundles.prod (Y := G) (V := G) hasTrivialLineBundles_group
      hasTrivialLineBundles_group : HasTrivialLineBundles (G × G))
  let F := (FrameSpace.ofTwisting τ).prod (FrameSpace.ofTwisting τ)
  have hF : F.IsCompatible T T' := by
    refine ⟨fun q k h => ?_, fun h => hTs h.1 h.2, fun h => hTs' h.1 h.2⟩
    have hk : ∀ p u, τ.act p u = p → ∃ θ, u = phase θ := fun p u hu => by
      simpa using τ.exists_phase_of_act_eq (hu.trans (τ.act_one p).symm)
    obtain ⟨a, ha⟩ := hk q.1 k.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := hk q.2 k.2 (congrArg Prod.snd h)
    have e : k = (phase a, phase b) := Prod.ext ha hb
    exact ⟨a + b, by rw [e, hTp], by rw [e, hTp']⟩
  obtain ⟨B, hB, hBf, hBk, hBg⟩ := F.exists_invariant_intertwiner (G := G) hline
    (fun g q => Prod.ext (τ.proj_smul g q.1) (τ.proj_smul g q.2))
    (fun g q k => Prod.ext (τ.smul_act g q.1 k.1) (τ.smul_act g q.2 k.2)) hF τ
    μ.continuous_frame μ'.continuous_frame (fun q => by rw [μ.proj_frame, μ'.proj_frame])
    (fun q k => hTf q.1 q.2 k.1 k.2) (fun q k => hTf' q.1 q.2 k.1 k.2)
    (fun g q => μ.frame_smul g q.1 q.2) (fun g q => μ'.frame_smul g q.1 q.2)
  refine ⟨fun p q => B (p, q), fun v => continuousOn_univ.1 (hB v), fun p q => hBf (p, q),
    fun p q u v => ?_, fun g p q => hBg g (p, q)⟩
  have h : T (u, v) * B (τ.act p u, τ.act q v) = B (p, q) * T' (u, v) := by
    rw [show B (τ.act p u, τ.act q v) = _ from hBk (p, q) (u, v), ← mul_assoc, ← mul_assoc,
      Unitary.mul_star_self, one_mul]
  simpa only [Submonoid.coe_mul, hTμ, hTμ'] using
    congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) h

end FurtherNotions.MultiplicationIso
