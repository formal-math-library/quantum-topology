/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Cocycles
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Intertwiner

/-!
# Invariant intertwiners of two equivariant families of frames

If a compact, simply connected group acts on everything, the intertwiners of two equivariant
families of frames can be chosen invariant: the translates of a global family differ from it by
phases, a cocycle of the group, which is a coboundary.

## Main results

* `FurtherNotions.MultiplicationIso.FrameSpace.exists_descent`: functions that descend to the base.
* `FurtherNotions.MultiplicationIso.FrameSpace.exists_invariant_intertwiner`: the invariant family.
-/

open Set AngleCocycle KTheory
open scoped Topology

noncomputable section

namespace FurtherNotions.MultiplicationIso.FrameSpace

variable {G X H P Q Z K : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q]
  [TopologicalSpace Z] [Group K] (F : FrameSpace Q Z K)

/-- A continuous family of functions that is constant along the changes of frame descends to the
base. -/
theorem exists_descent {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {e : A → Q → B}
    (he : Continuous fun q : A × Q => e q.1 q.2) (hk : ∀ a q k, e a (F.act q k) = e a q) :
    ∃ s : A → Z → B, Continuous (fun q : A × Z => s q.1 q.2) ∧ ∀ a q, e a q = s a (F.proj q) := by
  choose V hV hzV σ hσ hσp using F.exists_section
  have hs : ∀ a q z, F.proj q = z → e a q = e a (σ z z) := fun a q z hq => by
    obtain ⟨k, hk'⟩ := F.exists_act_eq (q := q) (q' := σ z z) (by rw [hq, hσp z z (hzV z)])
    rw [← hk', hk]
  refine ⟨fun a z => e a (σ z z), continuous_iff_continuousAt.2 fun q₀ => ?_,
    fun a q => hs a q _ rfl⟩
  have hc : ContinuousOn (fun q : A × Z => e q.1 (σ q₀.2 q.2)) (Prod.snd ⁻¹' V q₀.2) :=
    he.comp_continuousOn (continuousOn_fst.prodMk
      ((hσ q₀.2).comp continuousOn_snd fun q hq => hq))
  have hn : Prod.snd ⁻¹' V q₀.2 ∈ 𝓝 q₀ :=
    ((hV _).preimage continuous_snd).mem_nhds (hzV q₀.2)
  refine (hc.continuousAt hn).congr ?_
  filter_upwards [hn] with q hq
  exact hs q.1 _ q.2 (hσp _ _ hq)

/-- **The invariant family of intertwiners.** -/
theorem exists_invariant_intertwiner [Nontrivial H] [IsTopologicalGroup G] [CompactSpace G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [CompactSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    [MulAction G Q] [ContinuousSMul G Q] (hline : HasTrivialLineBundles Z)
    (hproj : ∀ (g : G) q, F.proj (g • q) = g • F.proj q)
    (hact : ∀ (g : G) q k, g • F.act q k = F.act (g • q) k)
    {L R : K →* unitary (H →L[ℂ] H)} (hF : F.IsCompatible L R) (τ : CompactOperatorBundle G X H P)
    {f f' : Q → P} (hf : Continuous f) (hf' : Continuous f')
    (hff' : ∀ q, τ.proj (f q) = τ.proj (f' q)) (hfa : ∀ q k, f (F.act q k) = τ.act (f q) (L k))
    (hfa' : ∀ q k, f' (F.act q k) = τ.act (f' q) (R k))
    (hfg : ∀ (g : G) q, f (g • q) = g • f q) (hfg' : ∀ (g : G) q, f' (g • q) = g • f' q) :
    ∃ W : Q → unitary (H →L[ℂ] H), IsStrongOn W univ ∧ (∀ q, τ.act (f q) (W q) = f' q) ∧
      (∀ q k, W (F.act q k) = star (L k) * W q * R k) ∧
      ∀ (g : G) q, W (g • q) = W q := by
  obtain ⟨W, hW, hWf, hWk⟩ := exists_intertwiner hF hline τ hf hf' hff' hfa hfa'
  have hex : ∀ (g : G) q, ∃ θ, W (g • q) = phase θ * W q := fun g q =>
    τ.exists_phase_of_act_eq (p := f (g • q)) (by
      rw [hWf, hfg', hfg, ← τ.smul_act, hWf])
  choose e he using hex
  have hek : ∀ g q k, e g (F.act q k) = e g q := fun g q k => by
    have h := he g (F.act q k)
    rw [hact, hWk, he, hWk, mul_phase_mul, mul_assoc (phase _)] at h
    exact (phase_mul_inj h).symm
  have hec : Continuous fun q : G × Q => e q.1 q.2 := continuousOn_univ.1 (continuousOn_phase
    (hW.comp continuous_smul.continuousOn fun _ _ => trivial)
    (hW.comp continuous_snd.continuousOn fun _ _ => trivial) fun q _ => he q.1 q.2)
  obtain ⟨s, hs, hes⟩ := F.exists_descent hec hek
  obtain ⟨h, hh, hsh⟩ := exists_primitive_action hs fun g g' z => by
    obtain ⟨V, -, hzV, σ, -, hσ⟩ := F.exists_section z
    have hz : F.proj (σ z) = z := hσ z hzV
    have h₁ := he (g * g') (σ z)
    rw [mul_smul, he, he, ← mul_assoc, ← phase_add] at h₁
    have h₂ := phase_mul_inj h₁
    rw [hes, hes, hes, hproj, hz] at h₂
    exact h₂.symm
  refine ⟨fun q => phase (h (F.proj q)) * W q,
    hW.phase_mul (hh.comp F.continuous_proj).continuousOn,
    fun q => by rw [τ.act_phase_mul, hWf], fun q k => ?_, fun g q => ?_⟩
  · beta_reduce
    rw [F.proj_act, hWk, mul_phase_mul, mul_assoc (phase _)]
  · beta_reduce
    rw [hproj, he, hes, hsh, ← mul_assoc, ← phase_add, add_sub_cancel]

end FurtherNotions.MultiplicationIso.FrameSpace
