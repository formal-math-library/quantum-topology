/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.MonodromySplitting
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.MovedFrames

/-!
# The monodromy of the powers of a twisting

Along a loop in one factor of a power of a group the power of a twisting has the monodromy of the
twisting.

## Main results

* `KTheory.ConjugationTwisting.PowerSystem.hasLoopMonodromy`: the monodromy in one factor.
-/

noncomputable section

open Set

namespace KTheory.ConjugationTwisting.PowerSystem

variable {G K P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

/-- **The monodromy of a power of a twisting** along a loop in the factor `j`. -/
theorem hasLoopMonodromy (T : PowerSystem τ d) {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {a : (ι → ℝ) → G} {γ : ℝ → Conjugation G} {ℓ : ι → ℝ} (h : τ.HasLoopMonodromy a γ ℓ)
    (ρ : Fin k → ι → κ) (j : Fin k) {ℓ' : κ → ℝ}
    (hℓ : ∀ y : κ → ℝ, ∑ x, ℓ' x * y x = ∑ x, ℓ x * y (ρ j x)) :
    (T.twisting k).HasLoopMonodromy (fun y i => a fun x => y (ρ i x))
      (fun s i => (γ (if i = j then s else 0), 0)) ℓ' := by
  obtain ⟨θ, F, hF, hFp, hFg, hFa, hθp, hθs⟩ := T.exists_frameProduct k
  obtain ⟨hγ, ⟨S⟩, hS⟩ := h
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
  let c (i : Fin k) (s : ℝ) : ℝ := if i = j then s else 0
  have hc i s (hs : s ∈ Icc (0 : ℝ) 1) : c i s ∈ Icc (0 : ℝ) 1 := by
    dsimp only [c]
    split_ifs
    exacts [hs, by simp]
  have hcc i : Continuous (c i) := by
    dsimp only [c]
    split_ifs
    exacts [continuous_id, continuous_const]
  have hR i : IsStrongOn (fun q : ℝ × (κ → ℝ) => S.rep (c i q.1) fun x => q.2 (ρ i x))
      (Icc 0 1 ×ˢ univ) := by
    have h : IsStrongOn (fun q : ℝ × (ι → ℝ) => S.rep q.1 q.2) (Icc 0 1 ×ˢ univ) :=
      S.continuous_rep
    have hg : Continuous fun q : ℝ × (κ → ℝ) => (c i q.1, fun x => q.2 (ρ i x)) :=
      ((hcc i).comp continuous_fst).prodMk (continuous_pi fun x =>
        (continuous_apply (ρ i x)).comp continuous_snd)
    exact h.comp hg.continuousOn fun q hq => ⟨hc i q.1 hq.1, trivial⟩
  let S₀ : CompactOperatorBundle.LoopSplitting (T.twisting k) (fun y i => a fun x => y (ρ i x))
      (fun s i => (γ (c i s), 0)) :=
    { frame := fun s => F (fun i => S.frame (c i s), 0)
      continuous_frame := hF.comp_continuousOn ((continuousOn_pi.2 fun i =>
        S.continuous_frame.comp (hcc i).continuousOn (hc i)).prodMk continuousOn_const)
      proj_frame := fun s hs => funext fun i => by rw [hFp, S.proj_frame _ (hc i s hs)]; rfl
      rep := fun s y => θ fun i => S.rep (c i s) fun x => y (ρ i x)
      continuous_rep := hθs _ _ hR
      rep_add := fun s hs y y' => (congrArg θ (funext fun i =>
        S.rep_add _ (hc i s hs) (fun x => y (ρ i x)) fun x => y' (ρ i x))).trans (map_mul θ _ _)
      rep_int := fun s hs m => (congrArg θ (funext fun i =>
        S.rep_int _ (hc i s hs) fun x => m (ρ i x))).trans (map_one θ)
      smul_frame := fun s hs y => by
        rw [← hFg, ← hFa]
        exact congrArg (fun p => F (p, 0)) (funext fun i => S.smul_frame _ (hc i s hs) _) }
  refine CompactOperatorBundle.hasLoopMonodromy_of_splitting _ ?_ S₀ (θ (Pi.mulSingle j w)) ?_
    fun y => ?_
  · refine funext fun i => Prod.ext ?_ rfl
    dsimp only
    split_ifs
    exacts [hγ, rfl]
  · refine Eq.trans (congrArg (fun p => F (p, 0)) (funext fun i => ?_)) (hFa _ 0 _)
    rcases eq_or_ne i j with rfl | hij
    · simp [c, hw]
    · simp [c, hij, τ.act_one]
  · let e : UnitAddCircle := ((∑ x, ℓ x * y (ρ j x) : ℝ) : UnitAddCircle)
    have hu : w * S.rep 1 (fun x => y (ρ j x)) = phase e * (S.rep 0 (fun x => y (ρ j x)) * w) := by
      refine Subtype.ext ?_
      rw [coe_phase_mul, Submonoid.coe_mul, Submonoid.coe_mul, AddCircle.toCircle_apply_mk,
        div_one]
      exact hS S w hw.symm _
    have he : ∑ i, Pi.single (M := fun _ => UnitAddCircle) j e i = e := by simp
    rw [hℓ]
    change θ _ * θ _ = phase e * (θ _ * θ _)
    rw [← map_mul, ← map_mul, ← he, ← hθp]
    refine congrArg θ (funext fun i => ?_)
    rcases eq_or_ne i j with rfl | hij
    · simpa [c] using hu
    · simp [c, hij]

end KTheory.ConjugationTwisting.PowerSystem
