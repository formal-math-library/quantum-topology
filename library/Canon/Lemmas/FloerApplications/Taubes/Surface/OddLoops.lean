/-
Loops of symmetric maps with the same odd index are deformations of each other.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.LoopIndex
import Mathlib.Analysis.Convex.PartitionOfUnity
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Loops with an odd index

On the segment between two loops with the index `2k + 1` the constants that can be added to a loop
to give it this index form an open interval which is not empty.  A continuous choice of such
constants gives a deformation.

## Main result

* `FarFloer.Taubes.HasLoopIndex.exists_deformation`
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

/-- **Loops with the same odd index** are deformations of each other. -/
theorem HasLoopIndex.exists_deformation {A A' : ℝ → ℂ →L[ℝ] ℂ} {k : ℤ}
    (h : HasLoopIndex A (2 * k + 1)) (h' : HasLoopIndex A' (2 * k + 1)) :
    ∃ P : ℝ → ℝ → ℂ →L[ℝ] ℂ, P 0 = A ∧ P 1 = A' ∧ Continuous (fun q : ℝ × ℝ => P q.1 q.2) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, HasLoopIndex (P r) (2 * k + 1) := by
  let L (r t : ℝ) : ℂ →L[ℝ] ℂ := (1 - r) • A t + r • A' t
  have hL (r : ℝ) : IsSymmetricLoop (L r) := by
    refine ⟨(h.1.contDiff.const_smul _).add (h'.1.contDiff.const_smul _), fun t => ?_,
      fun t v w => ?_⟩
    · simp only [L, h.1.periodic t, h'.1.periodic t]
    · simp only [L, add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, h.1.inner_apply t v w, h'.1.inner_apply t v w]
  have hLμ (p : ℝ × ℝ) := (hL p.1).add_smul_id p.2
  choose Φ h0 hΦ using fun p : ℝ × ℝ => exists_linearFlow (hLμ p).contDiff.continuous
  have hc : Continuous fun q : (ℝ × ℝ) × ℝ => L q.1.1 q.2 + q.1.2 • ContinuousLinearMap.id ℝ ℂ := by
    have h1 := h.1.contDiff.continuous
    have h2 := h'.1.contDiff.continuous
    fun_prop
  have hm := continuous_minTurns hLμ hc h0 hΦ
  have hM := continuous_maxTurns hLμ hc h0 hΦ
  -- the constants that give the loops on the segment the index
  let U : Set (ℝ × ℝ) := {p | k < minTurns (Φ p) ∧ maxTurns (Φ p) < k + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const hm).inter (isOpen_lt hM continuous_const)
  have hLU (p : ℝ × ℝ) := hasLoopIndex_odd_iff (hLμ p) (h0 p) (hΦ p) (k := k)
  have hs0 : L 0 = A := funext fun t => by ext1; simp [L]
  have hs1 : L 1 = A' := funext fun t => by ext1; simp [L]
  have hadd (B : ℝ → ℂ →L[ℝ] ℂ) : (fun t => B t + (0 : ℝ) • ContinuousLinearMap.id ℝ ℂ) = B :=
    funext fun t => (congrArg (B t + ·) (zero_smul ℝ _)).trans (add_zero _)
  have h1 : (0, 0) ∈ U := (hLU (0, 0)).1 (by rw [hs0]; exact (hadd A).symm ▸ h)
  have h2 : (1, 0) ∈ U := (hLU (1, 0)).1 (by rw [hs1]; exact (hadd A').symm ▸ h')
  have hconv (r : ℝ) : Convex ℝ {c : ℝ | (r, c) ∈ U ∧ (r = 0 ∨ r = 1 → c = 0)} := by
    have hm' := (strictMono_minTurns (hL r) (fun c => h0 (r, c)) fun c => hΦ (r, c)).monotone
    have hM' := (strictMono_maxTurns (hL r) (fun c => h0 (r, c)) fun c => hΦ (r, c)).monotone
    refine OrdConnected.convex ⟨fun a ha b hb c hc => ⟨⟨ha.1.1.trans_le (hm' hc.1),
      (hM' hc.2).trans_lt hb.1.2⟩, fun hr => le_antisymm (hc.2.trans_eq (hb.2 hr))
        ((ha.2 hr).symm.trans_le hc.1)⟩⟩
  have hloc (r : ℝ) : ∃ c : ℝ, ∀ᶠ s in 𝓝 r, (s, c) ∈ U ∧ (s = 0 ∨ s = 1 → c = 0) := by
    have hopen {c : ℝ} (hr : (r, c) ∈ U) : ∀ᶠ s in 𝓝 r, (s, c) ∈ U :=
      (hU.preimage (by fun_prop : Continuous fun s : ℝ => (s, c))).mem_nhds hr
    by_cases hr : r = 0 ∨ r = 1
    · refine ⟨0, (hopen ?_).mono fun s hs => ⟨hs, fun _ => rfl⟩⟩
      rcases hr with rfl | rfl
      exacts [h1, h2]
    · obtain ⟨c, hc⟩ := surjective_minTurns (hL r) (fun c => h0 (r, c)) (fun c => hΦ (r, c))
        (k + 1 / 4)
      have h3 := maxTurns_lt (hLμ (r, c)) (h0 (r, c)) (hΦ (r, c))
      dsimp only at hc
      refine ⟨c, (hopen ⟨(lt_add_of_pos_right _ (by norm_num)).trans_eq hc.symm, by linarith⟩).and
          ?_⟩
      rw [not_or] at hr
      filter_upwards [isOpen_ne.mem_nhds hr.1, isOpen_ne.mem_nhds hr.2] with s hs hs'
      exact fun h => (h.elim hs hs').elim
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hloc
  refine ⟨fun r t => L r t + g r • ContinuousLinearMap.id ℝ ℂ, ?_, ?_,
    hc.comp (f := fun q : ℝ × ℝ => ((q.1, g q.1), q.2)) (by fun_prop), fun r _ =>
      (hLU (r, g r)).2 (hg r).1⟩
  · dsimp only
    rw [(hg 0).2 (.inl rfl), hs0, hadd]
  · dsimp only
    rw [(hg 1).2 (.inr rfl), hs1, hadd]

end FarFloer.Taubes
