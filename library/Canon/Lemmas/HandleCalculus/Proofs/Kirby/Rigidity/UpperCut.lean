/-
Cuts above a given one with prescribed zeros below.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Between
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Recut
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide

/-!
# Cuts above a cut

A set of zeros of a pseudo-gradient which has with the forward end of an orbit also the backward
one, and contains the zeros below a cut, is the set of zeros below a higher cut.  The zeros below
the cut of a node with any further zeros of index two are such a set.

## Main results

* `HandleCalculus.exists_flowCut_above`: the cut.
* `HandleCalculus.Cerf.IsFieldNode.mem_of_connection`: the sets of zeros of a node.
-/

noncomputable section

open Set Filter Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

variable [T2Space M] [CompactSpace M] {f h : M → ℝ} {P : Set M}

/-- A cut above a given one with exactly the zeros of `P` below it. -/
theorem exists_flowCut_above (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) (hP : ∀ p, X p = 0 → h p < 0 → p ∈ P)
    (hdown : ∀ x a z, X a = 0 → X z = 0 → a ≠ z → Tendsto (fun t => φ t x) atBot (𝓝 a) →
      Tendsto (fun t => φ t x) atTop (𝓝 z) → z ∈ P → a ∈ P) :
    ∃ b, IsFlowCut X b ∧ (∀ x, h x ≤ 0 → b x < 0) ∧ ∀ p, X p = 0 → (b p < 0 ↔ p ∈ P) := by
  classical
  obtain ⟨C, hC⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  have hfC : ∀ x, -C ≤ f x ∧ f x ≤ C := fun x => abs_le.1 (hC x (mem_univ x))
  set v : M → ℝ := fun q => if q ∈ P then f q - (C + 1) else f q + (C + 1)
  have hv : ∀ q, v q ≠ 0 ∧ (v q < 0 ↔ q ∈ P) := fun q => by
    by_cases hq : q ∈ P <;> simp only [v, hq, if_true, if_false, iff_true, iff_false] <;>
      constructor <;> linarith [(hfC q).1, (hfC q).2]
  obtain ⟨g, hg, hgX, hgiff, ε, -, hgv⟩ := exists_prescribed_criticalValues hf hX hφ v
    fun x a z ha hz hne h1 h2 => by
      have hxc : ¬IsCriticalPoint (𝓡 4) f x := fun hc => hne (by
        simp only [hX.flow_eq_self hφ hc] at h1 h2
        rw [← tendsto_nhds_unique tendsto_const_nhds h1,
          ← tendsto_nhds_unique tendsto_const_nhds h2])
      have hfaz : f a < f z := (lt_of_tendsto_atBot hf.1 hX hφ hxc h1).trans
        (lt_of_tendsto_atTop hf.1 hX hφ hxc h2)
      have hd := hdown x a z (hX.eq_zero a ha) (hX.eq_zero z hz) hne h1 h2
      simp only [v]
      split_ifs with h3 h4 h4
      · linarith
      · linarith [(hfC z).1, (hfC a).2]
      · exact absurd (hd h4) h3
      · linarith
  have hg0 : ∀ p, X p = 0 → g p ≠ 0 ∧ (g p < 0 ↔ p ∈ P) := fun p hp => by
    rw [(hgv p (hX.eq_zero_iff.1 hp)).1]
    exact hv p
  have hgcut : IsFlowCut X g := ⟨hg.1, fun x hx => hgX.pos x fun hc =>
    (hg0 x (hgX.eq_zero x hc)).1 hx⟩
  obtain ⟨T, hT⟩ := exists_forall_neg_flow hφ hh hgcut
    (fun x => (exists_limits hf hX hφ x).1) fun p hp hlt => (hg0 p hp).2.2 (hP p hp hlt)
  refine ⟨g ∘ φ T, hgcut.comp_flow hφ T, hT, fun p hp => ?_⟩
  rw [Function.comp_apply, hφ.eq_self_of_field_eq_zero hX.contMDiff_field hp]
  exact (hg0 p hp).2

omit [CompactSpace M] in
/-- With the forward end of an orbit, the backward one is below the cut of a node or among given
zeros of index two. -/
theorem Cerf.IsFieldNode.mem_of_connection {N : Node M} (hN : IsFieldNode X φ N) {S : Set M}
    (hS : ∀ p ∈ S, IsLinearZero X p 2) {x a z : M} (ha : X a = 0) (hz : X z = 0) (hne : a ≠ z)
    (hbot : Tendsto (fun t => φ t x) atBot (𝓝 a)) (htop : Tendsto (fun t => φ t x) atTop (𝓝 z))
    (hmem : N.cut z < 0 ∨ z ∈ S) : N.cut a < 0 ∨ a ∈ S := by
  refine .inl ((hN.isFlowCut.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_right fun hpos => ?_)
  rcases hmem with hlt | hzS
  · exact not_tendsto_of_isFlowCut hN.isFlowCut hN.isFlow hpos hlt hbot htop
  obtain ⟨m, hm⟩ := hN.isLinearZero a ha
  have h2 : 2 ≤ m := by
    by_contra! h
    exact hpos.not_gt ((hN.neg_iff a m hm).2 (by omega))
  have e := hN.noConnection x a z m hm h2 (hS z hzS) hbot htop
  simp only [e, hN.isFlow.eq_self_of_field_eq_zero hN.contMDiff_field hz] at hbot
  exact hne (tendsto_nhds_unique tendsto_const_nhds hbot).symm

end HandleCalculus

end
